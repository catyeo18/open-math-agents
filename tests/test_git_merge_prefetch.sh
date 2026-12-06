#!/usr/bin/env bash
# Exercise the ordinary writer against a real local origin. Only the clock,
# transport latency, and private spool location are replaced.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
trap 'rm -rf -- "$fixture"' EXIT
export REAL_GIT=$(command -v git) REAL_DATE=$(command -v date)
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=t@example.test GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=t@example.test
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE OMA_ORDER_MODE OMA_WRITER_PG_URL
export REMOTE="$fixture/origin.git"
git init -q --bare -b main "$REMOTE"
git init -q -b main "$fixture/seed"
cd "$fixture/seed"
mkdir -p proofs
echo base > proofs/base.lean
git add .; git commit -qm base
first=$(git rev-parse HEAD)
git push -q "$REMOTE" main
for i in 1 2 3 4 5 6; do
  git checkout -q --detach "$first"
  echo "proof $i" > "proofs/p$i.lean"
  git add .; git commit -qm "proof $i"
  heads[$i]=$(git rev-parse HEAD)
  git update-ref "refs/oma/req/$i" "${heads[i]}"
  git push -q "$REMOTE" "HEAD:refs/pull/$i/head"
done
git checkout -q main
echo simultaneous > proofs/concurrent.lean
git add .; git commit -qm concurrent
git push -q "$REMOTE" HEAD:refs/heads/concurrent
export CONCURRENT=$(git rev-parse HEAD) OTHER_HEAD=${heads[4]}
mkdir "$fixture/bin"
cat > "$fixture/bin/psql" <<'SH'
#!/bin/sh
touch "$STATE/psql-called"
exit 1
SH
cat > "$fixture/bin/date" <<'SH'
#!/bin/sh
t=$(cat "$STATE/clock")
case "$*" in
  +%s) echo "$t" ;;
  +%s%N) echo "${t}000000000" ;;
  +%s.%N) echo "${t}.000000000" ;;
  *) exec "$REAL_DATE" "$@" ;;
esac
SH
cat > "$fixture/bin/sleep" <<'SH'
#!/bin/sh
now=$(($(cat "$STATE/clock") + $1))
echo "$now" > "$STATE/clock"
if [ "$now" -ge "$((DUE - 28))" ] && [ -d "$STATE/wave" ]; then
  mv "$STATE"/wave/* "$STATE/oma-merge-spool/req/" && rmdir "$STATE/wave" || exit 1
fi
if [ "$CASE" = shared-race ] && [ -f "$STATE/prefetched-off-lock" ] && [ ! -f "$STATE/next-turn" ]; then
  (
    exec 6> "$STATE/oma-git-merge-main.lock"
    flock -n 6 || exit 1
    "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/heads/main "$CONCURRENT" &&
      "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/pull/2/head "$OTHER_HEAD" || exit 1
    echo "$now" > "$STATE/oma-last-group-push"
    echo $((now + 180)) > "$STATE/next-turn"
  ) || exit 1
fi
if [ "$now" -ge "$DUE" ] && [ -f "$STATE/late" ]; then
  if [ "$CASE" = changed ]; then
    "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/heads/main "$CONCURRENT" &&
    "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/pull/2/head "$OTHER_HEAD" &&
    "$REAL_GIT" --git-dir="$REMOTE" update-ref -d refs/pull/3/head || exit 1
  fi
  case "$CASE" in late|late-unavailable|changed) mv "$STATE/late" "$STATE/oma-merge-spool/req/1900000001000000004.4.1" ;; esac
fi
SH
cat > "$fixture/bin/git" <<'SH'
#!/bin/sh
now=$(cat "$STATE/clock")
case " $* " in
  *" fetch "*":refs/oma/paced-growth/"*)
    echo "growth $now" >> "$STATE/events"
    case "$*" in *refs/heads/main*|*refs/pull/[123]/head*) exit 1 ;; esac
    if [ "$CASE" = growth-fallback ]; then exit 1; fi
    echo $((now + 10)) > "$STATE/clock" ;;
  *" fetch "*" origin refs/pull/4/head ")
    if [ "$CASE" = late-unavailable ]; then
      echo "unavailable $now" >> "$STATE/events"
      exit 1
    fi ;;
  *" fetch "*":refs/oma/paced/"*|*" fetch "*"refs/heads/main:refs/oma/main"*)
    echo "fetch $now" >> "$STATE/events"
    case "$CASE" in shared*)
      if [ "$now" -lt "$DUE" ]; then
        (
          exec 5> "$STATE/oma-merge-spool/ordinary-leader.lock" 6> "$STATE/oma-git-merge-main.lock"
          if flock -n 5; then exit 1; fi
          flock -n 6 && touch "$STATE/prefetched-off-lock"
        ) || exit 1
      fi ;;
    esac
    if { [ "$CASE" = cold ] && [ "$now" -lt "$DUE" ]; } ||
       { [ "$CASE" = unreadable ] && [ "$now" -ge "$DUE" ]; }; then exit 1; fi
    echo $((now + 60)) > "$STATE/clock" ;;
  *" ls-remote --refs "*)
    echo "read $now" >> "$STATE/events"
    echo $((now + 3)) > "$STATE/clock"
    case "$CASE" in read-fallback|unreadable) exit 1 ;; esac ;;
  *" push "*)
    echo "push $now" >> "$STATE/events"
    if [ "$CASE" = push-race ] && [ ! -e "$STATE/raced" ]; then
      "$REAL_GIT" --git-dir="$REMOTE" update-ref refs/heads/main "$CONCURRENT" || exit 1
      touch "$STATE/raced"
    fi
    echo $((now + 50)) > "$STATE/clock" ;;
esac
exec "$REAL_GIT" "$@"
SH
chmod +x "$fixture"/bin/*
export DUE=1900000180
request() {
  printf '%s\t%s\tproofs/p%s.lean\tnew\t%s\t%s\t%s\n' "$1" "${heads[$1]}" "$1" "$$" \
    "$(printf 'proof %s' "$1" | base64 -w0)" "${2:-$fixture/seed/.git}"
}
for CASE in steady late late-unavailable changed cold read-fallback unreadable push-race shared shared-race growth shared-growth growth-fallback; do
  export CASE STATE="$fixture/$CASE"
  work="$STATE/work_1"; q="$STATE/oma-merge-spool"
  mkdir -p "$work" "$q/req" "$q/res"
  git --git-dir="$REMOTE" update-ref refs/heads/main "$first"
  for i in 2 3; do
    git --git-dir="$REMOTE" update-ref "refs/pull/$i/head" "${heads[i]}"
    request "$i" > "$q/req/190000000100000000$i.$i.1"
  done
  if [[ $CASE == *growth* ]]; then
    mkdir "$STATE/wave"
    for i in 4 5 6; do request "$i" > "$STATE/wave/190000000100000000$i.$i.1"; done
  fi
  if [[ $CASE == late-unavailable ]]; then request 4 - > "$STATE/late"; else request 4 > "$STATE/late"; fi
  git clone -q --depth=1 --single-branch "file://$REMOTE" "$work/base"
  mkdir -p "$work/base/tools" "$work/base/.github"
  cp "$root"/tools/{merger_spacing.sh,verify_writer_head.py,prooflen.py} "$work/base/tools/"
  echo 180 > "$work/base/.github/merger-push-gap"
  sed 's|/tmp/oma-|"$STATE"/oma-|g' "$root/tools/git_merge.sh" > "$work/writer.sh"
  echo 1900000000 > "$STATE/clock"; cp "$STATE/clock" "$STATE/oma-last-group-push"
  rc=0
  (cd "$work" || exit 1
   if [[ $CASE == shared* ]]; then
     export OMA_WRITER_SPACING=1 GITHUB_WORKSPACE="$work" OMA_WRITER_CLOCK="$STATE/oma-last-group-push"
     echo "$((DUE + 14))" > "$work/writer-next-push"
   fi
   PATH="$fixture/bin:$PATH" REPO=fixture/repo PR=1 HEAD_SHA=${heads[1]} \
    FPATH=proofs/p1.lean MODE=new TITLE=one bash writer.sh) > "$STATE/out" 2> "$STATE/log" || rc=$?
  [[ ! -e "$STATE/psql-called" ]] || { echo "ordinary merger called psql in $CASE" >&2; exit 1; }
  if [[ $CASE == unreadable ]]; then
    [[ $rc == 3 && $(git --git-dir="$REMOTE" rev-parse main) == "$first" ]]
    if grep -q '^push ' "$STATE/events"; then exit 1; fi
    continue
  fi
  if (( rc )); then cat "$STATE/log" >&2; exit "$rc"; fi
  expected_pushes=1
  [[ $CASE != push-race ]] || expected_pushes=2
  [[ $(grep -c '^push ' "$STATE/events") == "$expected_pushes" ]]
  push_at=$(awk '$1=="push" {print $2; exit}' "$STATE/events")
  (( push_at >= DUE ))
  if [[ $CASE == changed ]]; then
    base=$CONCURRENT; accepted=(1 4)
    for i in 2 3; do grep -qx $'DEFER\t-' "$q/res/190000000100000000$i.$i.1"; done
    grep -q 'prefetch-delta' "$STATE/log"
  elif [[ $CASE == late ]]; then
    base=$first; accepted=(1 2 3 4)
    [[ $(grep -c '^fetch ' "$STATE/events") == 1 ]]
    grep -q 'prefetch-delta' "$STATE/log"
  elif [[ $CASE == late-unavailable ]]; then
    base=$first; accepted=(1 2 3)
    [[ $(grep -c '^unavailable ' "$STATE/events") == 1 ]]
    grep -qx $'ALONE\t-' "$q/res/1900000001000000004.4.1"
  elif [[ $CASE == push-race ]]; then
    base=$CONCURRENT; accepted=(1 2 3)
  elif [[ $CASE == shared-race ]]; then
    base=$CONCURRENT; accepted=(1 3)
    grep -qx $'DEFER\t-' "$q/res/1900000001000000002.2.1"
    (( push_at >= $(cat "$STATE/next-turn") ))
  elif [[ $CASE == *growth* ]]; then
    base=$first; accepted=(1 2 3 4 5 6)
    [[ $(grep -c '^growth ' "$STATE/events") == 1 ]]
    growth_at=$(awk '$1=="growth" {print $2}' "$STATE/events")
    (( growth_at < DUE ))
    if [[ $CASE == growth-fallback ]]; then grep -q 'prefetch-delta' "$STATE/log"
    else grep -q 'prefetched' "$STATE/log"; fi
  else
    base=$first; accepted=(1 2 3)
  fi
  for ((i=${#accepted[@]}-1; i>=0; i--)); do
    pr=${accepted[i]}; previous=$(( ${#accepted[@]} - 1 - i )); tip="main~$previous"
    [[ $(git --git-dir="$REMOTE" rev-parse "$tip^2") == "${heads[pr]}" ]]
    [[ $(git --git-dir="$REMOTE" diff --name-only "$tip^1" "$tip") == "proofs/p$pr.lean" ]]
  done
  if [[ $CASE == shared* ]]; then
    [[ -f $STATE/prefetched-off-lock ]]
    (( push_at >= DUE + 14 ))
  fi
  [[ $(git --git-dir="$REMOTE" rev-parse "main~${#accepted[@]}") == "$base" ]]
  case "$CASE" in
    steady) [[ $(grep -c '^fetch ' "$STATE/events") == 1 && $push_at == $((DUE + 3)) ]]; grep -q 'prefetched' "$STATE/log" ;;
    cold) grep -q 'prefetch-delta' "$STATE/log" ;;
    read-fallback) grep -q 'refetched' "$STATE/log" ;;
  esac
done
echo "ordinary group prefetch passed"
