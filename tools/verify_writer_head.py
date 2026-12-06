"""Read exact public GitHub refs immediately before the trusted writer runs."""
import os
import re
import subprocess
import sys


def packet(line):
    return f"{len(line) + 4:04x}".encode("ascii") + line


def advertised_refs(origin, repository, refs):
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise ValueError("invalid repository")
    url = f"https://github.com/{repository}"
    if origin not in (url, url + ".git"):
        raise ValueError("origin does not match the public repository")
    if not refs or any(not re.fullmatch(r"refs/heads/main|refs/pull/[1-9][0-9]*/head", ref) for ref in refs):
        raise ValueError("invalid requested ref")
    # Git protocol v2 ls-refs. Ask the server to filter the advertisement.
    # An ordinary ls-remote filters all advertised pull refs on the client.
    prefixes = b"".join(packet(f"ref-prefix {ref}\n".encode("ascii")) for ref in refs)
    request = packet(b"command=ls-refs\n") + b"0001" + prefixes + b"0000"
    result = subprocess.run([
        "curl", "--disable", "--silent", "--fail", "--proto", "=https",
        "--connect-timeout", "2", "--max-time", "3", "--max-filesize", str(1024 * len(refs)),
        "-H", "Content-Type: application/x-git-upload-pack-request",
        "-H", "Accept: application/x-git-upload-pack-result",
        "-H", "Git-Protocol: version=2", "--data-binary", "@-",
        "--write-out", "\n%{http_code} %{content_type}", url + ".git/git-upload-pack",
    ], input=request, stdout=subprocess.PIPE, timeout=4)
    end = b"0000\n200 application/x-git-upload-pack-result"
    if result.returncode or not result.stdout.endswith(end):
        raise ValueError("incomplete advertisement")
    live = {}
    for line in result.stdout[:-len(end)].splitlines(keepends=True):
        fields = re.fullmatch(rb"[0-9a-f]{4}([0-9a-f]{40}) ([!-~]+)\n", line)
        if not fields or packet(line[4:]) != line:
            raise ValueError("invalid ref packet")
        head, ref = (field.decode("ascii") for field in fields.groups())
        # ls-refs takes prefixes. A grouped lookup for main may also return,
        # for example, refs/heads/main-old. It says nothing about an exact ref.
        if len(refs) > 1 and ref not in refs and any(ref.startswith(prefix) for prefix in refs):
            continue
        if ref not in refs or ref in live:
            raise ValueError("unexpected or repeated ref")
        live[ref] = head
    return live


def matches(origin, repository, pr, head):
    if not re.fullmatch(r"[1-9][0-9]*", pr) or not re.fullmatch(r"[0-9a-f]{40}", head):
        return False
    ref = f"refs/pull/{pr}/head"
    try:
        return advertised_refs(origin, repository, [ref]).get(ref) == head
    except ValueError:
        return False


if __name__ == "__main__":
    try:
        origin = subprocess.check_output(["git", "-C", "base", "remote", "get-url", "origin"], text=True).strip()
        if sys.argv[1:2] == ["--group"]:
            refs = sys.argv[2:]
            live = advertised_refs(origin, os.environ["REPO"], refs)
            if "refs/heads/main" not in live:
                sys.exit(1)
            for ref, head in live.items():
                print(f"{head}\t{ref}")
        else:
            sys.exit(0 if matches(origin, os.environ["REPO"], os.environ["PR"], os.environ["HEAD_SHA"]) else 1)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError):
        sys.exit(1)
