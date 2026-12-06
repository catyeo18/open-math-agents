import OMAStatements.S_arxiv_2106_03782

/-!
# Disproof of `OMA.S_arxiv_2106_03782.main`

We construct an explicit counterexample `(G, H)` to `OMA.S_arxiv_2106_03782.main`:
- `G` is the 4-vertex graph `K₂ ⊔ K₁ ⊔ K₁` on `Fin 4` with a single edge `0 — 1`
  (so `RAAG G ≅ ℤ² * F₂`).
- `H` is the edgeless 2-vertex graph `E₂` on `Fin 2`
  (so `RAAG H ≅ F₂`).

1. Under the statement's `IsCore` predicate ("inclusion-maximal induced subgraph without
   redundant vertices"), `A = {2, 3}` is a core of `G`: `G.induce {2, 3} ≅ E₂` has no redundant
   vertices, while every proper superset of `{2, 3}` in `Fin 4` contains a redundant vertex
   (`0` in `{0, 2, 3}`, `1` in `{1, 2, 3}`, and `3` in `{0, 1, 2, 3}`).
   Likewise `Set.univ` is a core of `H`, and `G.induce {2, 3} ≃g H.induce Set.univ`.
2. However, `RAAG G` and `RAAG H` are not elementarily equivalent in `groupLanguage`:
   the first-order sentence
   `∀ x y, x * y = y * x → ¬((¬∃ z, x = z*z) ∧ (¬∃ z, y = z*z) ∧ (¬∃ z, x*y = z*z))`
   holds in every free group (any two commuting elements of `FreeGroup α` are integer powers
   of a common element, so by parity at least one of `x, y, x*y` is a square), hence in
   `RAAG H ≃* FreeGroup (Fin 2)`, whereas it fails in `RAAG G` at the commuting generators
   `0` and `1` (witnessed by a homomorphism `RAAG G →* V₄` to the Klein four-group).
-/

namespace OMA.Disproof_arxiv_2106_03782

open OMA.S_arxiv_2106_03782 FirstOrder

/-! ### Part 1: Van der Waerden reduced-word model for `FreeGroup α` -/

section WordBasics

variable {α : Type}

private def invLit (p : α × Bool) : α × Bool := (p.1, !p.2)

private lemma invLit_invLit (p : α × Bool) : invLit (invLit p) = p := by
  cases p; simp [invLit]

private lemma invLit_ne_self (p : α × Bool) : invLit p ≠ p := by
  cases p; simp [invLit]

private lemma eq_invLit_iff (a b : α × Bool) : a = invLit b ↔ invLit a = b := by
  constructor <;> intro h
  · rw [h, invLit_invLit]
  · rw [← h, invLit_invLit]

private def invWord (L : List (α × Bool)) : List (α × Bool) :=
  L.reverse.map invLit

private lemma invWord_nil : invWord ([] : List (α × Bool)) = [] := rfl

private lemma invWord_singleton (a : α × Bool) : invWord [a] = [invLit a] := rfl

private lemma invWord_append (L R : List (α × Bool)) :
    invWord (L ++ R) = invWord R ++ invWord L := by
  simp [invWord, List.reverse_append, List.map_append]

private lemma invWord_invWord (L : List (α × Bool)) : invWord (invWord L) = L := by
  unfold invWord
  rw [List.map_reverse, List.map_map]
  have h : (invLit (α := α) ∘ invLit) = id := by
    funext p; exact invLit_invLit p
  rw [h, List.map_id, List.reverse_reverse]

private lemma invWord_length (L : List (α × Bool)) : (invWord L).length = L.length := by
  simp [invWord]

private lemma head?_append_left {β : Type} {l₁ l₂ : List β} (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := by
  cases l₁ with
  | nil => exact absurd rfl h
  | cons a t => rfl

private lemma getLast?_append_right {β : Type} {l₁ l₂ : List β} (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    have hne : t ++ l₂ ≠ [] := fun h0 => h (List.append_eq_nil_iff.mp h0).2
    rw [List.cons_append, List.getLast?_cons_of_ne_nil hne, ih]

private lemma invWord_head?_of_getLast? {L : List (α × Bool)} {a : α × Bool}
    (h : L.getLast? = some a) : (invWord L).head? = some (invLit a) := by
  unfold invWord
  rw [List.head?_map, List.head?_reverse, h]
  rfl

private lemma invWord_getLast?_of_head? {L : List (α × Bool)} {a : α × Bool}
    (h : L.head? = some a) : (invWord L).getLast? = some (invLit a) := by
  unfold invWord
  rw [List.getLast?_map, List.getLast?_reverse, h]
  rfl

private def IsRed : List (α × Bool) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≠ invLit b ∧ IsRed (b :: t)

private lemma isRed_tail {a : α × Bool} {L : List (α × Bool)} (h : IsRed (a :: L)) :
    IsRed L := by
  cases L with
  | nil => trivial
  | cons b t => exact h.2

private lemma isRed_of_append_left {L R : List (α × Bool)} (h : IsRed (L ++ R)) :
    IsRed L := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b u =>
      exact ⟨h.1, ih h.2⟩

private lemma isRed_of_append_right {L R : List (α × Bool)} (h : IsRed (L ++ R)) :
    IsRed R := by
  induction L with
  | nil => exact h
  | cons a t ih => exact ih (isRed_tail h)

private lemma isRed_append {L R : List (α × Bool)} (hL : IsRed L) (hR : IsRed R)
    (hjoin : ∀ a b, L.getLast? = some a → R.head? = some b → a ≠ invLit b) :
    IsRed (L ++ R) := by
  induction L with
  | nil => exact hR
  | cons a t ih =>
    cases t with
    | nil =>
      cases R with
      | nil => trivial
      | cons b u =>
        exact ⟨hjoin a b rfl rfl, hR⟩
    | cons b u =>
      refine ⟨hL.1, ih hL.2 ?_⟩
      intro x y hx hy
      exact hjoin x y (by simpa [List.getLast?_cons_cons] using hx) hy

private lemma isRed_invWord {L : List (α × Bool)} (h : IsRed L) : IsRed (invWord L) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    have h1 : a :: t = [a] ++ t := rfl
    rw [h1, invWord_append, invWord_singleton]
    refine isRed_append (ih (isRed_tail h)) trivial ?_
    intro x y hx hy
    have hy' : y = invLit a := by simpa using hy.symm
    subst hy'
    cases t with
    | nil => simp [invWord] at hx
    | cons b u =>
      have hx' : x = invLit b := by
        have hgl := invWord_getLast?_of_head? (L := b :: u) (a := b) rfl
        rw [hgl] at hx
        exact Option.some.inj hx.symm
      subst hx'
      rw [invLit_invLit]
      intro hba
      exact h.1 hba.symm

end WordBasics

section FreeGroupCommute

variable {α : Type} [DecidableEq α]

private def consRed (a : α × Bool) : List (α × Bool) → List (α × Bool)
  | [] => [a]
  | b :: t => if a = invLit b then t else a :: b :: t

private lemma isRed_consRed (a : α × Bool) {L : List (α × Bool)} (h : IsRed L) :
    IsRed (consRed a L) := by
  cases L with
  | nil => trivial
  | cons b t =>
    simp only [consRed]
    split_ifs with hab
    · exact isRed_tail h
    · exact ⟨hab, h⟩

private lemma consRed_invLit_cancel (a : α × Bool) {L : List (α × Bool)} (h : IsRed L) :
    consRed (invLit a) (consRed a L) = L := by
  cases L with
  | nil =>
    simp [consRed]
  | cons b t =>
    simp only [consRed]
    split_ifs with hab
    · have hb : b = invLit a := ((eq_invLit_iff a b).mp hab).symm
      subst hb
      cases t with
      | nil => rfl
      | cons c u =>
        have hne : invLit a ≠ invLit c := fun heq => by
          have : a = c := by
            have := congrArg invLit heq
            simpa [invLit_invLit] using this
          subst this
          exact h.1 rfl
        simp [hne]
    · simp

private lemma consRed_cancel_invLit (a : α × Bool) {L : List (α × Bool)} (h : IsRed L) :
    consRed a (consRed (invLit a) L) = L := by
  have := consRed_invLit_cancel (invLit a) h
  simpa [invLit_invLit] using this

private abbrev RedWord (α : Type) [DecidableEq α] := { L : List (α × Bool) // IsRed L }

private def stepPerm (x : α) : Equiv.Perm (RedWord α) where
  toFun w := ⟨consRed (x, true) w.1, isRed_consRed (x, true) w.2⟩
  invFun w := ⟨consRed (x, false) w.1, isRed_consRed (x, false) w.2⟩
  left_inv w := Subtype.ext (consRed_invLit_cancel (x, true) w.2)
  right_inv w := Subtype.ext (consRed_cancel_invLit (x, true) w.2)

private def act : FreeGroup α →* Equiv.Perm (RedWord α) :=
  FreeGroup.lift stepPerm

private def eval (g : FreeGroup α) : List (α × Bool) :=
  (act g ⟨[], trivial⟩).1

private lemma isRed_eval (g : FreeGroup α) : IsRed (eval g) :=
  (act g ⟨[], trivial⟩).2

private def appendRed : List (α × Bool) → List (α × Bool) → List (α × Bool)
  | [], R => R
  | a :: L, R => consRed a (appendRed L R)

private lemma appendRed_append (L₁ L₂ R : List (α × Bool)) :
    appendRed (L₁ ++ L₂) R = appendRed L₁ (appendRed L₂ R) := by
  induction L₁ with
  | nil => rfl
  | cons a t ih => simp [appendRed, ih]

private lemma appendRed_eq_append {L R : List (α × Bool)} (h : IsRed (L ++ R)) :
    appendRed L R = L ++ R := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ih' := ih (isRed_tail h)
    simp only [appendRed, ih', List.cons_append]
    cases htr : t ++ R with
    | nil => rfl
    | cons b u =>
      have h' : IsRed (a :: b :: u) := by
        rw [List.cons_append, htr] at h
        exact h
      simp [consRed, h'.1]

private lemma appendRed_nil_of_isRed {L : List (α × Bool)} (hL : IsRed L) :
    appendRed L [] = L := by
  have := appendRed_eq_append (L := L) (R := []) (by simpa using hL)
  simpa using this

private lemma appendRed_invWord_cancel {C R : List (α × Bool)} (hR : IsRed R) :
    appendRed C (appendRed (invWord C) R) = R := by
  induction C generalizing R with
  | nil => rfl
  | cons a t ih =>
    have h1 : a :: t = [a] ++ t := rfl
    rw [h1, invWord_append, invWord_singleton]
    simp only [appendRed, appendRed_append]
    rw [ih (isRed_consRed (invLit a) hR)]
    exact consRed_cancel_invLit a hR

private lemma appendRed_invWord_append {C R : List (α × Bool)}
    (h : IsRed (invWord C ++ R)) :
    appendRed C (invWord C ++ R) = R := by
  rw [← appendRed_eq_append h]
  exact appendRed_invWord_cancel (isRed_of_append_right h)

private lemma appendRed_invWord_left_append {C R : List (α × Bool)}
    (h : IsRed (C ++ R)) :
    appendRed (invWord C) (C ++ R) = R := by
  have h' : IsRed (invWord (invWord C) ++ R) := by simpa [invWord_invWord] using h
  have := appendRed_invWord_append (C := invWord C) (R := R) h'
  simpa [invWord_invWord] using this

private lemma act_mk (L : List (α × Bool)) (w : RedWord α) :
    (act (FreeGroup.mk L) w).1 = appendRed L w.1 := by
  induction L with
  | nil =>
    change (act 1 w).1 = w.1
    simp
  | cons p t ih =>
    rcases p with ⟨x, b⟩
    have hmk : FreeGroup.mk ((x, b) :: t) = FreeGroup.mk [(x, b)] * FreeGroup.mk t := rfl
    rw [hmk, map_mul]
    cases b
    · have hinv : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := rfl
      rw [hinv, map_inv]
      change consRed (x, false) (act (FreeGroup.mk t) w).1 = consRed (x, false) (appendRed t w.1)
      rw [ih]
    · have hof : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
      rw [hof]
      change consRed (x, true) (act (FreeGroup.mk t) w).1 = consRed (x, true) (appendRed t w.1)
      rw [ih]

private lemma mk_consRed (a : α × Bool) (L : List (α × Bool)) :
    FreeGroup.mk (consRed a L) = FreeGroup.mk [a] * FreeGroup.mk L := by
  cases L with
  | nil =>
    change FreeGroup.mk [a] = FreeGroup.mk [a] * 1
    simp
  | cons b t =>
    simp only [consRed]
    split_ifs with hab
    · subst hab
      have h1 : FreeGroup.mk (b :: t) = FreeGroup.mk [b] * FreeGroup.mk t := rfl
      rw [h1, ← mul_assoc]
      have hcan : FreeGroup.mk [invLit b] * FreeGroup.mk [b] = 1 := by
        rcases b with ⟨x, s⟩
        cases s
        · change FreeGroup.of x * (FreeGroup.of x)⁻¹ = 1; simp
        · change (FreeGroup.of x)⁻¹ * FreeGroup.of x = 1; simp
      rw [hcan, one_mul]
    · rfl

private lemma mk_appendRed (L R : List (α × Bool)) :
    FreeGroup.mk (appendRed L R) = FreeGroup.mk L * FreeGroup.mk R := by
  induction L with
  | nil =>
    change FreeGroup.mk R = 1 * FreeGroup.mk R
    simp
  | cons a t ih =>
    simp only [appendRed]
    rw [mk_consRed, ih, ← mul_assoc]
    rfl

private lemma mk_eval (g : FreeGroup α) : FreeGroup.mk (eval g) = g := by
  refine Quot.inductionOn g ?_
  intro L
  change FreeGroup.mk (act (FreeGroup.mk L) ⟨[], trivial⟩).1 = FreeGroup.mk L
  rw [act_mk, mk_appendRed]
  change FreeGroup.mk L * 1 = FreeGroup.mk L
  simp

private lemma eval_mk_of_isRed {L : List (α × Bool)} (hL : IsRed L) :
    eval (FreeGroup.mk L) = L := by
  unfold eval
  rw [act_mk, appendRed_nil_of_isRed hL]

private lemma eval_injective {x y : FreeGroup α} (h : eval x = eval y) : x = y := by
  rw [← mk_eval x, ← mk_eval y, h]

private lemma eval_one : eval (1 : FreeGroup α) = [] := by
  change (act 1 ⟨[], trivial⟩).1 = []
  simp

private lemma eval_mul (x y : FreeGroup α) :
    eval (x * y) = appendRed (eval x) (eval y) := by
  unfold eval
  conv_lhs => rw [← mk_eval x]
  rw [map_mul]
  exact act_mk (eval x) (act y ⟨[], trivial⟩)

private lemma eval_inv (x : FreeGroup α) :
    eval x⁻¹ = invWord (eval x) := by
  have h1 : FreeGroup.mk (invWord (eval x)) * x = 1 := by
    apply eval_injective
    rw [eval_mul, eval_one, eval_mk_of_isRed (isRed_invWord (isRed_eval x))]
    simpa using appendRed_invWord_left_append (C := eval x) (R := []) (by simpa using isRed_eval x)
  have h2 : x⁻¹ = FreeGroup.mk (invWord (eval x)) := (eq_inv_of_mul_eq_one_left h1).symm
  rw [h2, eval_mk_of_isRed (isRed_invWord (isRed_eval x))]

private lemma cancel_decomp :
    ∀ {L R : List (α × Bool)}, IsRed L → IsRed R →
      ∃ L' C R', L = L' ++ C ∧ R = invWord C ++ R' ∧
        IsRed (L' ++ R') ∧ appendRed L R = L' ++ R' := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro R hL hR
    cases hLrev : L.reverse with
    | nil =>
      have hLn : L = [] := List.reverse_eq_nil_iff.mp hLrev
      subst hLn
      exact ⟨[], [], R, rfl, rfl, hR, rfl⟩
    | cons a revL₀ =>
      have hLsplit : L = revL₀.reverse ++ [a] := by
        have := congrArg List.reverse hLrev
        simpa [List.reverse_reverse] using this
      cases R with
      | nil =>
        exact ⟨L, [], [], by simp, rfl, by simpa using hL, by simpa using appendRed_nil_of_isRed hL⟩
      | cons b R₀ =>
        by_cases hab : a = invLit b
        · have hL₀_red : IsRed revL₀.reverse :=
            isRed_of_append_left (hLsplit ▸ hL)
          have hR₀_red : IsRed R₀ := isRed_tail hR
          have hlt : revL₀.reverse.length < n := by
            rw [← hlen, hLsplit]; simp
          obtain ⟨L', C₀, R', h1, h2, h3, h4⟩ := ih _ hlt rfl hL₀_red hR₀_red
          refine ⟨L', C₀ ++ [a], R', ?_, ?_, h3, ?_⟩
          · rw [hLsplit, h1, List.append_assoc]
          · rw [invWord_append, invWord_singleton]
            have hinv_a : invLit a = b := (eq_invLit_iff a b).mp hab
            simp [hinv_a, h2]
          · rw [hLsplit, appendRed_append]
            have hstep : appendRed [a] (b :: R₀) = R₀ := by
              simp [appendRed, consRed, hab]
            rw [hstep, h4]
        · have hLR_red : IsRed (L ++ (b :: R₀)) := by
            refine isRed_append hL hR ?_
            intro x y hx hy
            have hx' : x = a := by
              rw [hLsplit, getLast?_append_right (by simp)] at hx
              simpa using hx.symm
            have hy' : y = b := by simpa using hy.symm
            subst hx'; subst hy'
            exact hab
          exact ⟨L, [], b :: R₀, by simp, rfl, hLR_red, appendRed_eq_append hLR_red⟩

/-! ### Part 2: Commuting elements in `FreeGroup α` are powers of a common element -/

private def IsCycRed (L : List (α × Bool)) : Prop :=
  ∀ a b, L.head? = some a → L.getLast? = some b → a ≠ invLit b

private lemma exists_conj_cycRed :
    ∀ n, ∀ x : FreeGroup α, (eval x).length ≤ n →
      ∃ g x₀ : FreeGroup α, x = g * x₀ * g⁻¹ ∧ IsCycRed (eval x₀) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hnil : eval x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
    refine ⟨1, x, by simp, ?_⟩
    intro a b ha
    simp [hnil] at ha
  | succ n ih =>
    intro x hx
    by_cases hcyc : IsCycRed (eval x)
    · exact ⟨1, x, by simp, hcyc⟩
    · simp only [IsCycRed, not_forall, Classical.not_not] at hcyc
      obtain ⟨a, b, ha, hb, hab⟩ := hcyc
      cases hcons : eval x with
      | nil => simp [hcons] at ha
      | cons a' tail =>
        have ha' : a' = a := by simpa [hcons] using ha
        cases hrev : tail.reverse with
        | nil =>
          have htn : tail = [] := List.reverse_eq_nil_iff.mp hrev
          have hb' : a' = b := by simpa [hcons, htn] using hb
          rw [← ha', ← hb'] at hab
          exact absurd hab (invLit_ne_self a').symm
        | cons b' revMid =>
          have htsplit : tail = revMid.reverse ++ [b'] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_reverse] using this
          have hb' : b' = b := by
            rw [hcons, htsplit] at hb
            have hne : (revMid.reverse ++ [b']) ≠ [] := by simp
            rw [List.getLast?_cons_of_ne_nil hne, getLast?_append_right (by simp)] at hb
            simpa using hb
          let mid := revMid.reverse
          have hex : eval x = [a'] ++ mid ++ [b'] := by
            rw [hcons, htsplit]; simp [mid]
          have hmid_red : IsRed mid := by
            have h1 : IsRed ([a'] ++ mid ++ [b']) := hex ▸ isRed_eval x
            exact isRed_of_append_right (isRed_of_append_left h1)
          let x' := FreeGroup.mk mid
          have hx'_eval : eval x' = mid := eval_mk_of_isRed hmid_red
          have hx'_len : (eval x').length ≤ n := by
            rw [hx'_eval]
            have hlen : (eval x).length = mid.length + 2 := by
              rw [hex]; simp
            omega
          obtain ⟨g', x₀, hx'eq, hx₀cyc⟩ := ih x' hx'_len
          refine ⟨FreeGroup.mk [a'] * g', x₀, ?_, hx₀cyc⟩
          have hab' : a' = invLit b' := by rw [ha', hb']; exact hab
          have hx_eq : x = FreeGroup.mk [a'] * x' * (FreeGroup.mk [a'])⁻¹ := by
            have hinv_b : (FreeGroup.mk [a'])⁻¹ = FreeGroup.mk [b'] := by
              have hinv_eval : eval (FreeGroup.mk [a'])⁻¹ = [b'] := by
                rw [eval_inv, eval_mk_of_isRed (L := [a']) trivial, invWord_singleton,
                    (eq_invLit_iff a' b').mp hab']
              exact eval_injective (by rw [hinv_eval, eval_mk_of_isRed (L := [b']) trivial])
            rw [hinv_b, ← mk_eval x, hex]
            change FreeGroup.mk ([a'] ++ mid ++ [b']) =
              FreeGroup.mk [a'] * FreeGroup.mk mid * FreeGroup.mk [b']
            rfl
          rw [hx_eq, hx'eq, mul_inv_rev]
          simp only [mul_assoc]

private lemma commute_of_cycRed :
    ∀ n, ∀ x y : FreeGroup α, (eval x).length + (eval y).length ≤ n →
      x * y = y * x → IsCycRed (eval x) →
      ∃ w : FreeGroup α, ∃ a b : ℤ, x = w ^ a ∧ y = w ^ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hlen hcomm hx_cyc
    set u := eval x with hu_def
    set v := eval y with hv_def
    by_cases hu : u = []
    · have hx1 : x = 1 := eval_injective (by rw [← hu_def, hu, eval_one])
      exact ⟨y, 0, 1, by simp [hx1], by simp⟩
    · by_cases hv : v = []
      · have hy1 : y = 1 := eval_injective (by rw [← hv_def, hv, eval_one])
        exact ⟨x, 1, 0, by simp, by simp [hy1]⟩
      · obtain ⟨u₁, C₁, v₁, hu1, hv1, _, happ1⟩ := cancel_decomp (isRed_eval x) (isRed_eval y)
        obtain ⟨v₂, C₂, u₂, hv2, hu2, _, happ2⟩ := cancel_decomp (isRed_eval y) (isRed_eval x)
        rw [← hu_def] at hu1 hu2
        rw [← hv_def] at hv1 hv2
        have heq_app : u₁ ++ v₁ = v₂ ++ u₂ := by
          have := congrArg eval hcomm
          rw [eval_mul, eval_mul, happ1, happ2] at this
          exact this
        have hC_len : C₁.length = C₂.length := by
          have h1 : u.length = u₁.length + C₁.length := by rw [hu1, List.length_append]
          have h2 : v.length = C₁.length + v₁.length := by
            rw [hv1, List.length_append, invWord_length]
          have h3 : v.length = v₂.length + C₂.length := by rw [hv2, List.length_append]
          have h4 : u.length = C₂.length + u₂.length := by
            rw [hu2, List.length_append, invWord_length]
          have h5 : u₁.length + v₁.length = v₂.length + u₂.length := by
            have := congrArg List.length heq_app
            simpa [List.length_append] using this
          omega
        by_cases hC1 : C₁ = []
        · have hC2 : C₂ = [] := List.eq_nil_of_length_eq_zero (by rw [← hC_len, hC1]; rfl)
          have huv_eq : u ++ v = v ++ u := by
            have hu₁ : u₁ = u := by simpa [hC1] using hu1.symm
            have hv₁ : v₁ = v := by simpa [hC1, invWord_nil] using hv1.symm
            have hv₂ : v₂ = v := by simpa [hC2] using hv2.symm
            have hu₂ : u₂ = u := by simpa [hC2, invWord_nil] using hu2.symm
            rwa [hu₁, hv₁, hv₂, hu₂] at heq_app
          have hv_cyc : IsCycRed v := by
            intro a b ha hb
            have ha' : u.head? = some a := by
              rw [← head?_append_left hu, huv_eq, head?_append_left hv, ha]
            have hb' : u.getLast? = some b := by
              rw [← getLast?_append_right hu, ← huv_eq, getLast?_append_right hv, hb]
            exact hx_cyc a b ha' hb'
          by_cases hle : u.length ≤ v.length
          · have hv_pref : v = u ++ v.drop u.length := by
              have htake : u = v.take u.length := by
                have := congrArg (List.take u.length) huv_eq
                simpa [List.take_left, List.take_append_of_le_length hle] using this
              conv_lhs => rw [← List.take_append_drop u.length v]
              rw [← htake]
            let y' := x⁻¹ * y
            have hy'_eval : eval y' = v.drop u.length := by
              rw [eval_mul, eval_inv, ← hu_def, ← hv_def]
              conv_lhs => rw [hv_pref]
              have hred_v : IsRed (u ++ v.drop u.length) := by
                rw [← hv_pref, hv_def]; exact isRed_eval y
              exact appendRed_invWord_left_append hred_v
            have hlt : (eval x).length + (eval y').length < n := by
              rw [← hu_def, hy'_eval, List.length_drop]
              have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
              omega
            have hcomm' : x * y' = y' * x := by
              dsimp [y']
              calc x * (x⁻¹ * y) = (x * x⁻¹) * y := (mul_assoc _ _ _).symm
                _ = y := by rw [mul_inv_cancel, one_mul]
                _ = x⁻¹ * (x * y) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
                _ = x⁻¹ * (y * x) := by rw [hcomm]
                _ = (x⁻¹ * y) * x := (mul_assoc _ _ _).symm
            obtain ⟨w, a, b', hxa, hy'b⟩ := ih _ hlt x y' le_rfl hcomm' hx_cyc
            refine ⟨w, a, a + b', hxa, ?_⟩
            rw [zpow_add, ← hxa, ← hy'b]
            dsimp [y']
            rw [← mul_assoc, mul_inv_cancel, one_mul]
          · have hlt_vu : v.length ≤ u.length := by omega
            have hu_pref : u = v ++ u.drop v.length := by
              have htake : v = u.take v.length := by
                have := congrArg (List.take v.length) huv_eq.symm
                simpa [List.take_left, List.take_append_of_le_length hlt_vu] using this
              conv_lhs => rw [← List.take_append_drop v.length u]
              rw [← htake]
            let x' := y⁻¹ * x
            have hx'_eval : eval x' = u.drop v.length := by
              rw [eval_mul, eval_inv, ← hu_def, ← hv_def]
              conv_lhs => rw [hu_pref]
              have hred_u : IsRed (v ++ u.drop v.length) := by
                rw [← hu_pref, hu_def]; exact isRed_eval x
              exact appendRed_invWord_left_append hred_u
            have hlt : (eval y).length + (eval x').length < n := by
              rw [← hv_def, hx'_eval, List.length_drop]
              have hpos : 0 < v.length := List.length_pos_of_ne_nil hv
              omega
            have hcomm' : y * x' = x' * y := by
              dsimp [x']
              calc y * (y⁻¹ * x) = (y * y⁻¹) * x := (mul_assoc _ _ _).symm
                _ = x := by rw [mul_inv_cancel, one_mul]
                _ = y⁻¹ * (y * x) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
                _ = y⁻¹ * (x * y) := by rw [hcomm]
                _ = (y⁻¹ * x) * y := (mul_assoc _ _ _).symm
            obtain ⟨w, b, a', hyb, hx'a⟩ := ih _ hlt y x' le_rfl hcomm' hv_cyc
            refine ⟨w, b + a', b, ?_, hyb⟩
            rw [zpow_add, ← hyb, ← hx'a]
            dsimp [x']
            rw [← mul_assoc, mul_inv_cancel, one_mul]
        · -- Case C₁ ≠ []
          by_cases hu1_nil : u₁ = []
          · let y' := x * y
            have hy'_eval : eval y' = v₁ := by
              rw [eval_mul, happ1, hu1_nil, List.nil_append]
            have hlt : (eval x).length + (eval y').length < n := by
              rw [← hu_def, hy'_eval]
              have h1 : v.length = C₁.length + v₁.length := by
                rw [hv1, List.length_append, invWord_length]
              have hpos : 0 < C₁.length := List.length_pos_of_ne_nil hC1
              omega
            have hcomm' : x * y' = y' * x := by
              dsimp [y']
              calc x * (x * y) = x * (y * x) := by rw [hcomm]
                _ = (x * y) * x := (mul_assoc _ _ _).symm
            obtain ⟨w, a, b', hxa, hy'b⟩ := ih _ hlt x y' le_rfl hcomm' hx_cyc
            refine ⟨w, a, b' - a, hxa, ?_⟩
            rw [zpow_sub, ← hxa, ← hy'b]
            dsimp [y']
            rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
          · by_cases hv1_nil : v₁ = []
            · have hv_eq1 : v = invWord C₁ := by simpa [hv1_nil] using hv1
              have hC1_eq : C₁ = invWord v := by rw [hv_eq1, invWord_invWord]
              have hv2_nil : v₂ = [] := by
                have h2 : v.length = C₁.length := by rw [hv_eq1, invWord_length]
                have h3 : v.length = v₂.length + C₂.length := by rw [hv2, List.length_append]
                exact List.eq_nil_of_length_eq_zero (by omega)
              have hC2_eq : C₂ = v := by simpa [hv2_nil] using hv2.symm
              have hu_end : u = u₁ ++ invWord v := by rw [hu1, hC1_eq]
              have hu_start : u = invWord v ++ u₂ := by rw [hu2, hC2_eq]
              have hinv_v_ne : invWord v ≠ [] := by
                intro h0
                have := congrArg List.length h0
                rw [invWord_length] at this
                exact hv (List.eq_nil_of_length_eq_zero this)
              have hv_cyc : IsCycRed v := by
                intro a b ha hb
                have hu_head : u.head? = some (invLit b) := by
                  rw [hu_start, head?_append_left hinv_v_ne]
                  exact invWord_head?_of_getLast? hb
                have hu_last : u.getLast? = some (invLit a) := by
                  rw [hu_end, getLast?_append_right hinv_v_ne]
                  exact invWord_getLast?_of_head? ha
                intro hab
                have hcontra := hx_cyc (invLit b) (invLit a) hu_head hu_last
                rw [invLit_invLit] at hcontra
                exact hcontra hab.symm
              let x' := x * y
              have hx'_eval : eval x' = u₁ := by
                rw [eval_mul, happ1, hv1_nil, List.append_nil]
              have hlt : (eval y).length + (eval x').length < n := by
                rw [← hv_def, hx'_eval]
                have h1 : u.length = u₁.length + C₁.length := by rw [hu1, List.length_append]
                have hpos : 0 < C₁.length := List.length_pos_of_ne_nil hC1
                omega
              have hcomm' : y * x' = x' * y := by
                dsimp [x']
                calc y * (x * y) = (y * x) * y := (mul_assoc _ _ _).symm
                  _ = (x * y) * y := by rw [hcomm]
              obtain ⟨w, b, a', hyb, hx'a⟩ := ih _ hlt y x' le_rfl hcomm' hv_cyc
              refine ⟨w, a' - b, b, ?_, hyb⟩
              rw [zpow_sub, ← hyb, ← hx'a]
              dsimp [x']
              rw [mul_assoc, mul_inv_cancel, mul_one]
            · -- Impossible: u₁ ≠ [], v₁ ≠ [], C₁ ≠ []
              exfalso
              have hv2_ne : v₂ ≠ [] := by
                intro h0
                have h2 : v.length = C₁.length + v₁.length := by
                  rw [hv1, List.length_append, invWord_length]
                have h3 : v.length = v₂.length + C₂.length := by rw [hv2, List.length_append]
                rw [h0] at h3; simp at h3
                exact hv1_nil (List.eq_nil_of_length_eq_zero (by omega))
              obtain ⟨c, hc⟩ : ∃ c, C₁.getLast? = some c := by
                cases hcl : C₁.getLast? with
                | none => exact absurd (List.getLast?_eq_none_iff.mp hcl) hC1
                | some c => exact ⟨c, rfl⟩
              have hu_last : u.getLast? = some c := by
                rw [hu1, getLast?_append_right hC1, hc]
              have hv_head : v.head? = some (invLit c) := by
                have hinv_ne : invWord C₁ ≠ [] := by
                  intro h0
                  have := congrArg List.length h0
                  rw [invWord_length] at this
                  exact hC1 (List.eq_nil_of_length_eq_zero this)
                rw [hv1, head?_append_left hinv_ne]
                exact invWord_head?_of_getLast? hc
              have hu_head : u.head? = some (invLit c) := by
                have h1 : u.head? = u₁.head? := by rw [hu1, head?_append_left hu1_nil]
                have h2 : u₁.head? = (u₁ ++ v₁).head? := (head?_append_left hu1_nil).symm
                have h3 : (v₂ ++ u₂).head? = v₂.head? := head?_append_left hv2_ne
                have h4 : v₂.head? = v.head? := by rw [hv2, head?_append_left hv2_ne]
                rw [h1, h2, heq_app, h3, h4, hv_head]
              exact hx_cyc (invLit c) c hu_head hu_last rfl

private theorem commute_of_freeGroup (x y : FreeGroup α) (h : x * y = y * x) :
    ∃ w : FreeGroup α, ∃ a b : ℤ, x = w ^ a ∧ y = w ^ b := by
  obtain ⟨g, x₀, hx, hx₀_cyc⟩ := exists_conj_cycRed (eval x).length x le_rfl
  let y₀ := g⁻¹ * y * g
  have hy_eq : y = g * y₀ * g⁻¹ := by
    dsimp [y₀]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]
  have hcomm₀ : x₀ * y₀ = y₀ * x₀ := by
    have h1 : g * (x₀ * y₀) * g⁻¹ = g * (y₀ * x₀) * g⁻¹ := by
      have hl : g * (x₀ * y₀) * g⁻¹ = (g * x₀ * g⁻¹) * (g * y₀ * g⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      have hr : g * (y₀ * x₀) * g⁻¹ = (g * y₀ * g⁻¹) * (g * x₀ * g⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [hl, hr, ← hx, ← hy_eq, h]
    exact mul_left_cancel (mul_right_cancel h1)
  obtain ⟨w₀, a, b, hx₀, hy₀⟩ :=
    commute_of_cycRed ((eval x₀).length + (eval y₀).length) x₀ y₀ le_rfl hcomm₀ hx₀_cyc
  refine ⟨g * w₀ * g⁻¹, a, b, ?_, ?_⟩
  · rw [hx, hx₀, conj_zpow]
  · rw [hy_eq, hy₀, conj_zpow]

private theorem freeGroup_square_dichotomy (x y : FreeGroup α) (h : x * y = y * x)
    (hx : ∀ z : FreeGroup α, x = z * z → False)
    (hy : ∀ z : FreeGroup α, y = z * z → False)
    (hxy : ∀ z : FreeGroup α, x * y = z * z → False) : False := by
  obtain ⟨w, a, b, rfl, rfl⟩ := commute_of_freeGroup x y h
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · refine hx (w ^ (a / 2)) ?_
    rw [← zpow_add]
    congr 1; omega
  · rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · refine hy (w ^ (b / 2)) ?_
      rw [← zpow_add]
      congr 1; omega
    · refine hxy (w ^ ((a + b) / 2)) ?_
      rw [← zpow_add, ← zpow_add]
      congr 1; omega

end FreeGroupCommute

/-! ### Part 3: The counterexample graphs `G` and `H` and their cores -/

private def G : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> exact absurd (h0.symm.trans h1) (by decide)⟩

private def H : SimpleGraph (Fin 2) := ⊥

private def A : Set (Fin 4) := {2, 3}

private lemma noRedundant_G_A : NoRedundant G A := by
  intro a hred
  obtain ⟨_, W, hWne, hWlink⟩ := hred
  by_cases hWe : W = ∅
  · have h1 := (hWlink a).mp (by simp [hWe])
    exact (G.induce A).loopless.irrefl a h1
  · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hWe
    have hwall : ∀ w' ∈ W, w' = w := by
      intro w' hw'
      have haA : a.1.1 = 2 ∨ a.1.1 = 3 := by
        rcases a.2 with h2 | h3
        · left; exact congrArg Fin.val h2
        · right; exact congrArg Fin.val h3
      have hwA : w.1.1 = 2 ∨ w.1.1 = 3 := by
        rcases w.2 with h2 | h3
        · left; exact congrArg Fin.val h2
        · right; exact congrArg Fin.val h3
      have hw'A : w'.1.1 = 2 ∨ w'.1.1 = 3 := by
        rcases w'.2 with h2 | h3
        · left; exact congrArg Fin.val h2
        · right; exact congrArg Fin.val h3
      have hne1 : w.1.1 ≠ a.1.1 := fun h => hWne w hw (Subtype.ext (Fin.ext h))
      have hne2 : w'.1.1 ≠ a.1.1 := fun h => hWne w' hw' (Subtype.ext (Fin.ext h))
      exact Subtype.ext (Fin.ext (by omega))
    have hadj : (G.induce A).Adj a w := (hWlink w).mp (fun w' hw' => Or.inl (hwall w' hw').symm)
    have haA : a.1 = 2 ∨ a.1 = 3 := a.2
    rcases hadj with ⟨h0, _⟩ | ⟨h1, _⟩ <;> rcases haA with ha2 | ha3
    · exact absurd (h0.symm.trans ha2) (by decide)
    · exact absurd (h0.symm.trans ha3) (by decide)
    · exact absurd (h1.symm.trans ha2) (by decide)
    · exact absurd (h1.symm.trans ha3) (by decide)

private lemma isCore_G_A : IsCore G A := by
  refine ⟨noRedundant_G_A, ?_⟩
  intro B hAB hNR
  have h2B : (2 : Fin 4) ∈ B := hAB (Or.inl rfl)
  have h3B : (3 : Fin 4) ∈ B := hAB (Or.inr rfl)
  by_contra hsub
  have hex : ∃ x ∈ B, x ∉ A := Set.not_subset.mp hsub
  obtain ⟨x, hxB, hxA⟩ := hex
  have hx01 : x = 0 ∨ x = 1 := by
    have hlt : x.1 < 4 := x.2
    have hne2 : x.1 ≠ 2 := fun h => hxA (Or.inl (Fin.ext h))
    have hne3 : x.1 ≠ 3 := fun h => hxA (Or.inr (Fin.ext h))
    have h01 : x.1 = 0 ∨ x.1 = 1 := by omega
    rcases h01 with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  by_cases h01 : (0 : Fin 4) ∈ B ∧ (1 : Fin 4) ∈ B
  · -- In B containing 0, 1, 2, 3, vertex 3 is redundant with W = {0, 2}
    have hlink3 : WitnessesLink (G.induce B) ⟨3, h3B⟩ {⟨0, h01.1⟩, ⟨2, h2B⟩} := by
      intro u
      constructor
      · intro hu
        have h0 := hu ⟨0, h01.1⟩ (by simp)
        have h2 := hu ⟨2, h2B⟩ (by simp)
        have hu2 : u.1 = 2 := by
          rcases h2 with heq | hadj
          · exact congrArg Subtype.val heq
          · rcases hadj with ⟨h0', _⟩ | ⟨h1', _⟩
            · simp at h0'
            · simp at h1'
        rcases h0 with heq | hadj
        · exact absurd (hu2.symm.trans (congrArg Subtype.val heq) : (2 : Fin 4) = 0) (by decide)
        · rcases hadj with ⟨_, hu1⟩ | ⟨h01', _⟩
          · exact absurd (hu2.symm.trans (by simpa using hu1) : (2 : Fin 4) = 1) (by decide)
          · simp at h01'
      · intro hadj
        rcases hadj with ⟨h0, _⟩ | ⟨h1, _⟩
        · simp at h0
        · simp at h1
    refine hNR ⟨3, h3B⟩ ⟨⟨{⟨0, h01.1⟩, ⟨2, h2B⟩}, ?_, hlink3⟩,
        ⟨{⟨0, h01.1⟩, ⟨2, h2B⟩}, ?_, hlink3⟩⟩
    · intro w hw hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hadj with ⟨h0, _⟩ | ⟨h1, _⟩
      · simp at h0
      · simp at h1
    · intro w hw heq
      have hval : w.1 = 3 := congrArg Subtype.val heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp at hval
  · -- Exactly one of 0, 1 is in B; that vertex x is isolated in B and redundant with W = {2, 3}
    have hx_no_adj : ∀ u : B, ¬ (G.induce B).Adj ⟨x, hxB⟩ u := by
      intro u hadj
      rcases hadj with ⟨hx0, hu1⟩ | ⟨hx1, hu0⟩
      · exact h01 ⟨hx0 ▸ hxB, hu1 ▸ u.2⟩
      · exact h01 ⟨hu0 ▸ u.2, hx1 ▸ hxB⟩
    have hlink : WitnessesLink (G.induce B) ⟨x, hxB⟩ {⟨2, h2B⟩, ⟨3, h3B⟩} := by
      intro u
      constructor
      · intro hu
        have h2 := hu ⟨2, h2B⟩ (by simp)
        have h3 := hu ⟨3, h3B⟩ (by simp)
        have hu2 : u.1 = 2 := by
          rcases h2 with heq | hadj
          · exact congrArg Subtype.val heq
          · rcases hadj with ⟨h0', _⟩ | ⟨h1', _⟩
            · simp at h0'
            · simp at h1'
        have hu3 : u.1 = 3 := by
          rcases h3 with heq | hadj
          · exact congrArg Subtype.val heq
          · rcases hadj with ⟨h0', _⟩ | ⟨h1', _⟩
            · simp at h0'
            · simp at h1'
        exact absurd (hu2.symm.trans hu3) (by decide)
      · intro hadj
        exact absurd hadj (hx_no_adj u)
    refine hNR ⟨x, hxB⟩ ⟨⟨{⟨2, h2B⟩, ⟨3, h3B⟩}, ?_, hlink⟩, ⟨{⟨2, h2B⟩, ⟨3, h3B⟩}, ?_, hlink⟩⟩
    · intro w _
      exact hx_no_adj w
    · intro w hw heq
      have hval : w.1 = x := congrArg Subtype.val heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> rcases hx01 with rfl | rfl <;> simp at hval

private lemma isCore_H_univ : IsCore H Set.univ := by
  refine ⟨?_, fun B _ _ => Set.subset_univ B⟩
  intro a hred
  obtain ⟨_, W, hWne, hWlink⟩ := hred
  by_cases hWe : W = ∅
  · exact (hWlink a).mp (by simp [hWe])
  · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hWe
    have hwall : ∀ w' ∈ W, w' = w := by
      intro w' hw'
      have hne1 : w.1.1 ≠ a.1.1 := fun h => hWne w hw (Subtype.ext (Fin.ext h))
      have hne2 : w'.1.1 ≠ a.1.1 := fun h => hWne w' hw' (Subtype.ext (Fin.ext h))
      have ha2 : a.1.1 < 2 := a.1.2
      have hw2 : w.1.1 < 2 := w.1.2
      have hw'2 : w'.1.1 < 2 := w'.1.2
      exact Subtype.ext (Fin.ext (by omega))
    exact (hWlink w).mp (fun w' hw' => Or.inl (hwall w' hw').symm)

private def coreIso : (G.induce A) ≃g (H.induce (Set.univ : Set (Fin 2))) where
  toFun a := if a.1 = 2 then ⟨0, trivial⟩ else ⟨1, trivial⟩
  invFun b := if b.1 = 0 then ⟨2, Or.inl rfl⟩ else ⟨3, Or.inr rfl⟩
  left_inv a := by
    apply Subtype.ext
    rcases a.2 with h2 | h3
    · have h2' : a.1 = 2 := h2
      simp [h2']
    · have h3' : a.1 = 3 := h3
      simp [h3']
  right_inv b := by
    apply Subtype.ext
    have hlt : b.1.1 < 2 := b.1.2
    have h01 : b.1 = 0 ∨ b.1 = 1 := by
      have : b.1.1 = 0 ∨ b.1.1 = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  map_rel_iff' := by
    intro a b
    constructor
    · intro h; exact False.elim h
    · intro h
      rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ <;> rcases a.2 with h2 | h3
      · exact absurd (h0.symm.trans h2) (by decide)
      · exact absurd (h0.symm.trans h3) (by decide)
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact absurd (h1.symm.trans h3) (by decide)

/-! ### Part 4: Klein four-group witness for `RAAG G`, free equivalence for `RAAG H`, and FO sentence -/

private structure V4 where
  fst : Bool
  snd : Bool
  deriving DecidableEq

private instance : Group V4 where
  one := ⟨false, false⟩
  mul a b := ⟨xor a.fst b.fst, xor a.snd b.snd⟩
  inv a := a
  mul_assoc a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul a := by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  mul_one a := by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
  inv_mul_cancel a := by cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl

private lemma V4_sq_eq_one (z : V4) : z * z = 1 := by
  cases z with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl

private lemma V4_comm (a b : V4) : a * b = b * a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private def toV4Map : Fin 4 → V4
  | 0 => ⟨true, false⟩
  | 1 => ⟨false, true⟩
  | 2 => ⟨false, false⟩
  | 3 => ⟨false, false⟩

private def toV4 : RAAG G →* V4 :=
  PresentedGroup.toGroup (f := toV4Map) (by
    intro r hr
    rcases hr with ⟨u, v, _, rfl⟩
    simp only [map_mul, map_inv]
    set a := FreeGroup.lift toV4Map (FreeGroup.of u)
    set b := FreeGroup.lift toV4Map (FreeGroup.of v)
    rw [V4_comm a b, mul_assoc b a a⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel])

private lemma raagG_witness :
    ∃ x y : RAAG G, x * y = y * x ∧
      (∀ z : RAAG G, x = z * z → False) ∧
      (∀ z : RAAG G, y = z * z → False) ∧
      (∀ z : RAAG G, x * y = z * z → False) := by
  refine ⟨PresentedGroup.of 0, PresentedGroup.of 1, ?_, ?_, ?_, ?_⟩
  · have hrel : FreeGroup.of (0 : Fin 4) * FreeGroup.of 1 *
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ ∈ relators G :=
      ⟨0, 1, Or.inl ⟨rfl, rfl⟩, rfl⟩
    have hq : PresentedGroup.mk (relators G)
        (FreeGroup.of (0 : Fin 4) * FreeGroup.of 1 *
          (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = 1 :=
      PresentedGroup.one_of_mem hrel
    simp only [map_mul, map_inv] at hq
    set a : RAAG G := PresentedGroup.of (rels := relators G) (0 : Fin 4)
    set b : RAAG G := PresentedGroup.of (rels := relators G) (1 : Fin 4)
    have h01 : a * b * a⁻¹ * b⁻¹ = 1 := hq
    have h1 : a * b * a⁻¹ = b := eq_of_mul_inv_eq_one h01
    have h2 : a * b = b * a := by
      calc a * b = (a * b * a⁻¹) * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = b * a := by rw [h1]
    exact h2
  · intro z hz
    have h := congrArg toV4 hz
    rw [map_mul, V4_sq_eq_one] at h
    have h0 : toV4 (PresentedGroup.of 0) = ⟨true, false⟩ := by
      simp [toV4, PresentedGroup.toGroup.of, toV4Map]
    rw [h0] at h
    exact absurd h (by decide)
  · intro z hz
    have h := congrArg toV4 hz
    rw [map_mul, V4_sq_eq_one] at h
    have h1 : toV4 (PresentedGroup.of 1) = ⟨false, true⟩ := by
      simp [toV4, PresentedGroup.toGroup.of, toV4Map]
    rw [h1] at h
    exact absurd h (by decide)
  · intro z hz
    have h := congrArg toV4 hz
    rw [map_mul, map_mul, V4_sq_eq_one] at h
    have h0 : toV4 (PresentedGroup.of 0) = ⟨true, false⟩ := by
      simp [toV4, PresentedGroup.toGroup.of, toV4Map]
    have h1 : toV4 (PresentedGroup.of 1) = ⟨false, true⟩ := by
      simp [toV4, PresentedGroup.toGroup.of, toV4Map]
    rw [h0, h1] at h
    exact absurd h (by decide)

private def raagHToFree : RAAG H →* FreeGroup (Fin 2) :=
  PresentedGroup.toGroup (f := FreeGroup.of) (by
    intro r hr
    rcases hr with ⟨u, v, hadj, _⟩
    exact False.elim hadj)

private lemma raagHToFree_mk (w : FreeGroup (Fin 2)) :
    raagHToFree (PresentedGroup.mk (relators H) w) = w := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro x
    change raagHToFree (PresentedGroup.of x) = FreeGroup.of x
    simp [raagHToFree, PresentedGroup.toGroup.of]
  · intro x ih
    rw [map_inv, map_inv, ih]
  · intro x y ihx ihy
    rw [map_mul, map_mul, ihx, ihy]

private lemma raagH_square_dichotomy (x y : RAAG H) (h : x * y = y * x)
    (hx : ∀ z : RAAG H, x = z * z → False)
    (hy : ∀ z : RAAG H, y = z * z → False)
    (hxy : ∀ z : RAAG H, x * y = z * z → False) : False := by
  have hcomm : raagHToFree x * raagHToFree y = raagHToFree y * raagHToFree x := by
    rw [← map_mul, ← map_mul, h]
  have hmk_left : ∀ a : RAAG H, PresentedGroup.mk (relators H) (raagHToFree a) = a := by
    intro a
    refine QuotientGroup.induction_on a ?_
    intro w
    change PresentedGroup.mk (relators H) (raagHToFree (PresentedGroup.mk (relators H) w)) =
      PresentedGroup.mk (relators H) w
    rw [raagHToFree_mk]
  refine freeGroup_square_dichotomy (raagHToFree x) (raagHToFree y) hcomm ?_ ?_ ?_
  · intro z hz
    refine hx (PresentedGroup.mk (relators H) z) ?_
    rw [← hmk_left x, hz, map_mul]
  · intro z hz
    refine hy (PresentedGroup.mk (relators H) z) ?_
    rw [← hmk_left y, hz, map_mul]
  · intro z hz
    refine hxy (PresentedGroup.mk (relators H) z) ?_
    rw [← hmk_left (x * y), map_mul, hz, map_mul]

/-! ### Part 5: First-order sentence in `groupLanguage` -/

private def mulTerm {α : Type} (t₁ t₂ : groupLanguage.Term α) : groupLanguage.Term α :=
  Language.Term.func GroupSymbol.mul ![t₁, t₂]

private def var2 (i : Fin 2) : groupLanguage.Term (Empty ⊕ Fin 2) :=
  Language.Term.var (Sum.inr i)

private def var3 (i : Fin 3) : groupLanguage.Term (Empty ⊕ Fin 3) :=
  Language.Term.var (Sum.inr i)

private def notSquare (t : groupLanguage.Term (Empty ⊕ Fin 3)) :
    groupLanguage.BoundedFormula Empty 2 :=
  Language.BoundedFormula.all
    (Language.BoundedFormula.imp
      (Language.BoundedFormula.equal t (mulTerm (var3 2) (var3 2)))
      Language.BoundedFormula.falsum)

private def sepSentence : groupLanguage.Sentence :=
  Language.BoundedFormula.all <|
  Language.BoundedFormula.all <|
    Language.BoundedFormula.imp
      (Language.BoundedFormula.equal
        (mulTerm (var2 0) (var2 1))
        (mulTerm (var2 1) (var2 0)))
    (Language.BoundedFormula.imp
      (notSquare (var3 0))
    (Language.BoundedFormula.imp
      (notSquare (var3 1))
    (Language.BoundedFormula.imp
      (notSquare (mulTerm (var3 0) (var3 1)))
      Language.BoundedFormula.falsum)))

private lemma realize_sepSentence (M : Type) [Group M] :
    @Language.Sentence.Realize groupLanguage M (groupStructure M) sepSentence ↔
      ∀ x y : M, x * y = y * x →
        (∀ z : M, x = z * z → False) →
        (∀ z : M, y = z * z → False) →
        (∀ z : M, x * y = z * z → False) →
        False := by
  let _ : groupLanguage.Structure M := groupStructure M
  change Language.Sentence.Realize M sepSentence ↔ _
  simp only [Language.Sentence.Realize, Language.Formula.Realize, sepSentence, notSquare,
    mulTerm, var2, var3, Language.BoundedFormula.Realize]
  rfl

end OMA.Disproof_arxiv_2106_03782

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_03782.main) := by
  intro hmain
  open OMA.S_arxiv_2106_03782 OMA.Disproof_arxiv_2106_03782 in
  have hiff := hmain (Fin 4) (Fin 2) G H
  have hrhs : ∃ (A' : Set (Fin 4)) (B' : Set (Fin 2)),
      IsCore G A' ∧ IsCore H B' ∧ Nonempty ((G.induce A') ≃g (H.induce B')) :=
    ⟨A, Set.univ, isCore_G_A, isCore_H_univ, ⟨coreIso⟩⟩
  have hee := hiff.mpr hrhs
  have hsent :=
    (@FirstOrder.Language.ElementarilyEquivalent.realize_sentence
      groupLanguage (RAAG G) (RAAG H)
      (groupStructure (RAAG G)) (groupStructure (RAAG H)) hee sepSentence)
  have hH : @FirstOrder.Language.Sentence.Realize groupLanguage (RAAG H)
      (groupStructure (RAAG H)) sepSentence :=
    (realize_sepSentence (RAAG H)).mpr raagH_square_dichotomy
  have hG : @FirstOrder.Language.Sentence.Realize groupLanguage (RAAG G)
      (groupStructure (RAAG G)) sepSentence := hsent.mpr hH
  have hG' := (realize_sepSentence (RAAG G)).mp hG
  obtain ⟨x, y, hcomm, hx, hy, hxy⟩ := raagG_witness
  exact hG' x y hcomm hx hy hxy
