import OMAReductions.R_oeis_a284919_R1
import Mathlib

-- Step oeis-a284919.R1.H1: hypothesis H1 of reduction oeis-a284919.R1

/-!
# oeis-a284919.R1.H1

If `3 ∣ E` then `E = 6 k` (as `E` is even) with `2 ≤ k ≤ 150`, and a listed prime `p` makes
`6 k - p` and `6 k + p` prime (trial division in the kernel), so `E` is not a term. Otherwise
`E` is coprime to `3`.
-/

namespace A284919W

def W : List ℕ := [0, 0, 5, 5, 5, 7, 5, 5, 5, 7, 7, 5, 11, 5, 5, 7, 7, 5, 5, 13, 7, 13, 5, 11, 5, 13, 7, 5, 5, 7, 13, 5, 19, 31, 7, 13, 17, 11, 5, 5, 11, 5, 11, 19, 7, 7, 5, 11, 5, 13, 7, 43, 5, 41, 7, 17, 23, 5, 11, 5, 7, 7, 59, 5, 5, 7, 13, 19, 11, 5, 11, 5, 11, 5, 5, 7, 7, 5, 11, 13, 19, 23, 29, 11, 5, 11, 7, 19, 19, 13, 17, 23, 5, 11, 7, 7, 67, 5, 11, 7, 7, 7, 5, 41, 7, 11, 5, 11, 5, 7, 13, 7, 11, 5, 7, 29, 5, 41, 31, 5, 19, 7, 41, 5, 17, 7, 5, 11, 29, 13, 7, 43, 5, 11, 7, 13, 5, 61, 31, 5, 13, 7, 29, 5, 43, 7, 53, 5, 31, 13, 19]

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def chk (k : ℕ) : Bool :=
  ptest (W.getD k 0) && decide (W.getD k 0 < 6 * k) && ptest (6 * k - W.getD k 0) &&
    ptest (6 * k + W.getD k 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_all : ∀ k < 151, 2 ≤ k → chk k = true := by
  decide +kernel

end A284919W

open A284919W in
theorem OMA.solution : OMA.R_oeis_a284919_R1.H1 := by
  intro E hE hIn hpos h6
  by_cases h3 : 3 ∣ E
  · exfalso
    obtain ⟨⟨m, hm⟩, hno⟩ := hIn
    have h6d : 6 ∣ E := by omega
    obtain ⟨k, rfl⟩ := h6d
    apply hno
    have h := chk_all k (by omega) (by omega)
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩ := h
    exact ⟨W.getD k 0, (ptest_iff _).mp h1, h2, (ptest_iff _).mp h3', (ptest_iff _).mp h4⟩
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    exact h3
