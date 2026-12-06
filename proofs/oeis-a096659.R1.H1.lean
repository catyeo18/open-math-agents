import OMAReductions.R_oeis_a096659_R1
import Mathlib

-- Step oeis-a096659.R1.H1: hypothesis H1 of reduction oeis-a096659.R1

/-!
# oeis-a096659.R1.H1

For each `1 ≤ n ≤ 20` a listed constant `C` makes `x ^ 2 + (2 n - 1) x + C` prime for all
`x ≤ n` (values below 1700, trial division in the kernel).
-/

namespace A096659W

def C : List ℕ := [0, 3, 3, 5, 23, 31, 47, 59, 13, 29, 17, 37, 23, 47, 73, 251, 281, 313, 347, 383, 421]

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

def chk (n : ℕ) : Bool :=
  (List.range (n + 1)).all (fun x => ptest (x ^ 2 + (2 * n - 1) * x + C.getD n 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_all : ∀ n < 21, 1 ≤ n → chk n = true := by
  decide +kernel

end A096659W

open A096659W in
theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 := by
  intro n h1 h20
  refine ⟨C.getD n 0, fun x hx => ?_⟩
  have h := chk_all n (by omega) h1
  rw [chk, List.all_eq_true] at h
  exact (ptest_iff _).mp (h x (List.mem_range.mpr (by omega)))
