import OMAReductions.R_oeis_a339624_R1

/-! Step oeis-a339624.R1.H1: no `n ^ k` with `2 ≤ n ≤ 25`, `5 ≤ k ≤ 12` is a decimal
palindrome. Digits with explicit fuel agree with `Nat.digits 10` below `10 ^ fuel`; the box is
one kernel computation. -/

namespace A339624Box

/-- Decimal digits (least significant first) with explicit fuel. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ f n : ℕ, n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · have hlt : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using hn
      rw [dg, if_neg h0, ih _ hlt, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]

/-- The property checked at each pair of the box. -/
def good (n k : ℕ) : Prop := n ^ k < 10 ^ 20 ∧ (dg 20 (n ^ k)).reverse ≠ dg 20 (n ^ k)

instance (n k : ℕ) : Decidable (good n k) := by unfold good; infer_instance

theorem check : ∀ n < 26, 2 ≤ n → ∀ k < 13, 5 ≤ k → good n k := by
  decide +kernel

end A339624Box

theorem OMA.solution : OMA.R_oeis_a339624_R1.H1 := by
  intro n hn k hk
  rw [Finset.mem_Icc] at hn hk
  have h : A339624Box.good n k := A339624Box.check n (by omega) hn.1 k (by omega) hk.1
  unfold OMA.S_oeis_a339624.Pal
  rw [← A339624Box.dg_eq 20 _ h.1]
  exact h.2
