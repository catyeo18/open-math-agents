import OMAReductions.R_oeis_a362001_R1

/-! Step oeis-a362001.R1.H1: for `328 ≤ k ≤ 350` the decimal digits of `k ^ 2` form a sublist
of those of `2 ^ k`. Digits with explicit fuel agree with `Nat.digits 10` below `10 ^ fuel`;
the range is one kernel computation. -/

namespace A362001Range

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

theorem check : ∀ k < 351, 328 ≤ k →
    k ^ 2 < 10 ^ 120 ∧ 2 ^ k < 10 ^ 120 ∧ (dg 120 (k ^ 2)).Sublist (dg 120 (2 ^ k)) := by
  decide +kernel

end A362001Range

theorem OMA.solution : OMA.R_oeis_a362001_R1.H1 := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  have h := A362001Range.check k (by omega) hk.1
  rw [← A362001Range.dg_eq 120 _ h.1, ← A362001Range.dg_eq 120 _ h.2.1]
  exact h.2.2
