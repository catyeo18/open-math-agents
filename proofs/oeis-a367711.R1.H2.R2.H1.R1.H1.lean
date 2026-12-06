import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1

namespace OMA.F1A367711A

open OMA.S_oeis_a367711

/-- `next l = v` from membership of `v` and the failure of every smaller candidate. -/
theorem next_eq (l : List ℕ) (s v : ℕ) (hs : sopfr (l.headD 0) = s)
    (hv : 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v s)
    (hmin : ∀ m < v, ¬ (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s)) : next l = v := by
  unfold next
  rw [hs]
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra h
  exact hmin m (by omega) hm

theorem t0 : terms 0 = [2] := rfl

theorem t1 : terms 1 = [4, 2] := by
  rw [show terms 1 = next (terms 0) :: terms 0 from rfl, t0,
    next_eq [2] 2 4 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t2 : terms 2 = [6, 4, 2] := by
  rw [show terms 2 = next (terms 1) :: terms 1 from rfl, t1,
    next_eq [4, 2] 4 6 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t3 : terms 3 = [5, 6, 4, 2] := by
  rw [show terms 3 = next (terms 2) :: terms 2 from rfl, t2,
    next_eq [6, 4, 2] 5 5 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t4 : terms 4 = [10, 5, 6, 4, 2] := by
  rw [show terms 4 = next (terms 3) :: terms 3 from rfl, t3,
    next_eq [5, 6, 4, 2] 5 10 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t5 : terms 5 = [7, 10, 5, 6, 4, 2] := by
  rw [show terms 5 = next (terms 4) :: terms 4 from rfl, t4,
    next_eq [10, 5, 6, 4, 2] 7 7 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t6 : terms 6 = [14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 6 = next (terms 5) :: terms 5 from rfl, t5,
    next_eq [7, 10, 5, 6, 4, 2] 7 14 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t7 : terms 7 = [3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 7 = next (terms 6) :: terms 6 from rfl, t6,
    next_eq [14, 7, 10, 5, 6, 4, 2] 9 3 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem a1 : a 1 = 2 := by
  rw [a, if_neg (by norm_num), t1]
  decide +kernel

theorem a2 : a 2 = 4 := by
  rw [a, if_neg (by norm_num), t2]
  decide +kernel

theorem a3 : a 3 = 6 := by
  rw [a, if_neg (by norm_num), t3]
  decide +kernel

theorem a4 : a 4 = 5 := by
  rw [a, if_neg (by norm_num), t4]
  decide +kernel

theorem a5 : a 5 = 10 := by
  rw [a, if_neg (by norm_num), t5]
  decide +kernel

theorem a6 : a 6 = 7 := by
  rw [a, if_neg (by norm_num), t6]
  decide +kernel

theorem a7 : a 7 = 14 := by
  rw [a, if_neg (by norm_num), t7]
  decide +kernel

/-- The first seven terms are `2, 4, 6, 5, 10, 7, 14`. -/
theorem H1_holds : OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H1 := by
  intro n hn1 hn8
  interval_cases n <;> simp only [a1, a2, a3, a4, a5, a6, a7]
  all_goals norm_num


end OMA.F1A367711A

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H1 := OMA.F1A367711A.H1_holds
