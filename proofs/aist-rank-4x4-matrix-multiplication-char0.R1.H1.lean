import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1
import Mathlib

namespace OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1

theorem matrix_multiplication_structure_tensor : H1 := by
  intro n A B i k
  rw [Matrix.mul_apply]
  symm
  rw [Fintype.sum_prod_type]
  calc
    (∑ a : Fin n, ∑ b : Fin n, ∑ q : Fin n × Fin n,
        (if b = q.1 ∧ q.2 = k ∧ i = a then (1 : ℚ) else 0) * (A a b * B q.1 q.2))
        = ∑ a : Fin n, ∑ b : Fin n,
            (if i = a then A a b * B b k else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases hia : i = a
          · subst a
            rw [Finset.sum_eq_single (b, k)]
            · simp
            · intro q _ hq
              have hnot : ¬ (b = q.1 ∧ q.2 = k ∧ i = i) := by
                rintro ⟨h1, h2, -⟩
                exact hq (Prod.ext h1.symm h2)
              rw [if_neg hnot, zero_mul]
            · simp
          · rw [if_neg hia]
            apply Finset.sum_eq_zero
            intro q _
            have hnot : ¬ (b = q.1 ∧ q.2 = k ∧ i = a) := by
              rintro ⟨-, -, hia'⟩
              exact hia hia'
            rw [if_neg hnot, zero_mul]
    _ = ∑ j : Fin n, A i j * B j k := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro a _ ha
            apply Finset.sum_eq_zero
            intro b _
            have hia : i ≠ a := fun h => ha h.symm
            simp [hia]
          · simp

end OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H1 :=
  OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.matrix_multiplication_structure_tensor
