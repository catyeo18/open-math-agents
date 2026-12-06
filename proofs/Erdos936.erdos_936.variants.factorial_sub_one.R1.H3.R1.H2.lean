import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1.H2 := by
  intro x y hx hy
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors)]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
