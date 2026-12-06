import OMAStatements.S_arxiv_2406_08674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ E ext
  have h : ∑ v, OMA.S_arxiv_2406_08674.internalDegree E v = 2 * Multiset.card E := by
    unfold OMA.S_arxiv_2406_08674.internalDegree
    rw [Multiset.sum_count_eq_card (by simp)]
    simp
    ring
  have h' : (∑ v, (OMA.S_arxiv_2406_08674.internalDegree E v : ℝ)) = 2 * (Multiset.card E : ℝ) := by
    exact_mod_cast h
  rw [← Finset.mul_sum]
  congr 1
  simp only [Nat.cast_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ]
  rw [h']
  simp
  ring
