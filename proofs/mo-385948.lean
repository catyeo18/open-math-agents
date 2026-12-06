import OMAStatements.S_mo_385948
import Mathlib

open OMA.S_mo_385948 in
theorem OMA.expand385948 (p n : ℕ) (A B : Matrix (Fin n) (Fin n) (ZMod p)) (l m : Fin n → ZMod p) :
    (A * Matrix.diagonal l + B * Matrix.diagonal m).permanent =
     ∑ s : Finset (Fin n), (∏ i ∈ s, l i) * (∏ i ∈ Finset.univ \ s, m i) * (mixedColumns A B s).permanent := by
  classical
  simp only [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal, Finset.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∏ i ∈ s, A (σ i) i * l i = (∏ i ∈ s, l i) * ∏ i ∈ s, mixedColumns A B s (σ i) i := by
    rw [mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => by simp [mixedColumns, hi]
  have h2 : ∏ i ∈ Finset.univ \ s, B (σ i) i * m i = (∏ i ∈ Finset.univ \ s, m i) * ∏ i ∈ Finset.univ \ s, mixedColumns A B s (σ i) i := by
    rw [mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => by simp_all [mixedColumns]
  rw [h1, h2, ← Finset.prod_mul_prod_compl s (fun i => mixedColumns A B s (σ i) i)]
  simp only [Finset.compl_eq_univ_sdiff]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  intro p n _ _ A B _ _
  constructor
  · intro h s
    classical
    have key := h (fun i => if i ∈ s then 1 else 0) (fun i => if i ∈ s then 0 else 1)
    have hM : A * Matrix.diagonal (fun i => if i ∈ s then (1 : ZMod p) else 0)
        + B * Matrix.diagonal (fun i => if i ∈ s then (0 : ZMod p) else 1)
        = OMA.S_mo_385948.mixedColumns A B s := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_diagonal, OMA.S_mo_385948.mixedColumns]
      split_ifs <;> simp
    rw [hM] at key
    convert key
  · intro h l m
    rw [OMA.expand385948]
    exact Finset.sum_eq_zero fun s _ => by rw [h s, mul_zero]
