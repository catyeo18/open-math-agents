import OMAStatements.S_mo_371902
import Mathlib

namespace RL371902
open Matrix

lemma sum_entry_mul (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, X i j * Y i j = trace (X * Yᵀ) := by
  simp [Matrix.trace, Matrix.mul_apply]

lemma key (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    ∑ i, ∑ j, (U * diagonal a * Uᵀ) i j * (V * diagonal b * Vᵀ) i j =
      ∑ k, ∑ l, a k * b l * ((Uᵀ * V) k l)^2 := by
  rw [sum_entry_mul]
  have e : (U * diagonal a * Uᵀ) * (V * diagonal b * Vᵀ)ᵀ =
      U * (diagonal a * (Uᵀ * V) * diagonal b * Vᵀ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  have e2 : diagonal a * (Uᵀ * V) * diagonal b * Vᵀ * U =
      diagonal a * (Uᵀ * V) * diagonal b * (Uᵀ * V)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [e2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma diag_form (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  have h1 : (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℝ) = hA.eigenvalues := by
    funext i; simp
  rw [h1]
  congr 1

lemma orth1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma orth2 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem hw (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin n), ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 ≤
      ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  set U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  set V := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hV
  set a := hA.eigenvalues with ha
  set b := hB.eigenvalues with hb
  have hAd : A = U * diagonal a * Uᵀ := diag_form n A hA
  have hBd : B = V * diagonal b * Vᵀ := diag_form n B hB
  set W := Uᵀ * V with hW
  have hWW : W * Wᵀ = 1 := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, orth2 n B hB, Matrix.one_mul, orth1 n A hA]
  have hWW' : Wᵀ * W = 1 := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, orth2 n A hA, Matrix.one_mul, orth1 n B hB]
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => (W k l)^2 with hS
  have hSds : S ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => by simp [hS]; positivity, fun i => ?_, fun j => ?_⟩
    · have := congrFun (congrFun hWW i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
      simp only [hS, Matrix.of_apply, sq]
      exact this
    · have := congrFun (congrFun hWW' j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
      simp only [hS, Matrix.of_apply, sq]
      exact this
  let f : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M => ∑ k, ∑ l, a k * b l * M k l
  have hf : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ s t _ _ _ => le_of_eq ?_⟩
    simp only [f, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hSds
  obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := hf.exists_ge_of_mem_convexHull (Set.subset_univ _) hSds
  have hfσ : f (σ.permMatrix ℝ) = ∑ k, a k * b (σ k) := by
    simp [f, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hfS : f S = ∑ k, ∑ l, a k * b l * (W k l)^2 := by simp [f, hS]
  refine ⟨σ, ?_⟩
  have hexp : ∑ i, ∑ j, (A i j - B i j) ^ 2 =
      ∑ i, ∑ j, A i j * A i j + ∑ i, ∑ j, B i j * B i j - 2 * ∑ i, ∑ j, A i j * B i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hAA : ∑ i, ∑ j, A i j * A i j = ∑ k, a k ^ 2 := by
    conv_lhs => rw [hAd]
    rw [key, orth1 n A hA]
    simp [Matrix.one_apply, sq]
  have hBB : ∑ i, ∑ j, B i j * B i j = ∑ k, b k ^ 2 := by
    conv_lhs => rw [hBd]
    rw [key, orth1 n B hB]
    simp [Matrix.one_apply, sq]
  have hAB : ∑ i, ∑ j, A i j * B i j = ∑ k, ∑ l, a k * b l * (W k l)^2 := by
    conv_lhs => rw [hAd, hBd]
    rw [key]
  have hbσ : ∑ k, b (σ k) ^ 2 = ∑ k, b k ^ 2 := Equiv.sum_comp σ (fun k => b k ^ 2)
  have hlhs : ∑ i, (a i - b (σ i)) ^ 2 =
      ∑ k, a k ^ 2 + ∑ k, b (σ k) ^ 2 - 2 * ∑ k, a k * b (σ k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlhs, hexp, hAA, hBB, hAB, hbσ, ← hfσ, ← hfS]
  linarith

end RL371902

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_371902.main := by
  intro n block A hA
  have hB : (OMA.S_mo_371902.blockApprox block A).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [OMA.S_mo_371902.blockApprox, Matrix.of_apply, star_trivial]
    by_cases h : block i = block j
    · simp only [h, if_true]; simpa using hA.apply i j
    · have h' : ¬ block j = block i := fun e => h e.symm
      simp only [h, h', if_false]
  obtain ⟨σ, hσ⟩ := RL371902.hw n A _ hA hB
  refine ⟨hB, σ, le_trans hσ (le_of_eq ?_)⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [OMA.S_mo_371902.blockApprox, Matrix.of_apply]
  split_ifs <;> ring
