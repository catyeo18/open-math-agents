import OMAStatements.S_mo_168721
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

-- Pad: the map w ↦ A (w padded with zeros) from ℝ^(k+1) to ℝ^k has a nonzero kernel by rank-nullity.

namespace OMA.P168721

/-- Padding a vector of length `k + 1` with zeros. -/
noncomputable def pad (k n : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun j : Fin n =>
    if h : j.val < k + 1 then LinearMap.proj (⟨j.val, h⟩ : Fin (k + 1)) else 0

theorem pad_apply (k n : ℕ) (w : Fin (k + 1) → ℝ) (j : Fin n) :
    pad k n w j = if h : j.val < k + 1 then w ⟨j.val, h⟩ else 0 := by
  unfold pad
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

end OMA.P168721

open OMA.P168721 in
theorem OMA.solution : type_of% @OMA.S_mo_168721.main := by
  intro k n hkn A
  let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) := A.mulVecLin ∘ₗ pad k n
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨pad k n w, ?_, ?_, ?_⟩
  · intro h0
    apply hw0
    funext i
    have hi : (i.val : ℕ) < n := by omega
    have e := congrFun h0 ⟨i.val, hi⟩
    rw [pad_apply] at e
    simpa [i.isLt] using e
  · exact LinearMap.mem_ker.1 hw
  · intro j hj
    rw [pad_apply]
    have : ¬ j.val < k + 1 := by omega
    simp [this]
