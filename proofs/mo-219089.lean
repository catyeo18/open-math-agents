import OMAStatements.S_mo_219089
import Mathlib

/-!
Write `σ` for the index shift. If `q σ q = p` then `(q σ) ^ 2 = (q σ q) σ = p σ`, and if
`r ^ 2 = p σ` then `(r σ⁻¹) σ (r σ⁻¹) = r ^ 2 σ⁻¹ = p`. The two maps `q ↦ q σ` and `r ↦ r σ⁻¹` are
inverse to each other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219089.main := by
  intro n k _ _ p
  refine ⟨{ toFun := fun q => ⟨q.val * OMA.S_mo_219089.indexShift n k, ?_⟩
            invFun := fun r => ⟨r.val * (OMA.S_mo_219089.indexShift n k)⁻¹, ?_⟩
            left_inv := fun q => Subtype.ext (mul_inv_cancel_right _ _)
            right_inv := fun r => Subtype.ext (inv_mul_cancel_right _ _) },
    fun q => rfl, fun r => rfl⟩
  · have h : q.val * OMA.S_mo_219089.indexShift n k * q.val = p := q.2
    calc (q.val * OMA.S_mo_219089.indexShift n k) ^ 2
        = q.val * OMA.S_mo_219089.indexShift n k * q.val * OMA.S_mo_219089.indexShift n k := by
          simp only [pow_two, mul_assoc]
      _ = p * OMA.S_mo_219089.indexShift n k := by rw [h]
  · have h : r.val ^ 2 = p * OMA.S_mo_219089.indexShift n k := r.2
    show r.val * (OMA.S_mo_219089.indexShift n k)⁻¹ * OMA.S_mo_219089.indexShift n k *
      (r.val * (OMA.S_mo_219089.indexShift n k)⁻¹) = p
    calc r.val * (OMA.S_mo_219089.indexShift n k)⁻¹ * OMA.S_mo_219089.indexShift n k *
          (r.val * (OMA.S_mo_219089.indexShift n k)⁻¹)
        = r.val ^ 2 * (OMA.S_mo_219089.indexShift n k)⁻¹ := by
          rw [inv_mul_cancel_right, pow_two, mul_assoc]
      _ = p := by rw [h, mul_inv_cancel_right]
