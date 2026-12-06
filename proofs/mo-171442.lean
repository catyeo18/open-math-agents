import OMAStatements.S_mo_171442
import Mathlib

/-!
For every r, b s * r - Psi r ≤ b s * s - Psi s, because Psi s - Psi r is the integral of b from r
to s, which is at most (s - r) * b s by monotonicity of b (on either side of s). So the supremum
defining PsiStar (b s) is attained at r = s, and PsiStar (b s) + Psi s = s * b s.
-/

theorem OMA.solution : type_of% @OMA.S_mo_171442.main := by
  intro b hb hmono _ s
  have hbound : ∀ r, b s * r - OMA.S_mo_171442.Psi b r ≤ b s * s - OMA.S_mo_171442.Psi b s := by
    intro r
    have hint : OMA.S_mo_171442.Psi b s - OMA.S_mo_171442.Psi b r = ∫ u in r..s, b u := by
      show (∫ u in (0 : ℝ)..s, b u) - (∫ u in (0 : ℝ)..r, b u) = _
      exact intervalIntegral.integral_interval_sub_left (hb.intervalIntegrable _ _)
        (hb.intervalIntegrable _ _)
    rcases le_total r s with hrs | hsr
    · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hrs (hb.intervalIntegrable r s)
        (continuous_const.intervalIntegrable r s) (fun x hx => hmono hx.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hsr (continuous_const.intervalIntegrable s r)
        (hb.intervalIntegrable s r) (fun x hx => hmono hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      rw [intervalIntegral.integral_symm] at hint
      linarith
  have hsup : OMA.S_mo_171442.PsiStar b (b s) = b s * s - OMA.S_mo_171442.Psi b s := by
    rw [OMA.S_mo_171442.PsiStar]
    apply le_antisymm
    · exact ciSup_le hbound
    · exact le_ciSup (f := fun r => b s * r - OMA.S_mo_171442.Psi b r)
        ⟨b s * s - OMA.S_mo_171442.Psi b s, by rintro _ ⟨r, rfl⟩; exact hbound r⟩ s
  rw [hsup]
  ring
