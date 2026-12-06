import OMAStatements.S_mo_452713
import Mathlib

/-!
Take the constant C = (|M| + 1) / vol(Ω). A constant function has zero derivative, and the
integral of the constant |C| = C over Ω is vol(Ω) * C = |M| + 1 > M.
-/

theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  refine ⟨(|M| + 1) / MeasureTheory.volume.real Ω, fun x => hasFDerivAt_const _ x, ?_⟩
  have hC : 0 < (|M| + 1) / MeasureTheory.volume.real Ω := div_pos (by positivity) hΩ
  rw [MeasureTheory.setIntegral_const, abs_of_pos hC, smul_eq_mul, mul_div_cancel₀ _ hΩ.ne']
  linarith [le_abs_self M]
