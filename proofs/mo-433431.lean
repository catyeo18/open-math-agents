import OMAStatements.S_mo_433431
import Mathlib

/-!
Doubling is injective on ℤ (omega). An integer reduces to 0 mod 2 iff 2 divides it. In ZMod 2,
doubling sends both 0 and 1 to 0, so it is not injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨fun a b h => ?_, fun x => ?_, fun h => ?_⟩
  · have h' : 2 * a = 2 * b := h
    omega
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by exact_mod_cast hy⟩, fun ⟨y, hy⟩ => ⟨y, by exact_mod_cast hy⟩⟩
  · exact absurd (h (show (2 : ZMod 2) * 0 = 2 * 1 by decide)) (by decide)
