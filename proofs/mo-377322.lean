import OMAStatements.S_mo_377322
import Mathlib

/-!
A bimodule map `f` out of the ring is determined by `f 1`, since `f r = r • f 1`, and `f 1` is
central because `r • f 1 = f r = f 1` acted on by `r` from the right. Conversely for a central
point `m` the map `r ↦ r • m` is left linear, and it is right linear because the two actions
commute and agree on `m`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377322.main := by
  intro R M _ _ _ _ _
  refine ⟨{ toFun := fun f => ⟨f.1 1, fun r => ?_⟩
            invFun := fun m => ⟨{ toFun := fun r => r • m.1
                                  map_zero' := zero_smul R m.1
                                  map_add' := fun a b => add_smul a b m.1 },
              fun a b => mul_smul a b m.1, fun a b => ?_⟩
            left_inv := fun f => Subtype.ext (AddMonoidHom.ext fun r =>
              (f.2.1 r 1).symm.trans (congrArg f.1 (mul_one r)))
            right_inv := fun m => Subtype.ext (one_smul R m.1) }, fun f => rfl⟩
  · rw [← f.2.1 r 1, ← f.2.2 1 r, mul_one, one_mul]
  · show (a * b) • m.1 = MulOpposite.op b • a • m.1
    rw [mul_smul, m.2 b, smul_comm]
