import OMAStatements.S_mo_269372
import Mathlib

open TensorProduct WithConv

theorem OMA.key {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (f g : Module.Dual k H) (x : H) :
    ofConv (toConv f * toConv g) x = g (OMA.S_mo_269372.regularComponent k H f x) := by
  change LinearMap.mul' k k (TensorProduct.map f g (Coalgebra.comul x)) = _
  simp only [OMA.S_mo_269372.regularComponent, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe]
  induction (Coalgebra.comul (R := k) x) using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [map_smul, smul_eq_mul]
  | add a b ha hb => simp_all [map_add]

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  constructor
  · unfold OMA.S_mo_269372.dualCoaction
    rw [LinearEquiv.symm_apply_eq, LinearMap.ext_iff]
    simp [dualTensorHom_apply]
  · constructor
    · intro h g
      ext x
      rw [OMA.key, h]
      simp [map_smul, smul_eq_mul, mul_comm]
    · intro h x
      have hg : ∀ g : Module.Dual k H,
          g (OMA.S_mo_269372.regularComponent k H f x - f x • (1 : H)) = 0 := by
        intro g
        have := congrArg (fun F : WithConv (H →ₗ[k] k) => ofConv F x) (h g)
        simp only [OMA.key] at this
        rw [map_sub, this]
        simp [map_smul, smul_eq_mul, mul_comm]
      exact sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp hg)
