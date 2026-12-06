import OMAStatements.S_mo_57501
import Mathlib

/-!
The third equation forces q = i*i = -1; then the first equation compares j*j*(-1) = 1
with (j*i)*(j*i) = -1, and the real parts differ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, -, h3⟩
  rw [one_mul, one_mul, one_mul] at h3
  subst h3
  have := congrArg QuaternionAlgebra.re h1
  have i0 : OMA.S_mo_57501.qi.re = 0 := rfl
  have i1 : OMA.S_mo_57501.qi.imI = 1 := rfl
  have i2 : OMA.S_mo_57501.qi.imJ = 0 := rfl
  have i3 : OMA.S_mo_57501.qi.imK = 0 := rfl
  have j0 : OMA.S_mo_57501.qj.re = 0 := rfl
  have j1 : OMA.S_mo_57501.qj.imI = 0 := rfl
  have j2 : OMA.S_mo_57501.qj.imJ = 1 := rfl
  have j3 : OMA.S_mo_57501.qj.imK = 0 := rfl
  norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    i0, i1, i2, i3, j0, j1, j2, j3] at this
