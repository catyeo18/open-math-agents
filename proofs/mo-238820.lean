import OMAStatements.S_mo_238820
import Mathlib

/-!
Take K the algebraic closure of ZMod 2. It is infinite. Its unit group is torsion (each
element lies in a finite subfield) and divisible (K is algebraically closed). For n ≥ 2 the
whole tensor power vanishes already: given a pure tensor f, let m kill f 1 and write
f 0 = m • z; by multilinearity the tensor equals the one with z in slot 0 and m • f 1 = 0
in slot 1, which is zero. Hence the quotient is a subsingleton.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238820.main := by
  refine ⟨AlgebraicClosure (ZMod 2), inferInstance, inferInstance, ?_⟩
  intro n hn
  have htor : ∀ y : (AlgebraicClosure (ZMod 2))ˣ, ∃ m : ℕ, 0 < m ∧
      (y : AlgebraicClosure (ZMod 2)) ^ m = 1 := by
    intro y
    let F := IntermediateField.adjoin (ZMod 2)
      ({(y : AlgebraicClosure (ZMod 2))} : Set (AlgebraicClosure (ZMod 2)))
    have : FiniteDimensional (ZMod 2) F :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have : Finite F := Module.finite_of_finite (ZMod 2)
    let _ : Fintype F := Fintype.ofFinite F
    let g : F := ⟨y, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
    have hg := congrArg (algebraMap F (AlgebraicClosure (ZMod 2))) (FiniteField.pow_card g)
    have hgy : algebraMap F (AlgebraicClosure (ZMod 2)) g = (y : AlgebraicClosure (ZMod 2)) :=
      rfl
    rw [map_pow, hgy] at hg
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    have e : Fintype.card F = (Fintype.card F - 1) + 1 := by omega
    rw [e, pow_succ] at hg
    exact ⟨Fintype.card F - 1, by omega, mul_right_cancel₀ y.ne_zero (hg.trans (one_mul _).symm)⟩
  have hdiv : ∀ m : ℕ, 0 < m → ∀ x : Additive (AlgebraicClosure (ZMod 2))ˣ,
      ∃ z : Additive (AlgebraicClosure (ZMod 2))ˣ, (m : ℤ) • z = x := by
    intro m hm x
    obtain ⟨z, hz⟩ :=
      IsAlgClosed.exists_pow_nat_eq (x.toMul : AlgebraicClosure (ZMod 2)) hm
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hz
      exact x.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    rw [natCast_zsmul]
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_ofMul]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])
  have htors : ∀ y : Additive (AlgebraicClosure (ZMod 2))ˣ, ∃ m : ℕ, 0 < m ∧
      (m : ℤ) • y = 0 := by
    intro y
    obtain ⟨m, hm, hy⟩ := htor y.toMul
    refine ⟨m, hm, ?_⟩
    rw [natCast_zsmul]
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one, hy])
  have hzero : ∀ t : OMA.S_mo_238820.TensorPower (AlgebraicClosure (ZMod 2)) n, t = 0 := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      suffices h : PiTensorProduct.tprod ℤ f = 0 by rw [h, smul_zero]
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hne : i1 ≠ i0 := Fin.ne_of_val_ne one_ne_zero
      obtain ⟨m, hm, hy⟩ := htors (f i1)
      obtain ⟨z, hz⟩ := hdiv m hm (f i0)
      have hsm : ∀ (h : Fin n → Additive (AlgebraicClosure (ZMod 2))ˣ) (i : Fin n),
          PiTensorProduct.tprod ℤ (Function.update h i ((m : ℤ) • h i))
            = (m : ℤ) • PiTensorProduct.tprod ℤ h := by
        intro h i
        rw [MultilinearMap.map_update_smul, Function.update_eq_self]
      have hf : f = Function.update (Function.update f i0 z) i0
          ((m : ℤ) • Function.update f i0 z i0) := by
        rw [Function.update_self, Function.update_idem, hz, Function.update_eq_self]
      rw [hf, hsm, ← hsm (Function.update f i0 z) i1]
      apply MultilinearMap.map_coord_zero _ i1
      rw [Function.update_self, Function.update_of_ne hne, hy]
    | add x y hx hy => rw [hx, hy, add_zero]
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [hzero a, hzero b]
