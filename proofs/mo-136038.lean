import OMAStatements.S_mo_136038

/-!
# Disproof of OMA.S_mo_136038.main

In characteristic two, a purely inseparable degree-two extension of integral
Noetherian schemes has no nontrivial automorphism over the base. We take
`K = RatFunc (ZMod 2)` and `L = AdjoinRoot (X^2 - C RatFunc.X)`. The polynomial
`X^2 - C RatFunc.X` is irreducible over `K` by polynomial degree parity on
`u.num^2 = X * u.denom^2`, so `L / K` is a finite field extension of degree two.

Thus `Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)` is a finite flat
degree-two morphism of integral Noetherian schemes. Every endomorphism `σ` of
`Spec (CommRingCat.of L)` over `Spec (CommRingCat.of K)` corresponds via
`Spec.homEquiv` to a `K`-algebra endomorphism `ψ` of `L`. In characteristic two,
`(ψ α)^2 = α^2` implies `(ψ α - α)^2 = 0`, so `ψ α = α`, forcing `ψ = id` and
`σ = 𝟙 _`, contradicting nontriviality at the generic point.
-/

namespace MO136038Disproof

open AlgebraicGeometry CategoryTheory Polynomial

abbrev K : Type := RatFunc (ZMod 2)

noncomputable def minP : K[X] := X ^ 2 - C RatFunc.X

private lemma minP_natDegree : minP.natDegree = 2 := by
  dsimp [minP]
  compute_degree!

private lemma minP_monic : minP.Monic := by
  dsimp [minP]
  exact monic_X_pow_sub_C RatFunc.X (by decide)

private lemma minP_ne_zero : minP ≠ 0 := minP_monic.ne_zero

private lemma no_root_minP (u : K) : minP.eval u ≠ 0 := by
  intro hev
  dsimp [minP] at hev
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hev
  have hfrac := RatFunc.num_div_denom u
  have hden : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  have halg_den : algebraMap (ZMod 2)[X] K u.denom ≠ 0 :=
    (map_ne_zero_iff (algebraMap (ZMod 2)[X] K)
      (FaithfulSMul.algebraMap_injective (ZMod 2)[X] K)).mpr hden
  have heq : (algebraMap (ZMod 2)[X] K u.num) ^ 2 =
      algebraMap (ZMod 2)[X] K X * (algebraMap (ZMod 2)[X] K u.denom) ^ 2 := by
    rw [← hfrac, div_pow, div_eq_iff (pow_ne_zero 2 halg_den)] at hev
    rw [hev, RatFunc.algebraMap_X]
  rw [← map_pow, ← map_pow, ← map_mul] at heq
  have hpoly : u.num ^ 2 = X * u.denom ^ 2 :=
    FaithfulSMul.algebraMap_injective (ZMod 2)[X] K heq
  have hnum_ne : u.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hpoly
    have hmul0 := mul_eq_zero.mp hpoly.symm
    rcases hmul0 with hX | hd2
    · exact X_ne_zero hX
    · rw [sq, mul_self_eq_zero] at hd2
      exact hden hd2
  have hdeg := congrArg natDegree hpoly
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero 2 hden),
    natDegree_X, natDegree_pow] at hdeg
  omega

private lemma minP_irreducible : Irreducible minP := by
  refine irreducible_iff.mpr ⟨fun hunit => ?_, fun a b hab => ?_⟩
  · have h0 := natDegree_eq_zero_of_isUnit hunit
    rw [minP_natDegree] at h0
    omega
  · have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact minP_ne_zero hab
    have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact minP_ne_zero hab
    have hdeg := congrArg natDegree hab
    rw [minP_natDegree, natDegree_mul ha0 hb0] at hdeg
    have hcases : a.natDegree = 0 ∨ b.natDegree = 0 ∨ (a.natDegree = 1 ∧ b.natDegree = 1) := by
      omega
    rcases hcases with ha | hb | ⟨ha1, _⟩
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr
        (le_antisymm (natDegree_eq_zero_iff_degree_le_zero.mp ha) (zero_le_degree_iff.mpr ha0)))
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr
        (le_antisymm (natDegree_eq_zero_iff_degree_le_zero.mp hb) (zero_le_degree_iff.mpr hb0)))
    · exfalso
      have hlc : a.coeff 1 ≠ 0 := by
        rw [← ha1]
        exact leadingCoeff_ne_zero.mpr ha0
      let u : K := -(a.coeff 0) / a.coeff 1
      have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) :=
        eq_X_add_C_of_natDegree_le_one ha1.le
      have hu : a.eval u = 0 := by
        rw [ha_eq, eval_add, eval_mul, eval_C, eval_X, eval_C]
        dsimp [u]
        field_simp [hlc]
        ring
      apply no_root_minP u
      rw [hab, eval_mul, hu, zero_mul]

private instance : Fact (Irreducible minP) := ⟨minP_irreducible⟩

abbrev L : Type := AdjoinRoot minP

private lemma finrank_K_L : Module.finrank K L = 2 := by
  rw [(AdjoinRoot.powerBasis minP_ne_zero).finrank, AdjoinRoot.powerBasis_dim, minP_natDegree]

private lemma two_eq_zero_L : (2 : L) = 0 := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hK : (1 + 1 : K) = 0 := by
    have h := congrArg (algebraMap (ZMod 2) K) h11
    simpa [map_add, map_one, map_zero] using h
  have hL : (1 + 1 : L) = 0 := by
    have h := congrArg (algebraMap K L) hK
    simpa [map_add, map_one, map_zero] using h
  rwa [one_add_one_eq_two] at hL

theorem disproof_main : ¬ (type_of% @OMA.S_mo_136038.main) := by
  intro hmain
  have : Module.Free K L := Module.Free.of_basis (AdjoinRoot.powerBasis minP_ne_zero).basis
  have : Module.Finite K L := (AdjoinRoot.powerBasis minP_ne_zero).finite
  have : Module.Flat K L := inferInstance
  let X : Scheme.{0} := Spec (CommRingCat.of L)
  let Y : Scheme.{0} := Spec (CommRingCat.of K)
  let φ : CommRingCat.of K ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap K L)
  let f : X ⟶ Y := Spec.map φ
  have hfin : IsFinite f :=
    (IsFinite.SpecMap_iff φ).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hflat : Flat f :=
    (@Flat.SpecMap_iff _ _ φ).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hrank : ∀ y : Y, f.finrank y = 2 := by
    intro y
    change Scheme.Hom.finrank (Spec.map (CommRingCat.ofHom (algebraMap K L))) y = 2
    rw [Scheme.Hom.finrank_SpecMap_algebraMap K L y,
      Module.rankAtStalk_eq_finrank_of_free (R := K) (M := L)]
    exact finrank_K_L
  obtain ⟨σ, hσf, _, hgen⟩ := hmain X Y f hrank
  have hcomp : Spec.homEquiv (σ ≫ f) = Spec.homEquiv f := congrArg Spec.homEquiv hσf
  rw [Spec.homEquiv_apply, Spec.homEquiv_apply, Spec.preimage_comp] at hcomp
  have hφ_map : Spec.preimage f = φ := Spec.homEquiv.right_inv φ
  rw [hφ_map] at hcomp
  let ψhom := Spec.preimage σ
  let ψ : L →ₐ[K] L :=
    { toRingHom := ψhom.hom
      commutes' := fun c => by
        have hc := congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of L => g.hom c) hcomp
        exact hc }
  let α : L := AdjoinRoot.root minP
  have hα2 : α ^ 2 = algebraMap K L RatFunc.X := by
    have haev := AdjoinRoot.eval₂_root minP
    unfold minP at haev
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at haev
    exact haev
  have hψα2 : (ψ α) ^ 2 = α ^ 2 := by
    rw [← map_pow, hα2, ψ.commutes, ← hα2]
  have hsq : (ψ α - α) ^ 2 = 0 := by
    calc
      (ψ α - α) ^ 2 = (ψ α) ^ 2 - 2 * (ψ α) * α + α ^ 2 := by ring
      _ = α ^ 2 - 0 * (ψ α) * α + α ^ 2 := by rw [hψα2, two_eq_zero_L]
      _ = 2 * α ^ 2 := by ring
      _ = 0 := by rw [two_eq_zero_L, zero_mul]
  have hψα : ψ α = α := sub_eq_zero.mp (by rwa [sq, mul_self_eq_zero] at hsq)
  have hψid : ψ = AlgHom.id K L := by
    apply AdjoinRoot.algHom_ext
    exact hψα
  have hψhom_id : ψhom = 𝟙 (CommRingCat.of L) :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom hψid)
  have hσid : σ = 𝟙 X := by
    apply Spec.homEquiv.injective
    rw [Spec.homEquiv_apply, Spec.homEquiv_apply, Spec.preimage_id]
    exact hψhom_id
  apply hgen
  rw [hσid, Category.comp_id]

end MO136038Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := MO136038Disproof.disproof_main
