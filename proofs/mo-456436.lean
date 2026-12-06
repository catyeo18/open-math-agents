import OMAStatements.S_mo_456436
import Mathlib

namespace OMA.D456436
open IsLocalRing CategoryTheory
universe u

abbrev A := DualNumber (ZMod 2)

instance instFinA : Finite A := inferInstanceAs (Finite (ZMod 2 × ZMod 2))
instance instCharA : CharP A 2 :=
  charP_of_injective_algebraMap (TrivSqZeroExt.inl_injective (M := ZMod 2)) 2

abbrev R := ULift.{u} A

def eR : A ≃+* R.{u} := ULift.ringEquiv.symm

instance instLocR : IsLocalRing R.{u} :=
  IsLocalRing.of_surjective' eR.{u}.toRingHom eR.surjective
instance instFinR : Finite R.{u} := Finite.of_equiv A Equiv.ulift.symm
instance instArtR : IsArtinianRing R.{u} := isArtinian_of_finite
instance instNoethR : IsNoetherianRing R.{u} := inferInstance
example : CharP R.{u} 2 := inferInstance

def eps : R.{u} := ⟨DualNumber.eps⟩

theorem eps_mul_eps : eps.{u} * eps.{u} = 0 := by
  apply ULift.ext; simp [eps]

theorem fst_of_mem (x : R.{u}) (hx : x ∈ maximalIdeal R.{u}) : x.down.fst = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at hx
  have h1 : ¬ IsUnit x.down := fun h => hx (eR.{u}.toRingHom.isUnit_map h)
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at h1
  by_contra h; exact h1 (Ne.isUnit h)

theorem mul_of_mem (x y : R.{u}) (hx : x ∈ maximalIdeal R.{u}) (hy : y ∈ maximalIdeal R.{u}) :
    x * y = 0 := by
  have h0 := fst_of_mem x hx
  have h1 := fst_of_mem y hy
  apply ULift.ext
  change x.down * y.down = 0
  ext <;> simp [h0, h1]

theorem sq_of_nonunit (x : R.{u}) (hx : x ∈ maximalIdeal R.{u}) : x * x = 0 := by
  have h0 := fst_of_mem x hx
  apply ULift.ext
  change x.down * x.down = 0
  ext <;> simp [h0]

theorem eps_mem : eps.{u} ∈ maximalIdeal R.{u} := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro h
  obtain ⟨v, hv⟩ := h.exists_right_inv
  have := congrArg (fun z => eps.{u} * z) hv
  simp only [← mul_assoc, eps_mul_eps, zero_mul, mul_one] at this
  exact absurd this.symm (by intro h; have := congrArg (fun z : R.{u} => z.down.snd) h; simp [eps] at this)

theorem ker_eps (r : R.{u}) (h : eps.{u} * r = 0) : ∃ c, eps.{u} * c = r := by
  have h0 : r.down.fst = 0 := by
    have := congrArg (fun z : R.{u} => z.down.snd) h
    simpa [eps] using this
  refine ⟨⟨TrivSqZeroExt.inl r.down.snd⟩, ?_⟩
  apply ULift.ext
  change DualNumber.eps * _ = r.down
  ext <;> simp [h0]

theorem sq_eq_of_sub (a b : R.{u}) (h : a - b ∈ maximalIdeal R.{u}) : a * a = b * b := by
  have h2 := sq_of_nonunit _ h
  have hc : (2 : R.{u}) = 0 := CharP.cast_eq_zero R.{u} 2
  have : a * a - b * b = (a - b) * (a - b) + 2 * (b * (a - b)) := by ring
  rw [h2, hc, zero_mul, add_zero] at this
  exact sub_eq_zero.mp this

theorem dimR : ringKrullDim R.{u} = 0 :=
  (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance

end OMA.D456436
namespace OMA.D456436
open IsLocalRing CategoryTheory PowerSeries
universe u
noncomputable section

abbrev P2 := PowerSeries (ZMod 2)

def tr : P2 →+* A where
  toFun a := TrivSqZeroExt.inl (coeff 0 a) + TrivSqZeroExt.inr (coeff 1 a)
  map_one' := by ext <;> simp [coeff_one]
  map_mul' a b := by
    ext
    · simp [coeff_zero_eq_constantCoeff]
    · simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff]
      try ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem tr_surj : Function.Surjective tr := by
  intro y
  refine ⟨C (y.fst) + C (y.snd) * X, ?_⟩
  ext <;> simp [tr, coeff_C]

theorem tr_ker (a : P2) : tr a = 0 ↔ X ^ 2 ∣ a := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h m hm
    have h0 := congrArg TrivSqZeroExt.fst h
    have h1 := congrArg TrivSqZeroExt.snd h
    simp [tr, coeff_zero_eq_constantCoeff] at h0 h1
    interval_cases m
    · simpa [coeff_zero_eq_constantCoeff] using h0
    · exact h1
  · intro h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h0' : constantCoeff a = 0 := by simpa [coeff_zero_eq_constantCoeff] using h0
    ext <;> simp [tr, h0', h1]

abbrev S := ULift.{u} P2

def eS : P2 ≃+* S.{u} := ULift.ringEquiv.symm

instance instRegS : IsRegularLocalRing S.{u} := IsRegularLocalRing.of_ringEquiv eS.{u}

instance instHausR : IsHausdorff (maximalIdeal R.{u}) R.{u} := by
  constructor
  intro x hx
  have h2 := hx 2
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h2
  have : maximalIdeal R.{u} ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [mul_of_mem a b ha hb]; exact Submodule.zero_mem _
  rw [this] at h2
  simpa using h2

theorem msq : maximalIdeal R.{u} ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  rw [mul_of_mem a b ha hb]; exact Submodule.zero_mem _

theorem mpow (n : ℕ) (hn : 2 ≤ n) : maximalIdeal R.{u} ^ n = ⊥ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, msq, Ideal.bot_mul]

instance instPreR : IsPrecomplete (maximalIdeal R.{u}) R.{u} := by
  constructor
  intro f hf
  refine ⟨f 2, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · exact hf h.le
  · have := hf h
    rw [msq, Submodule.bot_smul, SModEq.bot] at this
    have e : f n = f 2 := this.symm
    rw [e]
    exact SModEq.refl _

instance instCompR : IsAdicComplete (maximalIdeal R.{u}) R.{u} := {}

abbrev Rh := AdicCompletion (maximalIdeal R.{u}) R.{u}

def fS : S.{u} →+* Rh.{u} :=
  (algebraMap R.{u} Rh.{u}).comp (eR.{u}.toRingHom.comp (tr.comp eS.{u}.symm.toRingHom))

theorem alg_bij : Function.Bijective (algebraMap R.{u} Rh.{u}) := by
  have := AdicCompletion.of_bijective (maximalIdeal R.{u}) R.{u}
  convert this using 1
  funext x
  rw [AdicCompletion.algebraMap_apply]
  rfl

theorem fS_surj : Function.Surjective fS.{u} :=
  alg_bij.2.comp (eR.surjective.comp (tr_surj.comp eS.symm.surjective))

theorem fS_ker : RingHom.ker fS.{u} = Ideal.ofList [eS.{u} (X ^ 2)] := by
  ext x
  rw [RingHom.mem_ker, Ideal.ofList_singleton, Ideal.mem_span_singleton]
  have e1 : fS.{u} x = 0 ↔ tr (eS.{u}.symm x) = 0 := by
    constructor
    · intro h
      have h2 : algebraMap R.{u} Rh.{u} (eR (tr (eS.symm x))) = algebraMap R.{u} Rh.{u} 0 := by
        rw [map_zero]; exact h
      have := alg_bij.1 h2
      simpa using this
    · intro h
      simp [fS, h]
  rw [e1, tr_ker]
  constructor
  · intro h
    have := map_dvd eS.{u} h
    simpa using this
  · intro h
    have := map_dvd eS.{u}.symm h
    simpa using this

theorem isCI : OMA.S_mo_456436.IsCompleteIntersection R.{u} := by
  refine ⟨S.{u}, inferInstance, instRegS, fS, [eS.{u} (X ^ 2)], fS_surj, ?_, fS_ker⟩
  rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal]
  · rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    intro a b hab
    have h := congrArg eS.{u}.symm hab
    simp only [smul_eq_mul, map_mul, RingEquiv.symm_apply_apply] at h
    have hX : (X : P2) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
    have := mul_left_cancel₀ hX h
    simpa using congrArg eS.{u} this
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := (eS.{u}.symm.toRingHom.isUnit_map hu)
    simp at this
    have := isUnit_iff_constantCoeff.mp this
    simp at this

end
end OMA.D456436
namespace OMA.D456436
open IsLocalRing CategoryTheory CategoryTheory.Limits
universe u
noncomputable section

abbrev RR : ModuleCat.{u} R.{u} := ModuleCat.of R.{u} R.{u}

def mE : RR.{u} ⟶ RR.{u} := ModuleCat.ofHom (LinearMap.mulLeft R.{u} eps.{u})

theorem mE_apply (x : R.{u}) : mE.{u}.hom x = eps.{u} * x := rfl

theorem mE_mE : mE.{u} ≫ mE.{u} = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change eps.{u} * (eps.{u} * x) = 0
  rw [← mul_assoc, eps_mul_eps, zero_mul]

abbrev kk : ModuleCat.{u} R.{u} := ModuleCat.of R.{u} (R.{u} ⧸ maximalIdeal R.{u})

def pi0 : RR.{u} ⟶ kk.{u} := ModuleCat.ofHom (Submodule.mkQ (maximalIdeal R.{u}))

theorem mE_pi0 : mE.{u} ≫ pi0.{u} = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change Submodule.Quotient.mk (eps.{u} * x) = (0 : R.{u} ⧸ maximalIdeal R.{u})
  rw [Submodule.Quotient.mk_eq_zero]
  exact Ideal.mul_mem_right _ _ eps_mem

def Cx : ChainComplex (ModuleCat.{u} R.{u}) ℕ :=
  ChainComplex.of (fun _ => RR.{u}) (fun _ => mE.{u}) (fun _ => mE_mE)

theorem Cx_d (n : ℕ) : Cx.{u}.d (n + 1) n = mE.{u} := by
  simp [Cx]

theorem exact_mE : (ShortComplex.mk mE.{u} mE.{u} mE_mE).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨c, hc⟩ := ker_eps x hx
  exact ⟨c, hc⟩

theorem exact_pi0 : (ShortComplex.mk mE.{u} pi0.{u} mE_pi0).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hm : x ∈ maximalIdeal R.{u} := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨c, hc⟩ := ker_eps x (mul_of_mem _ _ eps_mem hm)
  exact ⟨c, hc⟩

instance projRR : Projective RR.{u} := inferInstance

theorem Cx_exactAt (n : ℕ) : Cx.{u}.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', Cx, ChainComplex.of_d]
  exact exact_mE

end
end OMA.D456436
namespace OMA.D456436
open IsLocalRing CategoryTheory CategoryTheory.Limits
universe u
noncomputable section

theorem pi0_epi : Epi pi0.{u} :=
  (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

theorem hpi : Cx.{u}.d 1 0 ≫ pi0.{u} = 0 := by
  rw [Cx_d]; exact mE_pi0

theorem pi_f0 : ((ChainComplex.toSingle₀Equiv Cx.{u} kk.{u}).symm ⟨pi0.{u}, hpi⟩).f 0 = pi0.{u} :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

def Pres : ProjectiveResolution kk.{u} where
  complex := Cx.{u}
  projective := fun _ => projRR
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨pi0.{u}, hpi⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨exact_pi0, pi0_epi⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [Cx]; rfl) (by
            simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
              HomologicalComplex.shortComplexFunctor'_map_τ₂]
            exact pi_f0.symm)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply Cx_exactAt
      · apply ChainComplex.exactAt_succ_single_obj⟩

end
end OMA.D456436
namespace OMA.D456436
open IsLocalRing CategoryTheory CategoryTheory.Limits MonoidalCategory
universe u
noncomputable section

theorem rid_lT (X : ModuleCat.{u} R.{u}) (t : TensorProduct R.{u} X R.{u}) :
    TensorProduct.rid R.{u} X ((LinearMap.mulLeft R.{u} eps.{u}).lTensor X t) =
      eps.{u} • TensorProduct.rid R.{u} X t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x r => simp [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, mul_smul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

theorem tor1_isZero_iff (X : ModuleCat.{u} R.{u}) :
    IsZero (OMA.S_mo_456436.tor 1 X kk.{u}) ↔ ∀ x : X, eps.{u} • x = 0 → ∃ w : X, eps.{u} • w = x := by
  let F := (tensoringLeft (ModuleCat.{u} R.{u})).obj X
  have e := Pres.{u}.isoLeftDerivedObj F 1
  change IsZero ((F.leftDerived 1).obj kk.{u}) ↔ _
  rw [e.isZero_iff, HomologicalComplex.homologyFunctor_obj,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  have hd : ∀ i : ℕ, ((F.mapHomologicalComplex _).obj Pres.{u}.complex).d (i + 1) i = X ◁ mE.{u} := by
    intro i
    simp only [Functor.mapHomologicalComplex_obj_d]
    change F.map (Cx.{u}.d (i + 1) i) = _
    rw [Cx_d]; rfl
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g]
  rw [hd 1, hd 0]
  change (∀ y : TensorProduct R.{u} X R.{u}, (LinearMap.mulLeft R.{u} eps.{u}).lTensor X y = 0 →
      ∃ z, (LinearMap.mulLeft R.{u} eps.{u}).lTensor X z = y) ↔ _
  constructor
  · intro h x hx
    obtain ⟨z, hz⟩ := h ((TensorProduct.rid R.{u} X).symm x) (by
      apply (TensorProduct.rid R.{u} X).injective
      rw [map_zero]
      change TensorProduct.rid R.{u} X ((LinearMap.mulLeft R.{u} eps.{u}).lTensor X _) = 0
      rw [rid_lT, LinearEquiv.apply_symm_apply, hx])
    refine ⟨TensorProduct.rid R.{u} X z, ?_⟩
    have := congrArg (TensorProduct.rid R.{u} X) hz
    change TensorProduct.rid R.{u} X ((LinearMap.mulLeft R.{u} eps.{u}).lTensor X _) = _ at this
    rw [rid_lT, LinearEquiv.apply_symm_apply] at this
    exact this
  · intro h y hy
    have hy' : eps.{u} • TensorProduct.rid R.{u} X y = 0 := by
      rw [← rid_lT]
      rw [hy, map_zero]
    obtain ⟨w, hw⟩ := h _ hy'
    refine ⟨(TensorProduct.rid R.{u} X).symm w, ?_⟩
    apply (TensorProduct.rid R.{u} X).injective
    change TensorProduct.rid R.{u} X ((LinearMap.mulLeft R.{u} eps.{u}).lTensor X _) = _
    rw [rid_lT, LinearEquiv.apply_symm_apply, hw]

end
end OMA.D456436
namespace OMA.D456436
open IsLocalRing CategoryTheory CategoryTheory.Limits
universe u
noncomputable section

abbrev f2 : R.{u} →+* R.{u} := frobenius R.{u} 2

abbrev Fk : ModuleCat.{u} R.{u} := OMA.S_mo_456436.frobeniusModule 2 kk.{u}

theorem two_zero : (2 : R.{u}) = 0 := CharP.cast_eq_zero R.{u} 2

def sqL : R.{u} →ₗ[R.{u}] ((ModuleCat.restrictScalars f2.{u}).obj RR.{u}) where
  toFun a := (a * a : R.{u})
  map_add' a b := by
    change (a + b) * (a + b) = a * a + b * b
    have : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by ring
    rw [this, two_zero, zero_mul, add_zero]
  map_smul' r a := by
    change (r * a) * (r * a) = f2.{u} r * (a * a)
    rw [frobenius_def]; ring

def psiL : (R.{u} ⧸ maximalIdeal R.{u}) →ₗ[R.{u}] ((ModuleCat.restrictScalars f2.{u}).obj RR.{u}) :=
  (maximalIdeal R.{u}).liftQ sqL (by
    intro x hx
    exact sq_of_nonunit x hx)

def psi : kk.{u} ⟶ (ModuleCat.restrictScalars f2.{u}).obj RR.{u} :=
  ConcreteCategory.ofHom (C := ModuleCat.{u} R.{u}) psiL.{u}

abbrev adj := ModuleCat.extendRestrictScalarsAdj f2.{u}

def phi : Fk.{u} ⟶ RR.{u} := ((adj.{u}).homEquiv kk.{u} RR.{u}).symm psi.{u}

abbrev uu := (adj.{u}).unit.app kk.{u}

def one1 : Fk.{u} := (uu.{u}).hom (Submodule.Quotient.mk (1 : R.{u}))

def iota : RR.{u} ⟶ Fk.{u} :=
  ConcreteCategory.ofHom (C := ModuleCat.{u} R.{u}) (LinearMap.toSpanSingleton R.{u} Fk.{u} one1.{u})

theorem phi_uu (m : kk.{u}) : phi.{u}.hom ((uu.{u}).hom m) = psi.{u}.hom m := by
  have h := Equiv.apply_symm_apply ((adj.{u}).homEquiv kk.{u} RR.{u}) psi.{u}
  have := congrArg (fun g => g.hom m) h
  exact this

theorem uu_mk (a : R.{u}) :
    (uu.{u}).hom (Submodule.Quotient.mk a) = (a * a) • one1.{u} := by
  have e : (Submodule.Quotient.mk a : R.{u} ⧸ maximalIdeal R.{u}) = a • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [e, map_smul]
  rw [ModuleCat.restrictScalars.smul_def]
  rw [frobenius_def, pow_two]
  rfl

theorem psi_mk (a : R.{u}) : psi.{u}.hom (Submodule.Quotient.mk a) = (a * a : R.{u}) := rfl

theorem iota_apply (r : R.{u}) : iota.{u}.hom r = r • one1.{u} := rfl

theorem phi_iota (z : Fk.{u}) : iota.{u}.hom (phi.{u}.hom z) = z := by
  have : phi.{u} ≫ iota.{u} = 𝟙 Fk.{u} := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    induction m using Submodule.Quotient.induction_on with
    | H a =>
    change iota.{u}.hom (phi.{u}.hom ((uu.{u}).hom (Submodule.Quotient.mk a))) =
      (uu.{u}).hom (Submodule.Quotient.mk a)
    rw [phi_uu, psi_mk, iota_apply, uu_mk]
  have h2 := congrArg (fun g => g.hom z) this
  exact h2

theorem Fk_cond (z : Fk.{u}) (hz : eps.{u} • z = 0) : ∃ w : Fk.{u}, eps.{u} • w = z := by
  have h1 : eps.{u} * phi.{u}.hom z = 0 := by
    have := phi.{u}.hom.map_smul eps.{u} z
    rw [hz, map_zero] at this
    exact this.symm
  obtain ⟨c, hc⟩ := ker_eps _ h1
  refine ⟨iota.{u}.hom c, ?_⟩
  rw [← map_smul, smul_eq_mul, hc, phi_iota]

end
end OMA.D456436
namespace OMA.D456436
open IsLocalRing CategoryTheory CategoryTheory.Limits
universe u
noncomputable section

theorem kk_eps (y : kk.{u}) : eps.{u} • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H a =>
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ eps_mem

instance kk_nontriv : Nontrivial kk.{u} :=
  Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal R.{u}).ne_top

theorem tor_Fk_zero : IsZero (OMA.S_mo_456436.tor 1 Fk.{u} kk.{u}) :=
  (tor1_isZero_iff Fk.{u}).2 Fk_cond

theorem tor_kk_nonzero : ¬ IsZero (OMA.S_mo_456436.tor 1 kk.{u} kk.{u}) := by
  rw [tor1_isZero_iff]
  intro h
  obtain ⟨y, hy⟩ := exists_ne (0 : kk.{u})
  obtain ⟨w, hw⟩ := h y (kk_eps y)
  rw [kk_eps] at hw
  exact hy hw.symm

theorem len_Fk : Module.length R.{u} (OMA.S_mo_456436.tor 1 Fk.{u} kk.{u}) = 0 :=
  Module.length_eq_zero_iff.2 (ModuleCat.isZero_iff_subsingleton.1 tor_Fk_zero)

theorem len_kk : Module.length R.{u} (OMA.S_mo_456436.tor 1 kk.{u} kk.{u}) ≠ 0 := by
  intro h
  exact tor_kk_nonzero (ModuleCat.isZero_iff_subsingleton.2 (Module.length_eq_zero_iff.1 h))

theorem len_tens : Module.length R.{u} (TensorProduct R.{u} kk.{u} kk.{u}) < ⊤ := by
  rw [lt_top_iff_ne_top, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  have h1 : Module.Finite R.{u} kk.{u} := Module.Finite.quotient R.{u} (maximalIdeal R.{u})
  have h2 : Module.Finite R.{u} (TensorProduct R.{u} kk.{u} kk.{u}) :=
    @Module.Finite.tensorProduct R.{u} kk.{u} kk.{u} _ _ _ _ _ h1 h1
  exact ⟨isNoetherian_of_isNoetherianRing_of_finite _ _, inferInstance⟩

theorem dim_kk : OMA.S_mo_456436.moduleDim kk.{u} = 0 := by
  unfold OMA.S_mo_456436.moduleDim
  have hne : Module.annihilator R.{u} kk.{u} ≠ ⊤ := by
    rw [Ne, Module.annihilator_eq_top_iff]
    intro hs
    exact not_subsingleton kk.{u} hs
  have : Nontrivial (R.{u} ⧸ Module.annihilator R.{u} kk.{u}) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance

end
end OMA.D456436

open OMA.D456436 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456436.main) := by
  intro h
  have := h R 2 isCI 0 (by rw [dimR]; rfl) kk kk len_tens (by rw [dim_kk]; rfl) 1
  rw [pow_zero, one_mul] at this
  have h2 : Module.length R (OMA.S_mo_456436.tor 1 (OMA.S_mo_456436.frobeniusModule 2 kk) kk) = 0 :=
    len_Fk
  rw [h2, nonpos_iff_eq_zero] at this
  exact len_kk this
