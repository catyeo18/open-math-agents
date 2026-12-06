import OMAStatements.S_mo_177489
import Mathlib

namespace OMA.P_mo_177489
open CategoryTheory
open scoped InnerProductSpace

abbrev HH : Type := lp (fun _ : ℕ => ℂ) 2

abbrev RR : Type := HH →L[ℂ] HH

lemma HH_not_fd : ¬ FiniteDimensional ℂ HH := by
  intro hfd
  let b : HilbertBasis ℕ ℂ HH := default
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) (b : ℕ → HH)
    b.orthonormal.linearIndependent

lemma HH_ne : ∃ v : HH, v ≠ 0 := by
  let b : HilbertBasis ℕ ℂ HH := default
  exact ⟨b 0, b.orthonormal.ne_zero 0⟩

def FR : Submodule RR RR where
  carrier := {T | ∃ S : Submodule ℂ HH, FiniteDimensional ℂ S ∧ ∀ z, T z ∈ S}
  zero_mem' := ⟨⊥, inferInstance, fun z => by simp⟩
  add_mem' := by
    rintro a b ⟨S1, h1, ha⟩ ⟨S2, h2, hb⟩
    exact ⟨S1 ⊔ S2, inferInstance, fun z => Submodule.add_mem_sup (ha z) (hb z)⟩
  smul_mem' := by
    rintro c T ⟨S, hS, hT⟩
    refine ⟨S.map (c : HH →ₗ[ℂ] HH), inferInstance, fun z => ?_⟩
    exact Submodule.mem_map.mpr ⟨T z, hT z, by simp⟩

lemma ker_ne (E : RR) (hE : E ∈ FR) : ∃ v : HH, v ≠ 0 ∧ E v = 0 := by
  obtain ⟨S, hS, hES⟩ := hE
  by_contra hc
  push Not at hc
  apply HH_not_fd
  let f : HH →ₗ[ℂ] S := LinearMap.codRestrict S (E : HH →ₗ[ℂ] HH) hES
  have hinj : Function.Injective f := by
    intro a b hab
    have h0 : E a = E b := by
      have := congrArg Subtype.val hab
      simpa [f] using this
    have h1 : E (a - b) = 0 := by rw [map_sub, h0, sub_self]
    by_contra hne
    exact hc (a - b) (sub_ne_zero.mpr hne) h1
  exact Module.Finite.of_injective f hinj

lemma rank_one_mem (v : HH) : (innerSL ℂ v).smulRight v ∈ FR := by
  refine ⟨ℂ ∙ v, inferInstance, fun z => ?_⟩
  rw [ContinuousLinearMap.smulRight_apply]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

lemma not_equiv : ¬ Nonempty (ModuleCat.{0} ℂ ≌ ModuleCat.{0} RR) := by
  rintro ⟨e⟩
  let ι : ModuleCat.of RR FR ⟶ ModuleCat.of RR RR := ModuleCat.ofHom FR.subtype
  have hmono : Mono ι := (ModuleCat.mono_iff_injective ι).mpr Subtype.val_injective
  have hm2 : Mono (e.inverse.map ι) := inferInstance
  have hinj := (ModuleCat.mono_iff_injective _).mp hm2
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (e.inverse.map ι).hom
    (LinearMap.ker_eq_bot.mpr hinj)
  let r' : e.inverse.obj (ModuleCat.of RR RR) ⟶ e.inverse.obj (ModuleCat.of RR FR) :=
    ModuleCat.ofHom g
  have h1 : e.inverse.map ι ≫ r' = 𝟙 _ := by
    ext x
    simpa [r'] using LinearMap.congr_fun hg x
  let ρ := e.inverse.preimage r'
  have h2 : ι ≫ ρ = 𝟙 _ := e.inverse.map_injective (by simp [ρ, h1])
  have hρ : ∀ i : FR, ρ.hom (i : RR) = i := fun i => by
    have := congrArg (fun f => f.hom i) h2
    simpa [ι] using this
  set E : RR := ((ρ.hom (1 : RR) : FR) : RR) with hE
  have hEmem : E ∈ FR := (ρ.hom (1 : RR)).2
  have hfac : ∀ i : FR, (i : RR) = (i : RR) * E := by
    intro i
    have h3 : ρ.hom ((i : RR) • (1 : RR)) = (i : RR) • ρ.hom (1 : RR) := map_smul ρ.hom _ _
    rw [smul_eq_mul, mul_one, hρ i] at h3
    have := congrArg Subtype.val h3
    simpa [hE] using this
  obtain ⟨v, hv, hEv⟩ := ker_ne E hEmem
  have h4 := hfac ⟨_, rank_one_mem v⟩
  have h5 := congrArg (fun A : RR => A v) h4
  simp only [ContinuousLinearMap.mul_apply, hEv, map_zero,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at h5
  exact (smul_ne_zero (inner_self_ne_zero.mpr hv) hv) h5

end OMA.P_mo_177489

open OMA.P_mo_177489 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_177489.main := by
  refine ⟨HH, inferInstance, inferInstance, inferInstance,
    fun x y => (innerSL ℂ y).smulRight x, ?_, ?_, ?_, not_equiv⟩
  · intro x y z
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  · intro T hT
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨v, hv⟩ := HH_ne
    have h1 : (T * (innerSL ℂ v).smulRight x) v = 0 := by rw [hT x v]; rfl
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      map_smul] at h1
    rw [ContinuousLinearMap.zero_apply]
    exact (smul_eq_zero.mp h1).resolve_left (inner_self_ne_zero.mpr hv)
  · intro c hc
    obtain ⟨v, hv⟩ := HH_ne
    exact (mul_eq_zero.mp (hc v v)).resolve_right (inner_self_ne_zero.mpr hv)
