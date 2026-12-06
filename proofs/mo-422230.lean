import OMAStatements.S_mo_422230
import Mathlib

/-!
# Modules whose nilpotent endomorphisms annihilate the socle

Proves `OMA.S_mo_422230.main` for any finite-dimensional indecomposable right `A`-module `M`
over a field `K`:
- Fitting's lemma (proved directly from `K`-dimension stabilization of `ker (f ^ k)` and
  `range (f ^ k)` plus indecomposability `hind`) shows every `f : Module.End Aᵐᵒᵖ M` is
  either a unit or nilpotent.
- Consequently, the Jacobson radical `Ring.jacobson (Module.End Aᵐᵒᵖ M)` coincides with the
  nilpotent endomorphisms of `M`.
- Expanding any nilpotent endomorphism in `radicalBasis` and any socle element in `socleBasis`
  yields the equivalence with `∀ i j, (radicalBasis i : Module.End Aᵐᵒᵖ M) (socleBasis j : M) = 0`.
-/

open OMA.S_mo_422230

namespace OMA.P_mo_422230

private lemma end_mul_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f g : Module.End R M) (x : M) : (f * g) x = f (g x) := rfl

private def toKLinear (K : Type*) {A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    (f : Module.End Aᵐᵒᵖ M) : Module.End K M where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    have hsm : c • x = (c • (1 : Aᵐᵒᵖ)) • x := by rw [smul_assoc, one_smul]
    dsimp only [RingHom.id_apply]
    rw [hsm, f.map_smul, smul_assoc, one_smul]

private lemma toKLinear_ker (K : Type*) {A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    (f : Module.End Aᵐᵒᵖ M) (x : M) :
    x ∈ LinearMap.ker (toKLinear K f) ↔ x ∈ LinearMap.ker f := Iff.rfl

private lemma toKLinear_range (K : Type*) {A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    (f : Module.End Aᵐᵒᵖ M) (y : M) :
    y ∈ LinearMap.range (toKLinear K f) ↔ y ∈ LinearMap.range f := Iff.rfl

private lemma ker_pow_mono {A M : Type*} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (f : Module.End Aᵐᵒᵖ M) (k : ℕ) :
    LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + 1)) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [pow_succ', end_mul_apply, hx, map_zero]

private lemma range_pow_antitone {A M : Type*} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (f : Module.End Aᵐᵒᵖ M) (k : ℕ) :
    LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
  rintro y ⟨x, rfl⟩
  refine ⟨f x, ?_⟩
  rw [pow_succ, end_mul_apply]

private lemma ker_pow_add_eq {A M : Type*} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (f : Module.End Aᵐᵒᵖ M) {m : ℕ} (hstab : LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)))
    (t : ℕ) : LinearMap.ker (f ^ (m + t)) = LinearMap.ker (f ^ m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx1 : (f ^ (m + 1)) ((f ^ t) x) = 0 := by
        rw [← end_mul_apply, ← pow_add]
        have he : m + 1 + t = m + (t + 1) := by ring
        rwa [he]
      have hmem1 : (f ^ t) x ∈ LinearMap.ker (f ^ (m + 1)) := hx1
      rw [← hstab] at hmem1
      have hmem_mt : x ∈ LinearMap.ker (f ^ (m + t)) := by
        rw [LinearMap.mem_ker, pow_add, end_mul_apply]
        exact hmem1
      rwa [← ih]
    · intro x hx
      rw [← ih] at hx
      exact ker_pow_mono f (m + t) hx

private lemma range_pow_add_eq {A M : Type*} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (f : Module.End Aᵐᵒᵖ M) {m : ℕ}
    (hstab : LinearMap.range (f ^ (m + 1)) = LinearMap.range (f ^ m))
    (t : ℕ) : LinearMap.range (f ^ (m + t)) = LinearMap.range (f ^ m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    apply le_antisymm
    · intro y hy
      rw [← ih]
      exact range_pow_antitone f (m + t) hy
    · rintro y hy
      rw [← ih] at hy
      rcases hy with ⟨x, rfl⟩
      have hx : (f ^ m) x ∈ LinearMap.range (f ^ m) := ⟨x, rfl⟩
      rw [← hstab] at hx
      rcases hx with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      calc (f ^ (m + (t + 1))) z
          = (f ^ (t + (m + 1))) z := by congr 1; ring
        _ = (f ^ t) ((f ^ (m + 1)) z) := by rw [pow_add, end_mul_apply]
        _ = (f ^ t) ((f ^ m) x) := by rw [hz]
        _ = (f ^ (m + t)) x := by
            rw [← end_mul_apply, ← pow_add, add_comm t m]

private lemma fitting_dichotomy (K : Type*) {A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M] [FiniteDimensional K M]
    [Nontrivial M] (hind : ∀ S T : Submodule Aᵐᵒᵖ M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End Aᵐᵒᵖ M) : IsUnit f ∨ IsNilpotent f := by
  let d := Module.finrank K M
  let KSub : ℕ → Submodule K M := fun k => LinearMap.ker (toKLinear K (f ^ k))
  let RSub : ℕ → Submodule K M := fun k => LinearMap.range (toKLinear K (f ^ k))
  have hK_mono : ∀ k, KSub k ≤ KSub (k + 1) := fun k x hx => by
    change x ∈ LinearMap.ker (f ^ (k + 1))
    exact ker_pow_mono f k hx
  have h_stab : ∃ m : ℕ, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ k, KSub k < KSub (k + 1) := by
      intro k
      refine lt_of_le_of_ne (hK_mono k) ?_
      intro heq
      apply hnone k
      ext x
      have hiff : x ∈ KSub k ↔ x ∈ KSub (k + 1) := by rw [heq]
      exact (toKLinear_ker K (f ^ k) x).symm.trans
        (hiff.trans (toKLinear_ker K (f ^ (k + 1)) x))
    have hrank : ∀ k, k ≤ Module.finrank K (KSub k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Submodule.finrank_lt_finrank_of_lt (hlt k)))
    have hbd := Submodule.finrank_le (KSub (d + 1))
    have hge := hrank (d + 1)
    omega
  obtain ⟨m, hm⟩ := h_stab
  have hR_stab : LinearMap.range (f ^ (m + 1)) = LinearMap.range (f ^ m) := by
    have hK_eq : KSub m = KSub (m + 1) := by
      ext x
      exact (toKLinear_ker K (f ^ m) x).trans (hm ▸ (toKLinear_ker K (f ^ (m + 1)) x).symm)
    have h1 := LinearMap.finrank_range_add_finrank_ker (toKLinear K (f ^ m))
    have h2 := LinearMap.finrank_range_add_finrank_ker (toKLinear K (f ^ (m + 1)))
    change Module.finrank K (RSub m) + Module.finrank K (KSub m) = Module.finrank K M at h1
    change Module.finrank K (RSub (m + 1)) + Module.finrank K (KSub (m + 1)) =
      Module.finrank K M at h2
    have hrankR : Module.finrank K (RSub (m + 1)) = Module.finrank K (RSub m) := by
      rw [hK_eq] at h1
      linarith
    have hRle : RSub (m + 1) ≤ RSub m := fun y hy => by
      change y ∈ LinearMap.range (f ^ m)
      exact range_pow_antitone f m hy
    have hR_eq : RSub (m + 1) = RSub m :=
      Submodule.eq_of_le_of_finrank_eq hRle hrankR
    ext y
    have hiff : y ∈ RSub (m + 1) ↔ y ∈ RSub m := by rw [hR_eq]
    exact (toKLinear_range K (f ^ (m + 1)) y).symm.trans
      (hiff.trans (toKLinear_range K (f ^ m) y))
  have hK2m : LinearMap.ker (f ^ (m + m)) = LinearMap.ker (f ^ m) := ker_pow_add_eq f hm m
  have hR2m : LinearMap.range (f ^ (m + m)) = LinearMap.range (f ^ m) := range_pow_add_eq f hR_stab m
  have hcompl : IsCompl (LinearMap.ker (f ^ m)) (LinearMap.range (f ^ m)) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_bot]
      constructor
      · rintro ⟨hxK, ⟨y, rfl⟩⟩
        have hy2 : y ∈ LinearMap.ker (f ^ (m + m)) := by
          rw [LinearMap.mem_ker, pow_add, end_mul_apply]
          exact hxK
        rw [hK2m, LinearMap.mem_ker] at hy2
        exact hy2
      · rintro rfl
        exact ⟨map_zero _, 0, map_zero _⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hxR : (f ^ m) x ∈ LinearMap.range (f ^ m) := ⟨x, rfl⟩
      rw [← hR2m] at hxR
      rcases hxR with ⟨y, hy⟩
      have hker : x - (f ^ m) y ∈ LinearMap.ker (f ^ m) := by
        rw [LinearMap.mem_ker, map_sub, ← end_mul_apply, ← pow_add, hy, sub_self]
      have hsub_eq : x = (x - (f ^ m) y) + (f ^ m) y := by abel
      rw [hsub_eq]
      exact Submodule.add_mem_sup hker ⟨y, rfl⟩
  rcases hind _ _ hcompl with hKbot | hRbot
  · left
    have hker1 : LinearMap.ker (toKLinear K f) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx' : x ∈ LinearMap.ker (f ^ 1) := by
        rw [pow_one]
        exact (toKLinear_ker K f x).mp hx
      have hle : LinearMap.ker (f ^ 1) ≤ LinearMap.ker (f ^ m) := by
        cases m with
        | zero => exact (hm ▸ le_rfl)
        | succ k =>
          clear hm hR_stab hK2m hR2m hcompl hKbot
          induction k with
          | zero => exact le_rfl
          | succ k ih => exact ih.trans (ker_pow_mono f (k + 1))
      have hxm : x ∈ LinearMap.ker (f ^ m) := hle hx'
      rw [hKbot] at hxm
      exact hxm
    have hinj : Function.Injective (toKLinear K f) := LinearMap.ker_eq_bot.mp hker1
    have hsurj : Function.Surjective (toKLinear K f) :=
      LinearMap.injective_iff_surjective.mp hinj
    have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
    let eqv := Equiv.ofBijective f hbij
    let g : Module.End Aᵐᵒᵖ M :=
      { toFun := eqv.symm
        map_add' := fun x y => eqv.injective (by
          show f (eqv.symm (x + y)) = f (eqv.symm x + eqv.symm y)
          have hap : ∀ z, f (eqv.symm z) = z := fun z => eqv.apply_symm_apply z
          rw [f.map_add, hap, hap, hap])
        map_smul' := fun r x => eqv.injective (by
          show f (eqv.symm (r • x)) = f (r • eqv.symm x)
          have hap : ∀ z, f (eqv.symm z) = z := fun z => eqv.apply_symm_apply z
          rw [f.map_smul, hap, hap]) }
    refine ⟨⟨f, g, ?_, ?_⟩, rfl⟩
    · ext x
      exact eqv.apply_symm_apply x
    · ext x
      exact eqv.symm_apply_apply x
  · right
    refine ⟨m, ?_⟩
    ext x
    have hx : (f ^ m) x ∈ LinearMap.range (f ^ m) := ⟨x, rfl⟩
    rw [hRbot] at hx
    simpa using hx

private lemma mem_jacobson_iff_isNilpotent (K : Type*) {A M : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M] [FiniteDimensional K M]
    [Nontrivial M] (hind : ∀ S T : Submodule Aᵐᵒᵖ M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End Aᵐᵒᵖ M) : f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) ↔ IsNilpotent f := by
  have hnt : Nontrivial (Module.End Aᵐᵒᵖ M) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    refine ⟨⟨1, 0, fun h => hxy ?_⟩⟩
    have h1 := LinearMap.congr_fun h (x - y)
    simp at h1
    exact sub_eq_zero.mp h1
  rw [show Ring.jacobson (Module.End Aᵐᵒᵖ M) = Ideal.jacobson (⊥ : Ideal (Module.End Aᵐᵒᵖ M)) by
    ext x
    simp only [Ring.jacobson, Module.jacobson, Ideal.jacobson, Submodule.mem_sInf,
      Set.mem_ofPred_eq, bot_le, true_and, Ideal.isMaximal_def]]
  rw [Ideal.mem_jacobson_iff]
  constructor
  · intro hf
    rcases fitting_dichotomy K hind f with hunit | hnil
    · exfalso
      obtain ⟨u, rfl⟩ := hunit
      obtain ⟨z, hz⟩ := hf (-↑u⁻¹)
      rw [Submodule.mem_bot] at hz
      have hsimp : z * (-↑u⁻¹) * (u : Module.End Aᵐᵒᵖ M) + z - 1 = -1 := by
        calc z * (-↑u⁻¹) * (u : Module.End Aᵐᵒᵖ M) + z - 1
            = -(z * ((↑u⁻¹ : Module.End Aᵐᵒᵖ M) * ↑u)) + z - 1 := by noncomm_ring
          _ = -(z * 1) + z - 1 := by rw [u.inv_mul]
          _ = -1 := by noncomm_ring
      rw [hsimp] at hz
      have h10 : (1 : Module.End Aᵐᵒᵖ M) = 0 := neg_eq_zero.mp hz
      exact one_ne_zero h10
    · exact hnil
  · intro hnil y
    have hny : ¬ IsUnit (y * f) := by
      rintro ⟨u, hu⟩
      have hleft : (↑u⁻¹ * y) * f = 1 := by
        calc (↑u⁻¹ * y) * f = ↑u⁻¹ * (y * f) := mul_assoc _ _ _
          _ = ↑u⁻¹ * ↑u := by rw [hu]
          _ = 1 := u.inv_mul
      have hpow : ∀ k : ℕ, (↑u⁻¹ * y) ^ k * f ^ k = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc (↑u⁻¹ * y) ^ (k + 1) * f ^ (k + 1)
              = (↑u⁻¹ * y) ^ k * ((↑u⁻¹ * y) * f) * f ^ k := by
                rw [pow_succ, pow_succ']
                simp only [mul_assoc]
            _ = (↑u⁻¹ * y) ^ k * 1 * f ^ k := by rw [hleft]
            _ = (↑u⁻¹ * y) ^ k * f ^ k := by rw [mul_one]
            _ = 1 := ih
      obtain ⟨k, hk⟩ := hnil
      have h01 := hpow k
      rw [hk, mul_zero] at h01
      exact zero_ne_one h01
    have hnil_yf : IsNilpotent (y * f) := by
      rcases fitting_dichotomy K hind (y * f) with hu | hn
      · exact absurd hu hny
      · exact hn
    obtain ⟨k, hk⟩ := hnil_yf
    refine ⟨∑ i ∈ Finset.range k, (-(y * f)) ^ i, ?_⟩
    rw [Submodule.mem_bot]
    have hsum : (∑ i ∈ Finset.range k, (-(y * f)) ^ i) * (1 - (-(y * f))) =
        1 - (-(y * f)) ^ k := by
      clear hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        noncomm_ring
    have hmul : (∑ i ∈ Finset.range k, (-(y * f)) ^ i) * (y * f + 1) = 1 := by
      calc (∑ i ∈ Finset.range k, (-(y * f)) ^ i) * (y * f + 1)
          = (∑ i ∈ Finset.range k, (-(y * f)) ^ i) * (1 - (-(y * f))) := by
            congr 1; noncomm_ring
        _ = 1 - (-(y * f)) ^ k := hsum
        _ = 1 := by rw [neg_pow, hk, mul_zero, sub_zero]
    calc (∑ i ∈ Finset.range k, (-(y * f)) ^ i) * y * f +
          (∑ i ∈ Finset.range k, (-(y * f)) ^ i) - 1
        = (∑ i ∈ Finset.range k, (-(y * f)) ^ i) * (y * f + 1) - 1 := by noncomm_ring
      _ = 1 - 1 := by rw [hmul]
      _ = 0 := sub_self 1

end OMA.P_mo_422230

theorem OMA.solution : type_of% @OMA.S_mo_422230.main := by
  intro K A M _ _ _ _ _ _ _ _ _ _ _ hind r s radicalBasis socleBasis
  constructor
  · intro h i j
    have hmem : (radicalBasis i : Module.End Aᵐᵒᵖ M) ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) :=
      (radicalBasis i).2
    have hnil : IsNilpotent (radicalBasis i : Module.End Aᵐᵒᵖ M) :=
      (OMA.P_mo_422230.mem_jacobson_iff_isNilpotent K hind _).mp hmem
    have hs : (socleBasis j : M) ∈ moduleSocle Aᵐᵒᵖ M := (socleBasis j).2
    exact h _ hnil hs
  · intro hij f hnil
    have hmem : f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) :=
      (OMA.P_mo_422230.mem_jacobson_iff_isNilpotent K hind f).mpr hnil
    have hf_sub : f = ∑ i : Fin r, (radicalBasis.repr ⟨f, hmem⟩ i) •
        (radicalBasis i : Module.End Aᵐᵒᵖ M) := by
      have hrep := congrArg (fun u : ((Ring.jacobson (Module.End Aᵐᵒᵖ M)).restrictScalars K) =>
        (u : Module.End Aᵐᵒᵖ M)) (radicalBasis.sum_repr ⟨f, hmem⟩)
      push_cast at hrep
      exact hrep.symm
    intro x hx
    have hx_sub : x = ∑ j : Fin s, (socleBasis.repr ⟨x, hx⟩ j) • (socleBasis j : M) := by
      have hrep := congrArg (fun u : ((moduleSocle Aᵐᵒᵖ M).restrictScalars K) =>
        (u : M)) (socleBasis.sum_repr ⟨x, hx⟩)
      push_cast at hrep
      exact hrep.symm
    rw [LinearMap.mem_ker, hf_sub]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun i _ => smul_eq_zero.mpr (Or.inr ?_)
    rw [hx_sub]
    simp only [map_sum, LinearMap.map_smul_of_tower]
    exact Finset.sum_eq_zero fun j _ => by rw [hij i j, smul_zero]
