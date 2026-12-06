import OMAStatements.S_mo_294263
import Mathlib

/-!
# Proof for MathOverflow 294263: Adjoint characteristic polynomial from the root system

Proves `OMA.S_mo_294263.main` over `ℂ` for a finite-dimensional Killing Lie algebra `L`
and Cartan subalgebra `H`:
1. Proves `charpoly_blockDiag` via `Matrix.charpoly_fromBlocks_zero₂₁` and `Matrix.charpoly_reindex`,
   and `charpoly_of_isNilpotent_sub_scalar` via `Matrix.charpoly_sub_scalar`.
2. Decomposes `L` as the internal direct sum of its generalized weight spaces
   `rootSpace H ⇑α` over `α : LieModule.Weight ℂ (↥H) L` using
   `LieModule.iSupIndep_genWeightSpace` and `LieModule.iSup_genWeightSpace_eq_top`.
3. In the `collectedBasis`, `ad ℂ L (h : L)` is block-diagonal with `(ad h - α h • 1)`
   nilpotent on `rootSpace H ⇑α`, `rootSpace H 0 = H.toLieSubmodule`, and
   `finrank ℂ (rootSpace H ⇑α) = 1` for `α ∈ H.root`.
-/

namespace OMA.P_mo_294263

open LieAlgebra Polynomial
open scoped BigOperators

private lemma charpoly_of_isEmpty {R : Type*} [CommRing R] {m : Type*}
    [Fintype m] [DecidableEq m] [IsEmpty m] (M : Matrix m m R) :
    M.charpoly = 1 := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_isEmpty]

private lemma charpoly_blockDiag {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (M : Matrix ((i : ι) × d i) ((i : ι) × d i) R)
    (hzero : ∀ i j : ι, i ≠ j → ∀ a b, M ⟨i, a⟩ ⟨j, b⟩ = 0) :
    (Matrix.submatrix M (fun p : (i : ↥s) × d i.1 => ⟨p.1.1, p.2⟩)
      (fun p : (i : ↥s) × d i.1 => ⟨p.1.1, p.2⟩)).charpoly =
      ∏ i ∈ s, (Matrix.submatrix M (fun a : d i => (⟨i, a⟩ : (j : ι) × d j))
        (fun a : d i => (⟨i, a⟩ : (j : ι) × d j))).charpoly := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have : IsEmpty ((i : ↥(∅ : Finset ι)) × d i.1) :=
      ⟨fun p => Finset.notMem_empty p.1.1 p.1.2⟩
    exact charpoly_of_isEmpty _
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    let e : d x ⊕ ((i : ↥s) × d i.1) ≃ (i : ↥(insert x s)) × d i.1 :=
      { toFun := Sum.elim
          (fun a => ⟨⟨x, Finset.mem_insert_self x s⟩, a⟩)
          (fun p => ⟨⟨p.1.1, Finset.mem_insert_of_mem p.1.2⟩, p.2⟩)
        invFun := fun p =>
          if h : p.1.1 = x then Sum.inl (h ▸ p.2)
          else Sum.inr ⟨⟨p.1.1, (Finset.mem_insert.mp p.1.2).resolve_left h⟩, p.2⟩
        left_inv := by
          rintro (a | ⟨⟨i, hi⟩, a⟩)
          · simp
          · have hne : i ≠ x := fun heq => hx (heq ▸ hi)
            simp [hne]
        right_inv := by
          rintro ⟨⟨i, hi⟩, a⟩
          by_cases h : i = x
          · subst h; simp
          · simp [h] }
    have hre := Matrix.charpoly_reindex e.symm
      (Matrix.submatrix M (fun p : (i : ↥(insert x s)) × d i.1 => ⟨p.1.1, p.2⟩)
        (fun p : (i : ↥(insert x s)) × d i.1 => ⟨p.1.1, p.2⟩))
    have hblock : Matrix.reindex e.symm e.symm
        (Matrix.submatrix M (fun p : (i : ↥(insert x s)) × d i.1 => ⟨p.1.1, p.2⟩)
          (fun p : (i : ↥(insert x s)) × d i.1 => ⟨p.1.1, p.2⟩)) =
        Matrix.fromBlocks
          (Matrix.submatrix M (fun a : d x => ⟨x, a⟩) (fun a : d x => ⟨x, a⟩))
          0 0
          (Matrix.submatrix M (fun p : (i : ↥s) × d i.1 => ⟨p.1.1, p.2⟩)
            (fun p : (i : ↥s) × d i.1 => ⟨p.1.1, p.2⟩)) := by
      ext (a | ⟨⟨i, hi⟩, a⟩) (b | ⟨⟨j, hj⟩, b⟩)
      · simp [Matrix.reindex_apply, e]
      · have hne : x ≠ j := fun heq => hx (heq ▸ hj)
        simp [Matrix.reindex_apply, e, hzero x j hne]
      · have hne : i ≠ x := fun heq => hx (heq ▸ hi)
        simp [Matrix.reindex_apply, e, hzero i x hne]
      · simp [Matrix.reindex_apply, e]
    rw [← hre, hblock, Matrix.charpoly_fromBlocks_zero₂₁, ih]

private lemma charpoly_of_isNilpotent_sub_scalar {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (c : K)
    (hnil : IsNilpotent (f - algebraMap K (Module.End K V) c)) :
    f.charpoly = (X - C c) ^ Module.finrank K V := by
  classical
  let b := Module.finBasis K V
  let M := LinearMap.toMatrix b b f
  have hnilM : IsNilpotent (f - algebraMap K (Module.End K V) c) := hnil
  have hcp := (LinearMap.isNilpotent_iff_charpoly (f - algebraMap K (Module.End K V) c)).mp hnilM
  rw [← LinearMap.charpoly_toMatrix _ b, map_sub, LinearMap.toMatrix_algebraMap,
    Matrix.charpoly_sub_scalar] at hcp
  have hcomp := congrArg (fun p : K[X] => p.comp (X - C c)) hcp
  rw [Polynomial.comp_assoc] at hcomp
  have hlin : (X + C c).comp (X - C c) = X := by simp
  rw [hlin, Polynomial.comp_X] at hcomp
  rw [← LinearMap.charpoly_toMatrix f b, hcomp]
  simp

private lemma collectedBasis_repr_of_mem {R ι M : Type*} [CommRing R] [DecidableEq ι]
    [AddCommGroup M] [Module R M] {A : ι → Submodule R M} (h : DirectSum.IsInternal A)
    {α : ι → Type*} (v : (i : ι) → Module.Basis (α i) R ↥(A i))
    (i : ι) (x : ↥(A i)) (j : ι) (a : α j) :
    ((h.collectedBasis v).repr (x : M)) ⟨j, a⟩ =
      if hij : i = j then (v i).repr x (hij ▸ a) else 0 := by
  have hcoe : (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm (x : M) =
      DirectSum.of (fun k => ↥(A k)) i x :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm_apply_eq.mpr
      (DirectSum.coeLinearMap_of A i x).symm
  change ((sigmaFinsuppLequivDFinsupp R).symm
    ((DFinsupp.mapRange.linearEquiv fun k => (v k).repr)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm (x : M)))) ⟨j, a⟩ = _
  rw [hcoe, DFinsupp.mapRange.linearEquiv_apply]
  change ((sigmaFinsuppLequivDFinsupp R).symm
    (DFinsupp.mapRange (fun k => (v k).repr) (fun k => map_zero _)
      (DFinsupp.single (β := fun k => ↥(A k)) i x))) ⟨j, a⟩ = _
  rw [DFinsupp.mapRange_single]
  change (DFinsupp.single (β := fun k => α k →₀ R) i ((v i).repr x)) j a = _
  by_cases hij : i = j
  · subst hij; simp [DFinsupp.single_apply]
  · simp [hij, DFinsupp.single_apply]

private lemma collectedBasis_apply {R ι M : Type*} [CommRing R] [DecidableEq ι]
    [AddCommGroup M] [Module R M] {A : ι → Submodule R M} (h : DirectSum.IsInternal A)
    {α : ι → Type*} (v : (i : ι) → Module.Basis (α i) R ↥(A i))
    (i : ι) (a : α i) :
    h.collectedBasis v ⟨i, a⟩ = (v i a : M) := by
  apply (h.collectedBasis v).repr.injective
  ext ⟨j, b⟩
  rw [(h.collectedBasis v).repr_self, collectedBasis_repr_of_mem h v i (v i a) j b]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, Module.Basis.repr_self]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · simp [hij]

end OMA.P_mo_294263

open LieAlgebra Polynomial

/-- Proves that `ad h` has characteristic polynomial equal to `rootPolynomial` of the Killing root system. -/
theorem OMA.solution : type_of% @OMA.S_mo_294263.main := by
  intro L _ _ _ _ H _ h
  classical
  rcases subsingleton_or_nontrivial L with hsub | hnontriv
  · have : Subsingleton H := inferInstance
    let b := Module.finBasis ℂ L
    have hL0 : Module.finrank ℂ L = 0 := Module.finrank_zero_of_subsingleton
    have hH0 : Module.finrank ℂ H = 0 := Module.finrank_zero_of_subsingleton
    have : IsEmpty ↥H.root :=
      ⟨fun α => α.1.genWeightSpace_ne_bot' (Subsingleton.elim _ _)⟩
    have : IsEmpty (Fin (Module.finrank ℂ L)) := by rw [hL0]; infer_instance
    rw [← LinearMap.charpoly_toMatrix _ b, OMA.P_mo_294263.charpoly_of_isEmpty]
    simp [OMA.S_mo_294263.rootPolynomial, hH0]
  · have : Nontrivial ↥H := by
      rw [nontrivial_iff]
      by_contra hnot
      push Not at hnot
      have hnorm : H.normalizer = H := LieSubalgebra.IsCartanSubalgebra.self_normalizing
      have hall : ∀ x : L, x ∈ H := by
        intro x
        rw [← hnorm]
        intro y
        have hy0 : y = 0 := hnot y 0
        rw [hy0]
        simp
      obtain ⟨x, y, hxy⟩ := exists_pair_ne L
      have hx0 := hnot ⟨x, hall x⟩ ⟨y, hall y⟩
      exact hxy (congrArg Subtype.val hx0)
    have h0_eq : (LieModule.genWeightSpace L (0 : ↥H → ℂ) : Submodule ℂ L) = H.toLieSubmodule := by
      exact congrArg LieSubmodule.toSubmodule (LieAlgebra.rootSpace_zero_eq ℂ L H)
    have : Nontrivial ↥(LieModule.genWeightSpace L (0 : ↥H → ℂ)) := by
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := exists_pair_ne ↥H
      have hx' : x ∈ LieModule.genWeightSpace L (0 : ↥H → ℂ) := by
        change x ∈ (LieModule.genWeightSpace L (0 : ↥H → ℂ) : Submodule ℂ L)
        rw [h0_eq]; exact hx
      have hy' : y ∈ LieModule.genWeightSpace L (0 : ↥H → ℂ) := by
        change y ∈ (LieModule.genWeightSpace L (0 : ↥H → ℂ) : Submodule ℂ L)
        rw [h0_eq]; exact hy
      refine ⟨⟨⟨x, hx'⟩, ⟨y, hy'⟩, fun heq => ?_⟩⟩
      have hxeq : x = y := congrArg Subtype.val heq
      exact hxy (Subtype.ext hxeq)
    let ι := LieModule.Weight ℂ (↥H) L
    let : Fintype ι := Fintype.ofFinite ι
    let A : ι → Submodule ℂ L := fun α => (rootSpace H ⇑α : Submodule ℂ L)
    have hindep : iSupIndep A := by
      have hL_indep :=
        (LieModule.iSupIndep_genWeightSpace ℂ (↥H) L).comp (DFunLike.coe_injective (F := ι))
      rw [iSupIndep_def] at hL_indep ⊢
      intro α
      have hd := hL_indep α
      rw [disjoint_iff] at hd ⊢
      change (rootSpace H ⇑α ⊓ ⨆ (β : ι) (_ : β ≠ α), rootSpace H ⇑β :
          LieSubmodule ℂ (↥H) L) = ⊥ at hd
      have hle : (⨆ (β) (_ : β ≠ α), A β) ≤
          ((⨆ (β : ι) (_ : β ≠ α), (rootSpace H ⇑β : LieSubmodule ℂ (↥H) L) :
            LieSubmodule ℂ (↥H) L) : Submodule ℂ L) := by
        refine iSup₂_le fun β hβα => ?_
        exact le_iSup₂ (f := fun (β : ι) (_ : β ≠ α) => (rootSpace H ⇑β : LieSubmodule ℂ (↥H) L))
          β hβα
      refine le_antisymm ?_ bot_le
      calc
        A α ⊓ ⨆ (β) (_ : β ≠ α), A β
          ≤ A α ⊓ ((⨆ (β : ι) (_ : β ≠ α), (rootSpace H ⇑β : LieSubmodule ℂ (↥H) L) :
              LieSubmodule ℂ (↥H) L) : Submodule ℂ L) := inf_le_inf_left _ hle
        _ = (((rootSpace H ⇑α ⊓ ⨆ (β : ι) (_ : β ≠ α), rootSpace H ⇑β :
              LieSubmodule ℂ (↥H) L) : Submodule ℂ L)) := rfl
        _ = ((⊥ : LieSubmodule ℂ (↥H) L) : Submodule ℂ L) := by rw [hd]
        _ = ⊥ := rfl
    have hsup : iSup A = ⊤ := by
      let S_sub : Submodule ℂ L := iSup A
      let S_lie : LieSubmodule ℂ (↥H) L :=
        { S_sub with
          lie_mem := by
            intro y m hm
            have hmap : S_sub.map (LieModule.toEnd ℂ (↥H) L y) ≤ S_sub := by
              refine Submodule.map_le_iff_le_comap.mpr (iSup_le fun α => ?_)
              intro z hz
              exact le_iSup A α ((rootSpace H ⇑α).lie_mem hz)
            exact hmap ⟨m, hm, rfl⟩ }
      have htop_lie : (⊤ : LieSubmodule ℂ (↥H) L) ≤ S_lie := by
        rw [← LieModule.iSup_genWeightSpace_eq_top ℂ (↥H) L]
        refine iSup_le fun χ => ?_
        by_cases hbot : LieModule.genWeightSpace L χ = ⊥
        · rw [hbot]; exact bot_le
        · exact le_iSup A ⟨χ, hbot⟩
      rw [eq_top_iff]
      intro x _
      exact htop_lie trivial
    have hint : DirectSum.IsInternal A :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hsup
    let T : Module.End ℂ L := LieAlgebra.ad ℂ L (h : L)
    have hinv : ∀ α : ι, ∀ x ∈ A α, T x ∈ A α := fun α x hx =>
      (rootSpace H ⇑α).lie_mem (x := h) hx
    let d : ι → Type := fun α => Fin (Module.finrank ℂ ↥(A α))
    let v : (α : ι) → Module.Basis (d α) ℂ ↥(A α) := fun α => Module.finBasis ℂ ↥(A α)
    let B := hint.collectedBasis v
    let M := LinearMap.toMatrix B B T
    have hzero : ∀ α β : ι, α ≠ β → ∀ a b, M ⟨α, a⟩ ⟨β, b⟩ = 0 := by
      intro α β hne a b
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, OMA.P_mo_294263.collectedBasis_apply hint v β b]
      have hmem : T (v β b : L) ∈ A β := hinv β _ (v β b).2
      rw [OMA.P_mo_294263.collectedBasis_repr_of_mem hint v β ⟨T (v β b : L), hmem⟩ α a]
      simp [hne.symm]
    let e_all : ((α : ↥(Finset.univ : Finset ι)) × d α.1) ≃ ((α : ι) × d α) :=
      { toFun := fun p => ⟨p.1.1, p.2⟩
        invFun := fun p => ⟨⟨p.1, Finset.mem_univ _⟩, p.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hchar_M : M.charpoly =
        ∏ α : ι, (Matrix.submatrix M (fun a : d α => (⟨α, a⟩ : (β : ι) × d β))
          (fun a : d α => (⟨α, a⟩ : (β : ι) × d β))).charpoly := by
      have hre := Matrix.charpoly_reindex e_all.symm M
      have hsub : Matrix.reindex e_all.symm e_all.symm M =
          Matrix.submatrix M (fun p : (α : ↥(Finset.univ : Finset ι)) × d α.1 => ⟨p.1.1, p.2⟩)
            (fun p : (α : ↥(Finset.univ : Finset ι)) × d α.1 => ⟨p.1.1, p.2⟩) := rfl
      rw [← hre, hsub, OMA.P_mo_294263.charpoly_blockDiag Finset.univ M hzero]
    have hblock : ∀ α : ι,
        (Matrix.submatrix M (fun a : d α => (⟨α, a⟩ : (β : ι) × d β))
          (fun a : d α => (⟨α, a⟩ : (β : ι) × d β))) =
          LinearMap.toMatrix (v α) (v α) (T.restrict (hinv α)) := by
      intro α
      ext a b
      dsimp only [M]
      rw [Matrix.submatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
        OMA.P_mo_294263.collectedBasis_apply hint v α b]
      have hmem : T (v α b : L) ∈ A α := hinv α _ (v α b).2
      rw [OMA.P_mo_294263.collectedBasis_repr_of_mem hint v α ⟨T (v α b : L), hmem⟩ α a]
      simp [LinearMap.restrict_apply]
    have hfactor : ∀ α : ι,
        (T.restrict (hinv α)).charpoly = (X - C (α h)) ^ Module.finrank ℂ ↥(A α) := by
      intro α
      apply OMA.P_mo_294263.charpoly_of_isNilpotent_sub_scalar
      have hnil := LieModule.isNilpotent_toEnd_sub_algebraMap L (⇑α) h
      exact hnil
    rw [← LinearMap.charpoly_toMatrix T B, hchar_M]
    simp_rw [hblock, LinearMap.charpoly_toMatrix, hfactor]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ι))]
    have h0_factor :
        (X - C ((0 : ι) h)) ^ Module.finrank ℂ ↥(A 0) = X ^ Module.finrank ℂ ↥H := by
      have h0val : (0 : ι) h = 0 := rfl
      have hdim0 : Module.finrank ℂ ↥(A 0) = Module.finrank ℂ ↥H := by
        have hsub_eq : A 0 = H.toLieSubmodule.toSubmodule := by
          simp [A]
        rw [hsub_eq]
        rfl
      rw [h0val, C_0, sub_zero, hdim0]
    have mem_root_iff : ∀ α : ι, α ∈ H.root ↔ α.IsNonZero := fun α => by simp
    have herase : Finset.univ.erase (0 : ι) = H.root := by
      ext α
      simp [LieModule.Weight.isNonZero_iff_ne_zero]
    rw [h0_factor, herase, OMA.S_mo_294263.rootPolynomial]
    congr 1
    have hprod_eq :
        ∏ α ∈ H.root, (X - C (α h)) ^ Module.finrank ℂ ↥(A α) =
          ∏ i : ↥H.root, (X - C ((LieAlgebra.IsKilling.rootSystem H).toLinearMap
            ((LieAlgebra.IsKilling.rootSystem H).root i) h)) := by
      rw [← Finset.prod_coe_sort H.root]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hdim1 : Module.finrank ℂ ↥(A i.1) = 1 :=
        LieAlgebra.IsKilling.finrank_rootSpace_eq_one i.1 ((mem_root_iff i.1).mp i.2)
      rw [hdim1, pow_one]
      rfl
    exact hprod_eq
