import OMAStatements.S_mo_249586

/-!
# Proof of OMA.S_mo_249586.main

For `g ≥ 2`, abelianizing the closed genus-`g` surface group gives homomorphisms
into any commutative group:
1. Mapping two distinct generators to `(1, 0)` and `(0, 1)` in `Multiplicative (ℤ × ℤ)`
   exhibits infinitely many pairwise distinct primitive elements `a₀ * a₁^k`.
2. Any generating set of `SurfaceGroup g` maps onto `Generator g → Multiplicative (ZMod 2)`
   of cardinality `2 ^ (2 * g)`, forcing size at least `2 * g`, while the `2 * g`
   defining generators realize the minimum.
-/

namespace OMA.P_mo_249586

open OMA.S_mo_249586

private noncomputable def abToSurface (g : ℕ) {A : Type*} [CommGroup A] (ψ : Generator g → A) :
    SurfaceGroup g →* A :=
  PresentedGroup.toGroup (rels := {surfaceRelator g}) (f := ψ) fun r hr => by
    rw [Set.mem_singleton_iff] at hr
    subst hr
    dsimp [surfaceRelator]
    rw [map_list_prod]
    refine List.prod_eq_one fun x hx => ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [List.mem_ofFn] at hy
    rcases hy with ⟨i, rfl⟩
    simp only [map_mul, map_inv]
    let u := (FreeGroup.lift ψ) (FreeGroup.of ((0 : Fin 2), i))
    let v := (FreeGroup.lift ψ) (FreeGroup.of ((1 : Fin 2), i))
    change u * v * u⁻¹ * v⁻¹ = 1
    rw [mul_assoc u v u⁻¹, mul_comm v u⁻¹, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel]

private lemma abToSurface_of (g : ℕ) {A : Type*} [CommGroup A] (ψ : Generator g → A)
    (p : Generator g) : abToSurface g ψ (PresentedGroup.of p) = ψ p :=
  PresentedGroup.toGroup.of _ (x := p)

private lemma infinite_primitive (g : ℕ) (hg : 2 ≤ g) :
    Set.Infinite {x : SurfaceGroup g | Primitive x} := by
  let p0 : Generator g := ((0 : Fin 2), ⟨0, by omega⟩)
  let p1 : Generator g := ((0 : Fin 2), ⟨1, by omega⟩)
  have hp01 : p0 ≠ p1 := by
    intro h
    have hfst := congr_arg (fun p : Generator g => p.2.1) h
    norm_num [p0, p1] at hfst
  let ψ : Generator g → Multiplicative (ℤ × ℤ) := fun p =>
    if p = p0 then Multiplicative.ofAdd (1, 0)
    else if p = p1 then Multiplicative.ofAdd (0, 1)
    else 1
  let π : SurfaceGroup g →* Multiplicative (ℤ × ℤ) := abToSurface g ψ
  have hπ0 : π (PresentedGroup.of p0) = Multiplicative.ofAdd (1, 0) := by
    simp [π, abToSurface_of, ψ]
  have hπ1 : π (PresentedGroup.of p1) = Multiplicative.ofAdd (0, 1) := by
    simp [π, abToSurface_of, ψ, hp01.symm]
  let seq : ℕ → SurfaceGroup g := fun k =>
    PresentedGroup.of p0 * (PresentedGroup.of p1) ^ k
  have hπ_seq : ∀ k : ℕ, π (seq k) = Multiplicative.ofAdd (1, (k : ℤ)) := fun k => by
    dsimp [seq]
    rw [map_mul, map_pow, hπ0, hπ1]
    rw [← ofAdd_nsmul, ← ofAdd_add]
    congr 1
    ext <;> simp
  have hinj : Function.Injective seq := by
    intro k₁ k₂ hk
    have h := congr_arg π hk
    rw [hπ_seq k₁, hπ_seq k₂] at h
    have hadd := Multiplicative.ofAdd.injective h
    have hsnd := congr_arg Prod.snd hadd
    omega
  have hprim : ∀ k : ℕ, seq k ∈ {x : SurfaceGroup g | Primitive x} := by
    intro k y n hn hy
    have h := congr_arg π hy
    rw [map_pow, hπ_seq k] at h
    obtain ⟨a, ha⟩ : ∃ ab : ℤ × ℤ, π y = Multiplicative.ofAdd ab :=
      ⟨Multiplicative.toAdd (π y), (ofAdd_toAdd _).symm⟩
    rw [ha, ← ofAdd_nsmul] at h
    have hadd := Multiplicative.ofAdd.injective h
    have hfst := congr_arg Prod.fst hadd
    simp only [nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast] at hfst
    by_cases ha0 : a.1 ≤ 0 <;> nlinarith
  exact Set.infinite_of_injective_forall_mem hinj hprim

private lemma least_generators (g : ℕ) :
    IsLeast {n : ℕ | ∃ f : Fin n → SurfaceGroup g, Subgroup.closure (Set.range f) = ⊤}
      (2 * g) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun k => PresentedGroup.of (finProdFinEquiv.symm k), ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective x
    rw [← hw]
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · rw [QuotientGroup.mk_one]
      exact Subgroup.one_mem _
    · intro p
      refine Subgroup.subset_closure ⟨finProdFinEquiv p, ?_⟩
      change PresentedGroup.of (finProdFinEquiv.symm (finProdFinEquiv p)) =
        QuotientGroup.mk (FreeGroup.of p)
      rw [finProdFinEquiv.symm_apply_apply]
      rfl
    · intro p hp
      rw [QuotientGroup.mk_inv]
      exact Subgroup.inv_mem _ hp
    · intro u v hu hv
      rw [QuotientGroup.mk_mul]
      exact Subgroup.mul_mem _ hu hv
  · rintro n ⟨f, hf⟩
    let A := Generator g → Multiplicative (ZMod 2)
    let ψ : Generator g → A := fun p q =>
      if p = q then Multiplicative.ofAdd (1 : ZMod 2) else 1
    let π : SurfaceGroup g →* A := abToSurface g ψ
    have hz01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
      fin_cases z
      · left; rfl
      · right; rfl
    have hA_sq : ∀ a : A, a * a = 1 := fun a => by
      ext q
      change Multiplicative.toAdd (a q) + Multiplicative.toAdd (a q) = 0
      rcases hz01 (Multiplicative.toAdd (a q)) with hz | hz
      · rw [hz]; rfl
      · rw [hz]; decide
    have hreach : ∀ s : Finset (Generator g), ∃ x : SurfaceGroup g, π x = ∏ p ∈ s, ψ p := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, by simp⟩
      | @insert p s hps ih =>
        obtain ⟨x, hx⟩ := ih
        refine ⟨PresentedGroup.of p * x, ?_⟩
        rw [map_mul, abToSurface_of, hx, Finset.prod_insert hps]
    have hπ_surj : Function.Surjective π := by
      intro a
      let s : Finset (Generator g) :=
        Finset.univ.filter fun p => a p = Multiplicative.ofAdd (1 : ZMod 2)
      obtain ⟨x, hx⟩ := hreach s
      refine ⟨x, ?_⟩
      rw [hx]
      funext q
      rw [Finset.prod_apply]
      dsimp only [ψ]
      by_cases hq : a q = Multiplicative.ofAdd (1 : ZMod 2)
      · have hqs : q ∈ s := by simp [s, hq]
        rw [Finset.prod_eq_single q (fun p _ hpq => if_neg hpq) (fun h => absurd hqs h)]
        rw [if_pos rfl, hq]
      · have hq1 : a q = 1 := by
          rcases hz01 (Multiplicative.toAdd (a q)) with hz | hz
          · change Multiplicative.toAdd (a q) = 0
            exact hz
          · exact absurd (by rw [← ofAdd_toAdd (a q), hz]) hq
        rw [hq1, Finset.prod_eq_one]
        intro p hp
        have hpq : p ≠ q := fun hp_eq => by
          subst hp_eq
          simp [s] at hp
          exact hq hp
        exact if_neg hpq
    let g' : Fin n → A := π ∘ f
    have hg'_top : Subgroup.closure (Set.range g') = ⊤ := by
      rw [eq_top_iff]
      intro a _
      obtain ⟨x, rfl⟩ := hπ_surj a
      have hx : x ∈ Subgroup.closure (Set.range f) := by rw [hf]; trivial
      refine Subgroup.closure_induction (p := fun y _ => π y ∈ Subgroup.closure (Set.range g'))
        ?_ ?_ ?_ ?_ hx
      · rintro y ⟨i, rfl⟩
        exact Subgroup.subset_closure ⟨i, rfl⟩
      · rw [map_one]
        exact Subgroup.one_mem _
      · intro u v _ _ hu hv
        rw [map_mul]
        exact Subgroup.mul_mem _ hu hv
      · intro u _ hu
        rw [map_inv]
        exact Subgroup.inv_mem _ hu
    let φ : Finset (Fin n) → A := fun s => ∏ i ∈ s, g' i
    have htoggle : ∀ (i : Fin n) (s : Finset (Fin n)),
        ∃ t : Finset (Fin n), g' i * φ s = φ t := by
      classical
      intro i s
      by_cases his : i ∈ s
      · refine ⟨s.erase i, ?_⟩
        dsimp [φ]
        rw [← Finset.mul_prod_erase s g' his, ← mul_assoc, hA_sq (g' i), one_mul]
      · refine ⟨insert i s, ?_⟩
        dsimp [φ]
        rw [Finset.prod_insert his]
    have hmul_prod : ∀ s t : Finset (Fin n), ∃ u : Finset (Fin n), φ s * φ t = φ u := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro t
        refine ⟨t, by simp [φ]⟩
      | @insert i s his ih =>
        intro t
        obtain ⟨u, hu⟩ := ih t
        obtain ⟨v, hv⟩ := htoggle i u
        refine ⟨v, ?_⟩
        dsimp [φ]
        rw [Finset.prod_insert his, mul_assoc]
        change g' i * (φ s * φ t) = φ v
        rw [hu, hv]
    have hφ_surj : Function.Surjective φ := by
      intro a
      have ha : a ∈ Subgroup.closure (Set.range g') := by rw [hg'_top]; trivial
      refine Subgroup.closure_induction (p := fun x _ => ∃ s : Finset (Fin n), φ s = x)
        ?_ ?_ ?_ ?_ ha
      · rintro x ⟨i, rfl⟩
        exact ⟨{i}, by simp [φ]⟩
      · exact ⟨∅, by simp [φ]⟩
      · rintro u v _ _ ⟨su, rfl⟩ ⟨tv, rfl⟩
        obtain ⟨w, hw⟩ := hmul_prod su tv
        exact ⟨w, hw.symm⟩
      · rintro u _ ⟨su, rfl⟩
        refine ⟨su, ?_⟩
        exact (inv_eq_of_mul_eq_one_right (hA_sq (φ su))).symm
    have hcard_le : Fintype.card A ≤ Fintype.card (Finset (Fin n)) :=
      Fintype.card_le_of_surjective φ hφ_surj
    have hcard_A : Fintype.card A = 2 ^ (2 * g) := by
      dsimp [A]
      rw [Fintype.card_fun, Fintype.card_congr Multiplicative.toAdd, ZMod.card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hcard_finset : Fintype.card (Finset (Fin n)) = 2 ^ n := by
      rw [Fintype.card_finset, Fintype.card_fin]
    rw [hcard_A, hcard_finset] at hcard_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le

end OMA.P_mo_249586

open OMA.S_mo_249586 OMA.P_mo_249586 in
theorem OMA.solution : type_of% @OMA.S_mo_249586.main := by
  intro g hg
  exact ⟨infinite_primitive g hg, least_generators g⟩
