import OMAStatements.S_mo_138371

/-!
# Proof of Pair Connectivity Formulas for Random Functional Digraphs

Proves all four conjuncts of `OMA.S_mo_138371.main`:
1. Recursive component decomposition `allMass` by decomposing the connected component `S` of a base vertex `u`.
2. Nonnegativity and unit total mass for stochastic transition matrices.
3. Exact weak-component partition law via Möbius inversion on the partition lattice `Setoid (Vertex n)`.
4. Pairwise connectivity probability `pairProbability` via the same component decomposition.
-/

namespace OMA.Mo138371

open Finset OMA.S_mo_138371

section ComponentDecomp

open Classical in
private noncomputable def compU {V : Type} [Fintype V] (u : V) (f : V → V) : Finset V :=
  Finset.univ.filter fun x => subsetRel f u x

private lemma subsetRel_refl {V : Type} (f : V → V) (x : V) : subsetRel f x x :=
  Relation.EqvGen.refl x

private lemma subsetRel_symm {V : Type} {f : V → V} {x y : V}
    (h : subsetRel f x y) : subsetRel f y x :=
  Relation.EqvGen.symm x y h

private lemma subsetRel_trans {V : Type} {f : V → V} {x y z : V}
    (h1 : subsetRel f x y) (h2 : subsetRel f y z) : subsetRel f x z :=
  Relation.EqvGen.trans x y z h1 h2

private lemma subsetRel_step {V : Type} (f : V → V) (x : V) : subsetRel f x (f x) :=
  Relation.EqvGen.rel x (f x) rfl

private lemma mem_compU_self {V : Type} [Fintype V] (u : V) (f : V → V) :
    u ∈ compU u f := by
  classical
  simp [compU, subsetRel_refl]

private lemma mem_compU_iff {V : Type} [Fintype V] (u : V) (f : V → V) (x : V) :
    x ∈ compU u f ↔ subsetRel f u x := by
  classical
  simp [compU]

private lemma compU_invariant {V : Type} [Fintype V] (u : V) (f : V → V) (x : V) :
    f x ∈ compU u f ↔ x ∈ compU u f := by
  rw [mem_compU_iff, mem_compU_iff]
  constructor
  · intro h
    exact subsetRel_trans h (subsetRel_symm (subsetRel_step f x))
  · intro h
    exact subsetRel_trans h (subsetRel_step f x)

private lemma subsetRel_mem_iff_of_invariant {V : Type} (f : V → V) (S : Finset V)
    (hinv : ∀ z, f z ∈ S ↔ z ∈ S) {x y : V} (h : subsetRel f x y) :
    x ∈ S ↔ y ∈ S := by
  induction h with
  | rel a b hab =>
    subst hab
    exact (hinv a).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma restrict_subsetRel {V : Type} (f : V → V) (S : Finset V)
    (hinv : ∀ z, f z ∈ S ↔ z ∈ S) (g : S → S)
    (hg : ∀ z : S, (g z).1 = f z.1) {x y : S} (h : subsetRel f x.1 y.1) :
    subsetRel g x y := by
  have hrec : ∀ a b : V, subsetRel f a b → ∀ ha : a ∈ S, ∀ hb : b ∈ S,
      subsetRel g ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | rel a b hfab =>
      intro ha hb
      refine Relation.EqvGen.rel _ _ ?_
      apply Subtype.ext
      rw [hg ⟨a, ha⟩, hfab]
    | refl a =>
      intro ha hb
      exact Relation.EqvGen.refl _
    | symm a b hab ih =>
      intro hb ha
      exact subsetRel_symm (ih ha hb)
    | trans a b c hab hbc ih1 ih2 =>
      intro ha hc
      have hb : b ∈ S := (subsetRel_mem_iff_of_invariant f S hinv hab).mp ha
      exact subsetRel_trans (ih1 ha hb) (ih2 hb hc)
  exact hrec x.1 y.1 h x.2 y.2

private lemma lift_subsetRel {V : Type} (f : V → V) (S : Finset V) (g : S → S)
    (hg : ∀ z : S, (g z).1 = f z.1) {x y : S} (h : subsetRel g x y) :
    subsetRel f x.1 y.1 := by
  induction h with
  | rel a b hab =>
    refine Relation.EqvGen.rel a.1 b.1 ?_
    rw [← hg a, hab]
  | refl a => exact subsetRel_refl f a.1
  | symm _ _ _ ih => exact subsetRel_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact subsetRel_trans ih1 ih2

open Classical in
private noncomputable def fiberEquiv {V : Type} [Fintype V] [DecidableEq V]
    (u : V) (S : Finset V) (hu : u ∈ S) :
    {f : V → V // compU u f = S} ≃
      ({g : S → S // subsetConnected g} × (↥Sᶜ → ↥Sᶜ)) where
  toFun := fun ⟨f₀, hf₀⟩ =>
    let hinv : ∀ z, f₀ z ∈ S ↔ z ∈ S := fun z => by
      have hz := compU_invariant u f₀ z
      rwa [hf₀] at hz
    let g : S → S := fun x => ⟨f₀ x.1, (hinv x.1).mpr x.2⟩
    let hg : subsetConnected g := fun x y => by
      have hx : subsetRel f₀ u x.1 := (mem_compU_iff u f₀ x.1).mp (hf₀.symm ▸ x.2)
      have hy : subsetRel f₀ u y.1 := (mem_compU_iff u f₀ y.1).mp (hf₀.symm ▸ y.2)
      exact restrict_subsetRel f₀ S hinv g (fun _ => rfl)
        (subsetRel_trans (subsetRel_symm hx) hy)
    let h : ↥Sᶜ → ↥Sᶜ := fun x =>
      ⟨f₀ x.1, by
        rw [mem_compl]
        intro hmem
        exact (mem_compl.mp x.2) ((hinv x.1).mp hmem)⟩
    (⟨g, hg⟩, h)
  invFun p :=
    let f : V → V := fun x =>
      if hx : x ∈ S then (p.1.1 ⟨x, hx⟩).1
      else (p.2 ⟨x, mem_compl.mpr hx⟩).1
    have hinv : ∀ z, f z ∈ S ↔ z ∈ S := fun z => by
      by_cases hz : z ∈ S
      · simp [f, hz]
      · have hnot : (p.2 ⟨z, mem_compl.mpr hz⟩).1 ∉ S :=
          mem_compl.mp (p.2 ⟨z, mem_compl.mpr hz⟩).2
        simp [f, hz, hnot]
    have hcomp : compU u f = S := by
      ext x
      rw [mem_compU_iff]
      constructor
      · intro hx
        exact (subsetRel_mem_iff_of_invariant f S hinv hx).mp hu
      · intro hx
        have hconn : subsetRel p.1.1 ⟨u, hu⟩ ⟨x, hx⟩ := p.1.2 ⟨u, hu⟩ ⟨x, hx⟩
        exact lift_subsetRel f S p.1.1 (fun z => by simp [f, z.2]) hconn
    ⟨f, hcomp⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx]
  right_inv p := by
    ext
    · simp
    · have hnot : ∀ x : ↥Sᶜ, x.1 ∉ S := fun x => mem_compl.mp x.2
      simp [hnot]

private lemma mapWeight_split {V : Type} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (S : Finset V) (u : V) (hu : u ∈ S)
    (f : {f : V → V // compU u f = S}) :
    mapWeight a f.1 =
      mapWeight (restrictMatrix a S) (fiberEquiv u S hu f).1.1 *
        mapWeight (restrictMatrix a Sᶜ) (fiberEquiv u S hu f).2 := by
  classical
  rw [mapWeight, mapWeight, mapWeight]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)
    (fun i => a i (f.1 i))]
  congr 1
  · have hfilt : Finset.univ.filter (fun i : V => i ∈ S) = S := by ext; simp
    rw [hfilt, ← Finset.prod_coe_sort S]
    rfl
  · have hfilt : Finset.univ.filter (fun i : V => i ∉ S) = Sᶜ := by ext; simp
    rw [hfilt, ← Finset.prod_coe_sort Sᶜ]
    rfl

private lemma sum_fiber_compU_eq {V : Type} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (u : V) (S : Finset V) (hu : u ∈ S) :
    (∑ f : V → V, if compU u f = S then mapWeight a f else 0) =
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) := by
  classical
  have h1 : (∑ f : V → V, if compU u f = S then mapWeight a f else 0) =
      ∑ f : {f : V → V // compU u f = S}, mapWeight a f.1 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun f : V → V => compU u f = S)
      (fun f => by simp) (fun f => mapWeight a f)
  rw [h1]
  have h2 : connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) =
      ∑ p : ({g : S → S // subsetConnected g} × (↥Sᶜ → ↥Sᶜ)),
        mapWeight (restrictMatrix a S) p.1.1 * mapWeight (restrictMatrix a Sᶜ) p.2 := by
    rw [connectedTotal, allMass, Fintype.prod_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    rfl
  rw [h2]
  exact Fintype.sum_equiv (fiberEquiv u S hu)
    (fun f => mapWeight a f.1)
    (fun p => mapWeight (restrictMatrix a S) p.1.1 * mapWeight (restrictMatrix a Sᶜ) p.2)
    (fun f => mapWeight_split a S u hu f)

private lemma compU_eq_univ_iff {V : Type} [Fintype V] (u : V) (f : V → V) :
    compU u f = Finset.univ ↔ subsetConnected f := by
  constructor
  · intro h x y
    have hx : subsetRel f u x := (mem_compU_iff u f x).mp (h.symm ▸ Finset.mem_univ x)
    have hy : subsetRel f u y := (mem_compU_iff u f y).mp (h.symm ▸ Finset.mem_univ y)
    exact subsetRel_trans (subsetRel_symm hx) hy
  · intro h
    ext x
    simp [mem_compU_iff, h u x]

private lemma part1 (V : Type) [Fintype V] [DecidableEq V] (a : V → V → ℝ) (u : V) :
    allMass a = connectedTotal a + ∑ S : Finset V, if u ∈ S ∧ S ≠ Finset.univ then
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0 := by
  classical
  have htot : allMass a = ∑ f : V → V, mapWeight a f := by
    rw [allMass, Fintype.prod_sum]
    rfl
  rw [htot, ← Finset.sum_fiberwise Finset.univ (compU u) (mapWeight a)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
  have huniv : (∑ f ∈ Finset.univ.filter (fun f => compU u f = Finset.univ), mapWeight a f) =
      connectedTotal a := by
    rw [connectedTotal]
    have hf : Finset.univ.filter (fun f : V → V => compU u f = Finset.univ) =
        Finset.univ.filter (fun f : V → V => subsetConnected f) := by
      ext f
      simp [compU_eq_univ_iff]
    rw [hf]
    exact Finset.sum_subtype (Finset.univ.filter fun f : V → V => subsetConnected f)
      (fun f => by simp) (fun f => mapWeight a f)
  rw [huniv]
  congr 1
  have hsplit : (∑ S ∈ Finset.univ.erase Finset.univ,
        ∑ f ∈ Finset.univ.filter (fun f => compU u f = S), mapWeight a f) =
      ∑ S : Finset V, if S ≠ Finset.univ then
        ∑ f : V → V, (if compU u f = S then mapWeight a f else 0) else 0 := by
    rw [← Finset.sum_filter (p := fun S => S ≠ Finset.univ)]
    have hfilt : Finset.univ.filter (fun S : Finset V => S ≠ Finset.univ) =
        Finset.univ.erase Finset.univ := by
      ext S
      simp [Finset.mem_erase]
    rw [hfilt]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_filter]
  rw [hsplit]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hne : S = Finset.univ
  · simp [hne]
  · by_cases hu : u ∈ S
    · simp only [hu, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact sum_fiber_compU_eq a u S hu
    · have hzero : ∀ f : V → V, compU u f ≠ S := fun f hf =>
        hu (hf ▸ mem_compU_self u f)
      simp [hu, hne, hzero]

end ComponentDecomp

section MainParts

private lemma part2 (n : ℕ) (a : Vertex n → Vertex n → ℝ)
    (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_row : ∀ i, ∑ j, a i j = 1) :
    (∀ f, 0 ≤ mass a f) ∧ (∑ f : Vertex n → Vertex n, mass a f) = 1 := by
  constructor
  · intro f
    exact Finset.prod_nonneg fun i _ => ha_nonneg i (f i)
  · have h := (Fintype.prod_sum (fun i j => a i j)).symm
    have hm : (∑ f : Vertex n → Vertex n, mass a f) =
        ∑ f : Vertex n → Vertex n, ∏ i, a i (f i) := rfl
    rw [hm, h]
    exact Finset.prod_eq_one fun i _ => ha_row i

private lemma component_le_iff {n : ℕ} (f : Vertex n → Vertex n) (Q : Setoid (Vertex n)) :
    component f ≤ Q ↔ ∀ i, Q.r i (f i) := by
  constructor
  · intro h i
    exact (Setoid.le_def.mp h) (Relation.EqvGen.rel i (f i) rfl)
  · intro h
    rw [Setoid.le_def]
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      subst hab
      exact h a
    | refl a => exact Q.refl a
    | symm _ _ _ ih => exact Q.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact Q.trans ih1 ih2

open Classical in
private lemma internalMass_eq_sum {n : ℕ} (a : Vertex n → Vertex n → ℝ)
    (Q : Setoid (Vertex n)) :
    internalMass a Q =
      ∑ R ∈ Finset.Iic Q, ∑ f : Vertex n → Vertex n,
        if component f = R then mass a f else 0 := by
  rw [internalMass, Fintype.prod_sum]
  have hprod : ∀ f : Vertex n → Vertex n,
      (∏ i : Vertex n, if Q.r i (f i) then a i (f i) else 0) =
        if component f ≤ Q then mass a f else 0 := by
    intro f
    by_cases hle : component f ≤ Q
    · have hq : ∀ i, Q.r i (f i) := (component_le_iff f Q).mp hle
      simp [hle, hq, mass]
    · have hnot : ∃ i, ¬ Q.r i (f i) := by
        by_contra hall
        push Not at hall
        exact hle ((component_le_iff f Q).mpr hall)
      obtain ⟨i, hi⟩ := hnot
      rw [if_neg hle]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [hprod]
  have hfilt : Finset.univ.filter (fun R : Setoid (Vertex n) => R ≤ Q) = Finset.Iic Q := by
    ext R
    simp
  have hfib : (∑ R ∈ Finset.Iic Q, ∑ f : Vertex n → Vertex n,
        if component f = R then mass a f else 0) =
      ∑ R : Setoid (Vertex n), ∑ f : Vertex n → Vertex n,
        if R ≤ Q then (if component f = R then mass a f else 0) else 0 := by
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hR : R ≤ Q <;> simp [hR]
  rw [hfib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hite : ∀ R : Setoid (Vertex n),
      (if R ≤ Q then (if component f = R then mass a f else 0) else 0) =
        if R = component f then (if R ≤ Q then mass a f else 0) else 0 := fun R => by
    by_cases heq : R = component f
    · subst heq
      simp
    · have heq' : component f ≠ R := Ne.symm heq
      simp [heq, heq']
  simp_rw [hite]
  rw [Finset.sum_ite_eq' Finset.univ (component f) (fun R => if R ≤ Q then mass a f else 0)]
  simp

open Classical in
private lemma part3 (n : ℕ) (a : Vertex n → Vertex n → ℝ) (P : Setoid (Vertex n)) :
    (∑ f : Vertex n → Vertex n, if component f = P then mass a f else 0) =
      ∑ Q ∈ Finset.Iic P, IncidenceAlgebra.mu ℝ Q P * internalMass a Q := by
  let g : Setoid (Vertex n) → ℝ :=
    fun R => ∑ f : Vertex n → Vertex n, if component f = R then mass a f else 0
  have hrewrite : (∑ Q ∈ Finset.Iic P, IncidenceAlgebra.mu ℝ Q P * internalMass a Q) =
      ∑ Q ∈ Finset.Iic P, IncidenceAlgebra.mu ℝ Q P * ∑ R ∈ Finset.Iic Q, g R := by
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [internalMass_eq_sum]
  rw [hrewrite]
  have hexpand : (∑ Q ∈ Finset.Iic P, IncidenceAlgebra.mu ℝ Q P * ∑ R ∈ Finset.Iic Q, g R) =
      ∑ Q : Setoid (Vertex n), ∑ R : Setoid (Vertex n),
        if Q ≤ P ∧ R ≤ Q then IncidenceAlgebra.mu ℝ Q P * g R else 0 := by
    have hfilt : Finset.univ.filter (fun Q : Setoid (Vertex n) => Q ≤ P) = Finset.Iic P := by
      ext; simp
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases hQP : Q ≤ P
    · rw [if_pos hQP, Finset.mul_sum]
      have hfiltQ : Finset.univ.filter (fun R : Setoid (Vertex n) => R ≤ Q) = Finset.Iic Q := by
        ext; simp
      rw [← hfiltQ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hRQ : R ≤ Q
      · simp [hQP, hRQ]
      · simp [hQP, hRQ]
    · simp [hQP]
  rw [hexpand, Finset.sum_comm]
  have hgroup : (∑ R : Setoid (Vertex n), ∑ Q : Setoid (Vertex n),
        if Q ≤ P ∧ R ≤ Q then IncidenceAlgebra.mu ℝ Q P * g R else 0) =
      ∑ R ∈ Finset.Iic P,
        (∑ Q ∈ Finset.Icc R P, (IncidenceAlgebra.zeta ℝ) R Q * IncidenceAlgebra.mu ℝ Q P) *
          g R := by
    have hfiltP : Finset.univ.filter (fun R : Setoid (Vertex n) => R ≤ P) = Finset.Iic P := by
      ext; simp
    rw [← hfiltP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hRP : R ≤ P
    · rw [if_pos hRP, Finset.sum_mul]
      have hfiltIcc : Finset.univ.filter (fun Q : Setoid (Vertex n) => R ≤ Q ∧ Q ≤ P) =
          Finset.Icc R P := by
        ext; simp
      rw [← hfiltIcc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hQ : R ≤ Q ∧ Q ≤ P
      · rw [if_pos hQ, if_pos ⟨hQ.2, hQ.1⟩, IncidenceAlgebra.zeta_apply, if_pos hQ.1, one_mul]
      · simp [hQ, And.comm]
    · rw [if_neg hRP]
      exact Finset.sum_eq_zero fun Q _ => by
        rw [if_neg (fun h => hRP (le_trans h.2 h.1))]
  have hinv : ∀ R ∈ Finset.Iic P,
      (∑ Q ∈ Finset.Icc R P, (IncidenceAlgebra.zeta ℝ) R Q * IncidenceAlgebra.mu ℝ Q P) =
        if R = P then 1 else 0 := fun R _ => by
    rw [← IncidenceAlgebra.mul_apply, IncidenceAlgebra.zeta_mul_mu, IncidenceAlgebra.one_apply]
  have hgroup' :
      (∑ R ∈ Finset.Iic P,
        (∑ Q ∈ Finset.Icc R P, (IncidenceAlgebra.zeta ℝ) R Q * IncidenceAlgebra.mu ℝ Q P) *
          g R) =
      g P := by
    have hcongr : (∑ R ∈ Finset.Iic P,
          (∑ Q ∈ Finset.Icc R P, (IncidenceAlgebra.zeta ℝ) R Q * IncidenceAlgebra.mu ℝ Q P) *
            g R) =
        ∑ R ∈ Finset.Iic P, (if R = P then (1 : ℝ) else 0) * g R :=
      Finset.sum_congr rfl fun R hR => by rw [hinv R hR]
    rw [hcongr]
    have hdelta : ∀ R : Setoid (Vertex n),
        (if R = P then (1 : ℝ) else 0) * g R = if R = P then g R else 0 := fun R => by
      by_cases h : R = P <;> simp [h]
    simp_rw [hdelta]
    rw [Finset.sum_ite_eq' (Finset.Iic P) P g]
    simp
  rw [hgroup, hgroup']

private lemma part4 (n : ℕ) (a : Vertex n → Vertex n → ℝ) (u v : Vertex n) :
    pairProbability a u v = ∑ S : Finset (Vertex n),
      if v ∈ S ∧ u ∈ S then
        connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0 := by
  classical
  rw [pairProbability]
  have hmass : ∀ f : Vertex n → Vertex n,
      (if (component f).r u v then mass a f else 0) =
        if v ∈ compU u f then mapWeight a f else 0 := fun f => by
    have hrel : (component f).r u v ↔ v ∈ compU u f := by
      change subsetRel f u v ↔ v ∈ compU u f
      exact (mem_compU_iff u f v).symm
    by_cases h : (component f).r u v
    · rw [if_pos h, if_pos (hrel.mp h), mass, mapWeight]
    · rw [if_neg h, if_neg (fun hv => h (hrel.mpr hv))]
  simp_rw [hmass]
  rw [← Finset.sum_fiberwise Finset.univ (compU u)
    (fun f => if v ∈ compU u f then mapWeight a f else 0)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcongr : (∑ f ∈ Finset.univ.filter (fun f => compU u f = S),
        if v ∈ compU u f then mapWeight a f else 0) =
      if v ∈ S then ∑ f : Vertex n → Vertex n,
        (if compU u f = S then mapWeight a f else 0) else 0 := by
    by_cases hv : v ∈ S
    · rw [if_pos hv, Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : compU u f = S
      · simp [hf, hv]
      · simp [hf]
    · rw [if_neg hv]
      exact Finset.sum_eq_zero fun f hf => by
        have hcomp : compU u f = S := (Finset.mem_filter.mp hf).2
        simp [hcomp, hv]
  rw [hcongr]
  by_cases hv : v ∈ S
  · by_cases hu : u ∈ S
    · simp only [hv, hu, and_self, ↓reduceIte]
      exact sum_fiber_compU_eq a u S hu
    · have hzero : ∀ f : Vertex n → Vertex n, compU u f ≠ S := fun f hf =>
        hu (hf ▸ mem_compU_self u f)
      simp [hv, hu, hzero]
  · simp [hv]

end MainParts

end OMA.Mo138371

theorem OMA.solution : type_of% @OMA.S_mo_138371.main := by
  classical
  refine ⟨OMA.Mo138371.part1, fun n a ha0 ha1 => ?_⟩
  refine ⟨OMA.Mo138371.part2 n a ha0 ha1, fun P => ?_, fun u v => ?_⟩
  · convert OMA.Mo138371.part3 n a P
  · convert OMA.Mo138371.part4 n a u v
