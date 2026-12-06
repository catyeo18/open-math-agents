import OMAStatements.S_mo_364810
import Mathlib

/-!
The accepted three-site selection rule for MathOverflow 312603 is by @zarnab222-dev.
Source: https://github.com/lefttosolve2/open-math-agents/pull/7366
The interval interface comes from @LDJAI's formalization of that problem.
Canonical proof blob: 6be6b278663c998cf4abc20a5455a245bf15f4d2.
The local statement interface and the rule below reproduce that construction before the
conversion to the other report type and the padding argument for MathOverflow 364810.
-/

namespace Prior312603

open Set MeasureTheory

/-- Nonempty finite unions of nondegenerate closed subintervals of the unit interval. -/
inductive Piece : Set ℝ → Prop
  | interval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : Piece (Icc a b)
  | union {s t : Set ℝ} : Piece s → Piece t → Piece (s ∪ t)

abbrev Report := {s : Set ℝ // Piece s}

/-- The public allocation is proper, gives each person positive approved length,
and makes truthful reporting a weakly dominant strategy for each person. -/
abbrev RuleExists : Prop :=
    ∃ F : Report → Report → Report, ∀ A B : Report,
      (F A B).1 ≠ Icc 0 1 ∧
      0 < volume (A.1 ∩ (F A B).1) ∧ 0 < volume (B.1 ∩ (F A B).1) ∧
      ∀ X : Report, volume (A.1 ∩ (F X B).1) ≤ volume (A.1 ∩ (F A B).1) ∧
        volume (B.1 ∩ (F A X).1) ≤ volume (B.1 ∩ (F A B).1)

end Prior312603


open Set MeasureTheory Filter
open scoped ENNReal
namespace ThreeSites
open Prior312603

abbrev M := Bool × Bool × Bool

def num (p : M) := p.1.toNat + 2 * p.2.1.toNat + 4 * p.2.2.toNat

def win (p q : M) : M :=
  let a := num p
  let b := num q
  if a = 4 ∨ a = 5 then
    if b = 2 ∨ b = 6 then (false,true,true) else (true,false,true)
  else if a = 2 ∨ a = 6 then
    if b = 4 ∨ b = 5 ∨ b = 6 ∨ (a = 6 ∧ b = 2) then (false,true,true)
    else (true,true,false)
  else if b = 4 ∨ b = 5 then (true,false,true) else (true,true,false)

def count (p : M) := p.1.toNat + p.2.1.toNat + p.2.2.toNat
def both (p q : M) : M := (p.1 && q.1, p.2.1 && q.2.1, p.2.2 && q.2.2)
def score (p q : M) := count (both p q)

lemma finite_rules : ∀ a b x : M,
    count (win a b) = 2 ∧ count a ≤ score a (win a b) + score a (win a b) ∧
    count b ≤ score b (win a b) + score b (win a b) ∧
    score a (win x b) ≤ score a (win a b) ∧ score b (win a x) ≤ score b (win a b) := by
  decide

inductive Step {α : Type} : (ℝ → α) → Prop
  | const (v : α) : Step (fun _ => v)
  | cut (k : ℝ) {f g : ℝ → α} : Step f → Step g →
      Step (fun x => if x ≤ k then f x else g x)

lemma Step.map {α β : Type} (u : α → β) {f : ℝ → α} (hf : Step f) :
    Step (fun x => u (f x)) := by
  induction hf with
  | const v => exact .const _
  | cut k hf hg il ir =>
    convert Step.cut k il ir using 1
    funext x
    by_cases hx : x ≤ k <;> simp [hx]

lemma Step.map₂ {α β γ : Type} (u : α → β → γ) {f : ℝ → α} {g : ℝ → β}
    (hf : Step f) (hg : Step g) : Step (fun x => u (f x) (g x)) := by
  induction hf with
  | const v => exact hg.map (u v)
  | cut k hf hr il ir =>
    convert Step.cut k il ir using 1
    funext x
    by_cases hx : x ≤ k <;> simp [hx]

lemma Step.shift {α : Type} {f : ℝ → α} (hf : Step f) (d : ℝ) :
    Step (fun x => f (x+d)) := by
  induction hf with
  | const v => exact .const _
  | cut k hf hg il ir =>
    convert Step.cut (k-d) il ir using 1
    funext x
    simp only [le_sub_iff_add_le]

lemma Step.meas {α : Type} [MeasurableSpace α] {f : ℝ → α} (hf : Step f) : Measurable f := by
  induction hf with
  | const v => exact measurable_const
  | cut k hf hg il ir => exact Measurable.ite measurableSet_Iic il ir

def supp (f : ℝ → Bool) : Set ℝ := {x | f x = true}

lemma input {s : Set ℝ} (hs : Piece s) :
    ∃ f : ℝ → Bool, Step f ∧ supp f =ᵐ[volume] s := by
  induction hs with
  | @interval a b ha hab hb =>
    refine ⟨fun x => if x ≤ a then false else if x ≤ b then true else false,
      .cut a (.const _) (.cut b (.const _) (.const _)), ?_⟩
    have h : supp (fun x => if x ≤ a then false else if x ≤ b then true else false) = Ioc a b := by
      ext x
      simp [supp, mem_Ioc, not_le]
    rw [h]
    exact Ioc_ae_eq_Icc
  | union hs ht is it =>
    obtain ⟨f,hf,ef⟩ := is
    obtain ⟨g,hg,eg⟩ := it
    refine ⟨_,hf.map₂ (· || ·) hg, ?_⟩
    simpa [supp, Set.union_def] using ef.union eg

lemma bounds {s : Set ℝ} (hs : Piece s) : s ⊆ Icc 0 1 := by
  induction hs with
  | interval ha hab hb => exact Icc_subset_Icc ha hb
  | union hs ht il ir => exact union_subset il ir

lemma positive {s : Set ℝ} (hs : Piece s) : 0 < volume s := by
  induction hs with
  | interval ha hab hb => simpa [Real.volume_Icc] using ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  | union hs ht il ir => exact il.trans_le (measure_mono subset_union_left)

def Realized (s : Set ℝ) := ∃ t : Set ℝ, (t = ∅ ∨ Piece t) ∧ s =ᵐ[volume] t

lemma realized_union {s t : Set ℝ} (hs : Realized s) (ht : Realized t) : Realized (s ∪ t) := by
  obtain ⟨u,hu,eu⟩ := hs
  obtain ⟨v,hv,ev⟩ := ht
  refine ⟨u ∪ v, ?_, eu.union ev⟩
  rcases hu with rfl | hu
  · simpa using hv
  rcases hv with rfl | hv
  · simpa using Or.inr hu
  exact Or.inr (.union hu hv)

lemma realize {f : ℝ → Bool} (hf : Step f) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : Realized (Ioc a b ∩ supp f) := by
  induction hf generalizing a b with
  | const v =>
    cases v
    · refine ⟨∅, Or.inl rfl, ?_⟩
      simp [supp]
    · refine ⟨Icc a b, Or.inr (.interval ha hab hb), ?_⟩
      simpa [supp] using (Ioc_ae_eq_Icc (a := a) (b := b) (μ := volume))
  | @cut k f g hf hg il ir =>
    by_cases hka : k ≤ a
    · convert ir ha hab hb using 1
      ext x
      simp only [mem_inter_iff, mem_Ioc, supp, mem_ofPred_eq]
      by_cases hx : a < x ∧ x ≤ b
      · simp [hx, not_le.mpr (lt_of_le_of_lt hka hx.1)]
      · simp [hx]
    by_cases hbk : b ≤ k
    · convert il ha hab hb using 1
      ext x
      simp only [mem_inter_iff, mem_Ioc, supp, mem_ofPred_eq]
      by_cases hx : a < x ∧ x ≤ b
      · simp [hx, hx.2.trans hbk]
      · simp [hx]
    have hak : a < k := lt_of_not_ge hka
    have hkb : k < b := lt_of_not_ge hbk
    convert realized_union (il ha hak (hkb.le.trans hb)) (ir (ha.trans hak.le) hkb hb) using 1
    ext x
    simp only [mem_union, mem_inter_iff, mem_Ioc, supp, mem_ofPred_eq]
    split <;> grind

noncomputable def model (A : Report) := (input A.2).choose
lemma model_step (A : Report) : Step (model A) := (input A.2).choose_spec.1
lemma model_ae (A : Report) : supp (model A) =ᵐ[volume] A.1 := (input A.2).choose_spec.2

noncomputable abbrev h : ℝ := 1/3
noncomputable def mask (f : ℝ → Bool) (x : ℝ) : M := (f x, f (x+h), f (x+2*h))
lemma mask_step {f : ℝ → Bool} (hf : Step f) : Step (mask f) :=
  hf.map₂ Prod.mk ((hf.shift h).map₂ Prod.mk (hf.shift (2*h)))

noncomputable def tile (v : ℝ → M) (y : ℝ) : Bool :=
  if y ≤ h then (v y).1 else if y ≤ 2*h then (v (y-h)).2.1 else (v (y-2*h)).2.2

lemma tile_step {v : ℝ → M} (hv : Step v) : Step (tile v) := by
  exact .cut h (hv.map Prod.fst) (.cut (2*h)
    (by simpa [sub_eq_add_neg] using (hv.shift (-h)).map (fun p : M => p.2.1))
    (by simpa [sub_eq_add_neg] using (hv.shift (-(2*h))).map (fun p : M => p.2.2)))

lemma tile_mask (v : ℝ → M) {x : ℝ} (hx : x ∈ Ioc 0 h) : mask (tile v) x = v x := by
  obtain ⟨hx0,hx1⟩ := hx
  have h1 : ¬ x+h ≤ h := by linarith
  have h2 : x+h ≤ 2*h := by linarith
  have h3 : ¬ x+2*h ≤ h := by dsimp [h] at *; linarith
  have h4 : ¬ x+2*h ≤ 2*h := by linarith
  simp only [mask, tile, if_pos hx1, if_neg h1, if_pos h2, if_neg h3, if_neg h4,
    add_sub_cancel_right, Prod.mk.eta]

noncomputable def output (f g : ℝ → Bool) := tile (fun x => win (mask f x) (mask g x))
lemma output_step {f g : ℝ → Bool} (hf : Step f) (hg : Step g) : Step (output f g) :=
  tile_step ((mask_step hf).map₂ win (mask_step hg))

def domain := Ioc (0 : ℝ) 1
noncomputable def mass (f : ℝ → Bool) := volume (domain ∩ supp f)
noncomputable def weight (b : Bool) : ℝ≥0∞ := b.toNat

lemma supp_meas {f : ℝ → Bool} (hf : Step f) : MeasurableSet (supp f) :=
  hf.meas (measurableSet_singleton true)

lemma mass_integral {f : ℝ → Bool} (hf : Step f) :
    mass f = ∫⁻ y in domain, weight (f y) := by
  have eqf : (fun y => weight (f y)) = (supp f).indicator (1 : ℝ → ℝ≥0∞) := by
    funext y
    cases hfy : f y <;> simp [indicator, supp, hfy, weight]
  rw [eqf, lintegral_indicator_one (supp_meas hf), Measure.restrict_apply (supp_meas hf)]
  simp [mass, inter_comm]

lemma shift_integral (u : ℝ → ℝ≥0∞) (d : ℝ) :
    (∫⁻ x in Ioc 0 h, u (x+d)) = ∫⁻ y in Ioc d (h+d), u y := by
  have hp := (measurePreserving_add_right (volume : Measure ℝ) d).restrict_preimage_emb
    (measurableEmbedding_addRight d) (Ioc d (h+d))
  have he : (fun x : ℝ => x+d) ⁻¹' Ioc d (h+d) = Ioc 0 h := by
    ext x
    simp
  rw [he] at hp
  exact hp.lintegral_comp_emb (measurableEmbedding_addRight d) u

lemma add_split (u : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∫⁻ y in Ioc a c, u y) = (∫⁻ y in Ioc a b, u y) + ∫⁻ y in Ioc b c, u y := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

lemma fiber {f : ℝ → Bool} (hf : Step f) :
    mass f = ∫⁻ x in Ioc 0 h, (count (mask f x) : ℝ≥0∞) := by
  let u := fun y => weight (f y)
  have hL : Measurable u := (hf.map weight).meas
  have hM : Measurable (fun x => u (x+h)) := ((hf.shift h).map weight).meas
  have hcount (x : ℝ) : (count (mask f x) : ℝ≥0∞) = u x + u (x+h) + u (x+2*h) := by
    simp [u,weight,count,mask]
  simp_rw [hcount]
  have hu12 : Measurable (fun x => u x + u (x+h)) := hL.add hM
  rw [lintegral_add_left hu12 (fun x => u (x+2*h)), lintegral_add_left hL (fun x => u (x+h)),
    shift_integral u h, shift_integral u (2*h), mass_integral hf]
  change (∫⁻ y in Ioc 0 1, u y) = _
  have he : h+h = 2*h := by ring
  have he' : h+2*h = 1 := by norm_num [h]
  rw [he,he',add_split u (a := 0) (b := 2*h) (c := 1) (by norm_num [h]) (by norm_num [h]),
    add_split u (a := 0) (b := h) (c := 2*h) (by norm_num [h]) (by norm_num [h])]

lemma mass_le {f g : ℝ → Bool} (hf : Step f) (hg : Step g)
    (H : ∀ x ∈ Ioc 0 h, count (mask f x) ≤ count (mask g x)) : mass f ≤ mass g := by
  rw [fiber hf, fiber hg]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h))]
    with x hx
  exact_mod_cast H x hx

lemma mass_le_twice {f g : ℝ → Bool} (hf : Step f) (hg : Step g)
    (H : ∀ x ∈ Ioc 0 h, count (mask f x) ≤ count (mask g x) + count (mask g x)) :
    mass f ≤ mass g + mass g := by
  rw [fiber hf, fiber hg, ← lintegral_add_left ((mask_step hg).map
    (fun p => (count p : ℝ≥0∞))).meas]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h))]
    with x hx
  exact_mod_cast H x hx

lemma fixed_mass {f g : ℝ → Bool} (hf : Step f) (hg : Step g) :
    mass (output f g) = ENNReal.ofReal (2/3) := by
  rw [fiber (output_step hf hg)]
  calc
    _ = ∫⁻ _x in Ioc (0:ℝ) h, (2 : ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h))]
        with x hx
      rw [output, tile_mask _ hx, (finite_rules (mask f x) (mask g x) (mask f x)).1]
      norm_num
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      have he : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [he, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring

def meet (f g : ℝ → Bool) := fun x => f x && g x
lemma meet_step {f g : ℝ → Bool} (hf : Step f) (hg : Step g) : Step (meet f g) :=
  hf.map₂ (· && ·) hg

lemma meet_mask (f g : ℝ → Bool) (x : ℝ) : mask (meet f g) x = both (mask f x) (mask g x) := rfl

lemma utility_mask (f g k : ℝ → Bool) {x : ℝ} (hx : x ∈ Ioc 0 h) :
    count (mask (meet f (output g k)) x) = score (mask f x) (win (mask g x) (mask k x)) := by
  rw [meet_mask,output,tile_mask _ hx]
  rfl

lemma input_mass (A : Report) : mass (model A) = volume A.1 := by
  have he : (domain ∩ supp (model A) : Set ℝ) =ᵐ[volume] (Icc 0 1 ∩ A.1 : Set ℝ) :=
    Ioc_ae_eq_Icc.inter (model_ae A)
  rw [inter_eq_right.mpr (bounds A.2)] at he
  exact measure_congr he

lemma winner_exists (A B : Report) :
    ∃ S : Report, (domain ∩ supp (output (model A) (model B)) : Set ℝ) =ᵐ[volume] S.1 := by
  obtain ⟨s,hs,he⟩ := realize (output_step (model_step A) (model_step B))
    (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  rcases hs with rfl | hs
  · have hh := measure_congr he
    change mass (output (model A) (model B)) = volume (∅ : Set ℝ) at hh
    rw [fixed_mass (model_step A) (model_step B), measure_empty] at hh
    norm_num at hh
  exact ⟨⟨s,hs⟩,he⟩

noncomputable def F (A B : Report) : Report := (winner_exists A B).choose
lemma winner_ae (A B : Report) :
    (domain ∩ supp (output (model A) (model B)) : Set ℝ) =ᵐ[volume] (F A B).1 :=
  (winner_exists A B).choose_spec

lemma utility (A B C : Report) :
    volume (A.1 ∩ (F B C).1) = mass (meet (model A) (output (model B) (model C))) := by
  have H := measure_congr ((model_ae A).inter (winner_ae B C))
  rw [← H]
  unfold mass
  congr 1
  ext x
  simp [supp,meet,and_left_comm]

end ThreeSites

open ThreeSites Prior312603

private theorem prior_rule : Prior312603.RuleExists := by
  refine ⟨F, fun A B => ⟨?_, ?_, ?_, fun X => ⟨?_, ?_⟩⟩⟩
  · intro hw
    have he := measure_congr (winner_ae A B)
    change mass (output (model A) (model B)) = _ at he
    rw [fixed_mass (model_step A) (model_step B), hw, Real.volume_Icc] at he
    norm_num at he
  · rw [utility]
    apply lt_of_not_ge
    intro hn
    have hz := le_zero_iff.mp hn
    have H := mass_le_twice (model_step A) (meet_step (model_step A)
      (output_step (model_step A) (model_step B))) (fun x hx => by
        rw [utility_mask _ _ _ hx]
        exact (finite_rules _ _ (mask (model A) x)).2.1)
    rw [input_mass, hz, add_zero] at H
    exact (positive A.2).not_ge H
  · rw [utility]
    apply lt_of_not_ge
    intro hn
    have hz := le_zero_iff.mp hn
    have H := mass_le_twice (model_step B) (meet_step (model_step B)
      (output_step (model_step A) (model_step B))) (fun x hx => by
        rw [utility_mask _ _ _ hx]
        exact (finite_rules _ _ (mask (model A) x)).2.2.1)
    rw [input_mass, hz, add_zero] at H
    exact (positive B.2).not_ge H
  · rw [utility,utility]
    apply mass_le (meet_step (model_step A) (output_step (model_step X) (model_step B)))
      (meet_step (model_step A) (output_step (model_step A) (model_step B)))
    intro x hx
    rw [utility_mask _ _ _ hx,utility_mask _ _ _ hx]
    exact (finite_rules _ _ _).2.2.2.1
  · rw [utility,utility]
    apply mass_le (meet_step (model_step B) (output_step (model_step A) (model_step X)))
      (meet_step (model_step B) (output_step (model_step A) (model_step B)))
    intro x hx
    rw [utility_mask _ _ _ hx,utility_mask _ _ _ hx]
    exact (finite_rules _ _ _).2.2.2.2


namespace LocalCakeSharing

open Set MeasureTheory OMA.S_mo_364810
open scoped ENNReal

private theorem admissible_closed (A : U) : IsClosed A.val := by
  obtain ⟨_, _, n, a, b, _, hA⟩ := A.property
  rw [hA]
  exact isClosed_iUnion_of_finite fun _ => isClosed_Icc

private def whole : U := ⟨Icc 0 1, by
  refine ⟨⟨0, by norm_num⟩, Subset.rfl, 1, fun _ => 0, fun _ => 1, fun _ => zero_lt_one, ?_⟩
  ext x
  simp⟩

end LocalCakeSharing

namespace LocalCakeSharing

open Set MeasureTheory OMA.S_mo_364810
open scoped ENNReal
noncomputable section

/-- A finite union of nondegenerate closed intervals, with the empty union allowed. -/
private def IntervalUnion (S : Set ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a b : ι → ℝ),
    (∀ i, a i < b i) ∧ S = ⋃ i, Icc (a i) (b i)

private theorem intervalUnion_admissible (A : U) : IntervalUnion A.val := by
  obtain ⟨_, _, n, a, b, hab, hA⟩ := A.property
  exact ⟨Fin n, inferInstance, a, b, hab, hA⟩

private theorem admissible_of_intervalUnion {S : Set ℝ} (hS : IntervalUnion S)
    (hn : S.Nonempty) (hsub : S ⊆ Icc 0 1) : IsAdmissible S := by
  classical
  obtain ⟨ι, _, a, b, hlt, hS⟩ := hS
  let localFintype : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨hn, hsub, Fintype.card ι, a ∘ e.symm, b ∘ e.symm, fun i => hlt (e.symm i), ?_⟩
  rw [hS]
  ext x
  simp only [mem_iUnion, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa only [Equiv.symm_apply_apply] using hi⟩,
    fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩

private def clip (S : Set ℝ) (l r : ℝ) : Set ℝ := closure (S ∩ Ioo l r)

private theorem clip_Icc {a b l r : ℝ} (hab : a < b) :
    clip (Icc a b) l r =
      if max a l < min b r then Icc (max a l) (min b r) else ∅ := by
  by_cases h : max a l < min b r
  · rw [if_pos h]
    apply Subset.antisymm
    · apply closure_minimal _ isClosed_Icc
      rintro x ⟨h₁, h₂⟩
      exact ⟨max_le h₁.1 h₂.1.le, le_min h₁.2 h₂.2.le⟩
    · rw [clip, ← closure_Ioo h.ne]
      apply closure_mono
      intro x hx
      exact ⟨⟨(le_max_left a l).trans hx.1.le, hx.2.le.trans (min_le_left b r)⟩,
        ⟨(le_max_right a l).trans_lt hx.1, hx.2.trans_le (min_le_right b r)⟩⟩
  · rw [if_neg h, clip]
    have hEmpty : Icc a b ∩ Ioo l r = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x ⟨h₁, h₂⟩ => h ?_
      exact max_lt (lt_min hab (h₁.1.trans_lt h₂.2))
        (lt_min (h₂.1.trans_le h₁.2) (h₂.1.trans h₂.2))
    rw [hEmpty, closure_empty]

private theorem clip_intervalUnion {S : Set ℝ} (hS : IntervalUnion S) (l r : ℝ) :
    IntervalUnion (clip S l r) := by
  classical
  obtain ⟨ι, _, a, b, hab, hS⟩ := hS
  let J := {i : ι // max (a i) l < min (b i) r}
  refine ⟨J, inferInstance, fun i => max (a i.val) l,
    fun i => min (b i.val) r, fun i => i.property, ?_⟩
  rw [hS, clip, iUnion_inter, closure_iUnion_of_finite]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    change x ∈ clip (Icc (a i) (b i)) l r at hi
    by_cases h : max (a i) l < min (b i) r
    · exact ⟨⟨i, h⟩, by simpa only [clip_Icc (hab i), if_pos h] using hi⟩
    · simp [clip_Icc (hab i), h] at hi
  · rintro ⟨i, hi⟩
    refine ⟨i.val, ?_⟩
    change x ∈ clip (Icc (a i.val) (b i.val)) l r
    simpa only [clip_Icc (hab i.val), if_pos i.property] using hi

private theorem intervalUnion_Icc {a b : ℝ} (h : a < b) : IntervalUnion (Icc a b) := by
  refine ⟨Unit, inferInstance, fun _ => a, fun _ => b, fun _ => h, ?_⟩
  ext x
  simp only [mem_iUnion]
  exact ⟨fun hx => ⟨(), hx⟩, fun ⟨_, hx⟩ => hx⟩

private theorem intervalUnion_union {S T : Set ℝ} (hS : IntervalUnion S) (hT : IntervalUnion T) :
    IntervalUnion (S ∪ T) := by
  obtain ⟨ι, _, a, b, hab, hs⟩ := hS
  obtain ⟨κ, _, c, d, hcd, ht⟩ := hT
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d,
    fun i => Sum.rec hab hcd i, ?_⟩
  rw [hs, ht]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr j, hj⟩
  · rintro ⟨i | j, h⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨j, h⟩

private theorem intervalUnion_image {S : Set ℝ} (hS : IntervalUnion S) (e : ℝ ≃o ℝ) :
    IntervalUnion (e '' S) := by
  obtain ⟨ι, _, a, b, hab, hs⟩ := hS
  refine ⟨ι, ‹Finite ι›, fun i => e (a i), fun i => e (b i), fun i => e.strictMono (hab i), ?_⟩
  rw [hs, image_iUnion]
  exact iUnion_congr fun i => e.image_Icc (a i) (b i)

private abbrev mid : ℝ := 1 / 2

private def leftPart (A : U) : Set ℝ := clip A.val 0 mid

private def rightPart (A : U) : Set ℝ := clip A.val mid 1

private theorem clip_subset {A : U} (l r : ℝ) : clip A.val l r ⊆ A.val :=
  closure_minimal inter_subset_left (admissible_closed A)

private theorem clip_subset_Icc (S : Set ℝ) (l r : ℝ) : clip S l r ⊆ Icc l r :=
  closure_minimal (inter_subset_right.trans Ioo_subset_Icc_self) isClosed_Icc

private theorem ae_ne_point (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  rw [ae_iff]
  simpa only [not_ne_iff, ofPred_eq_eq_singleton] using measure_singleton (μ := volume) c

private theorem ae_parts (A : U) : (leftPart A ∪ rightPart A : Set ℝ) =ᵐ[volume] A.val := by
  filter_upwards [ae_ne_point 0, ae_ne_point mid, ae_ne_point 1] with x h₀ hm h₁
  apply propext
  constructor
  · rintro (hx | hx)
    · exact clip_subset 0 mid hx
    · exact clip_subset mid 1 hx
  · intro hx
    have h := A.property.2.1 hx
    rcases lt_or_gt_of_ne hm with hl | hr
    · exact Or.inl (subset_closure ⟨hx, (lt_of_le_of_ne h.1 h₀.symm), hl⟩)
    · exact Or.inr (subset_closure ⟨hx, hr, lt_of_le_of_ne h.2 h₁⟩)

private theorem admissible_volume_pos (A : U) : 0 < volume A.val := by
  obtain ⟨⟨x, hx⟩, _, n, a, b, hab, hA⟩ := A.property
  rw [hA] at hx
  obtain ⟨i, _⟩ := mem_iUnion.mp hx
  have h : 0 < volume (Icc (a i) (b i)) := by simp [Real.volume_Icc, sub_pos.mpr (hab i)]
  apply h.trans_le (measure_mono ?_)
  rw [hA]
  exact subset_iUnion (fun j => Icc (a j) (b j)) i

private theorem left_nonempty_if_right_empty (A : U) (hR : rightPart A = ∅) : (leftPart A).Nonempty := by
  by_contra hL
  have hL' := Set.not_nonempty_iff_eq_empty.mp hL
  have h := measure_congr (ae_parts A)
  exact (admissible_volume_pos A).ne' (by simpa [hL', hR] using h.symm)

private def stretch : ℝ ≃o ℝ where
  toFun x := (x + 1) / 2
  invFun x := 2 * x - 1
  left_inv x := by dsimp; ring
  right_inv x := by dsimp; ring
  map_rel_iff' := by intro x y; change (x + 1) / 2 ≤ (y + 1) / 2 ↔ x ≤ y; constructor <;> intro h <;> linarith

private theorem stretch_unit : stretch '' Icc 0 1 = Icc mid 1 := by
  rw [stretch.image_Icc]
  congr 1 <;> norm_num [stretch]

private theorem volume_stretch {S : Set ℝ} (hS : MeasurableSet S) :
    volume (stretch '' S) = ENNReal.ofReal (1 / 2) * volume S := by
  have hs : stretch '' S = ((2 : ℝ) * ·) ⁻¹' ((· + (-1 : ℝ)) ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 2 * ((x + 1) / 2) + (-1) ∈ S
      rwa [show 2 * ((x + 1) / 2) + (-1) = x by ring]
    · intro hy
      change 2 * y + (-1) ∈ S at hy
      refine ⟨2 * y + (-1), hy, ?_⟩
      change (2 * y + (-1) + 1) / 2 = y
      ring
  rw [hs, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0)]
  rw [(measurePreserving_add_right (volume : Measure ℝ) (-1)).measure_preimage hS.nullMeasurableSet]
  norm_num

end
end LocalCakeSharing

namespace LocalCakeSharing

open Set MeasureTheory OMA.S_mo_364810
open scoped ENNReal
noncomputable section

private theorem intervalUnion_closed {S : Set ℝ} (hS : IntervalUnion S) : IsClosed S := by
  obtain ⟨ι, _, a, b, _, hS⟩ := hS
  rw [hS]
  exact isClosed_iUnion_of_finite fun _ => isClosed_Icc

private def leftOut (A B : U) : Set ℝ := by
  classical
  exact if A = B then Icc 0 mid else leftPart A ∪ leftPart B

private theorem leftOut_subset (A B : U) : leftOut A B ⊆ Icc 0 mid := by
  classical
  by_cases h : A = B
  · simp [leftOut, h]
  · simpa only [leftOut, leftPart, if_neg h] using union_subset
      (clip_subset_Icc A.val 0 mid) (clip_subset_Icc B.val 0 mid)

private theorem leftParts_subset (A B : U) :
    leftPart A ⊆ leftOut A B ∧ leftPart B ⊆ leftOut A B := by
  classical
  by_cases h : A = B
  · simpa only [leftOut, leftPart, if_pos h] using And.intro
      (clip_subset_Icc A.val 0 mid) (clip_subset_Icc B.val 0 mid)
  · simp [leftOut, h]

private theorem leftOut_intervals (A B : U) : IntervalUnion (leftOut A B) := by
  classical
  by_cases h : A = B
  · simpa only [leftOut, if_pos h] using intervalUnion_Icc (show (0 : ℝ) < mid by norm_num)
  · simpa only [leftOut, leftPart, if_neg h] using intervalUnion_union
      (clip_intervalUnion (intervalUnion_admissible A) 0 mid)
      (clip_intervalUnion (intervalUnion_admissible B) 0 mid)

private def rightReport (A : U) : U := by
  classical
  by_cases h : (rightPart A).Nonempty
  · refine ⟨stretch.symm '' rightPart A, admissible_of_intervalUnion
      (intervalUnion_image (clip_intervalUnion (intervalUnion_admissible A) mid 1) stretch.symm)
      (h.image _) ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have h' := clip_subset_Icc A.val mid 1 hx
    rw [← stretch_unit] at h'
    rcases h' with ⟨z, hz, rfl⟩
    simpa only [OrderIso.symm_apply_apply] using hz
  · exact whole

private theorem rightReport_recovers (A : U) (h : (rightPart A).Nonempty) :
    stretch '' (rightReport A).val = rightPart A := by
  classical
  simp [rightReport, h, image_image]

private def smallerOut (f : U × U → U) (A B : U) : U :=
  f (rightReport A, rightReport B)

private def rightOut (f : U × U → U) (A B : U) : Set ℝ :=
  stretch '' (smallerOut f A B).val

private theorem rightOut_subset (f : U × U → U) (A B : U) :
    rightOut f A B ⊆ Icc mid 1 := by
  rw [← stretch_unit]
  exact image_mono (smallerOut f A B).property.2.1

private theorem rightOut_intervals (f : U × U → U) (A B : U) :
    IntervalUnion (rightOut f A B) :=
  intervalUnion_image (intervalUnion_admissible (smallerOut f A B)) stretch

private def padded (f : U × U → U) (p : U × U) : U :=
  ⟨leftOut p.1 p.2 ∪ rightOut f p.1 p.2, admissible_of_intervalUnion
      (intervalUnion_union (leftOut_intervals p.1 p.2) (rightOut_intervals f p.1 p.2))
      (((smallerOut f p.1 p.2).property.1.image stretch).mono subset_union_right)
      (union_subset
        ((leftOut_subset p.1 p.2).trans (Icc_subset_Icc le_rfl (by norm_num)))
        ((rightOut_subset f p.1 p.2).trans (Icc_subset_Icc (by norm_num) le_rfl)))⟩

private theorem padded_proper (f : U × U → U) (hf : Good f) (A B : U) :
    (padded f (A, B)).val ≠ Icc 0 1 := by
  intro heq
  let C := smallerOut f A B
  have hsub : Ioo (0 : ℝ) 1 ⊆ C.val := by
    intro x hx
    have hy : stretch x ∈ Icc (0 : ℝ) 1 := by
      change 0 ≤ (x + 1) / 2 ∧ (x + 1) / 2 ≤ 1
      constructor <;> linarith [hx.1, hx.2]
    rw [← heq] at hy
    change stretch x ∈ leftOut A B ∪ rightOut f A B at hy
    rcases hy with hy | ⟨y, hy, he⟩
    · have h' := (leftOut_subset A B hy).2
      change (x + 1) / 2 ≤ mid at h'
      linarith [hx.1]
    · rwa [stretch.injective he] at hy
  have hfull := closure_minimal hsub (admissible_closed C)
  rw [closure_Ioo zero_ne_one] at hfull
  exact (hf (rightReport A) (rightReport B)).1
    (Subset.antisymm C.property.2.1 hfull)

private theorem padded_intersects (f : U × U → U) (hf : Good f) (A B : U) :
    ((padded f (A, B)).val ∩ A.val).Nonempty ∧ ((padded f (A, B)).val ∩ B.val).Nonempty := by
  have advance (X : U) (hl : leftPart X ⊆ leftOut A B)
      (hr : ((smallerOut f A B).val ∩ (rightReport X).val).Nonempty) :
      ((padded f (A, B)).val ∩ X.val).Nonempty := by
    by_cases h : (rightPart X).Nonempty
    · obtain ⟨x, hx, hxX⟩ := hr
      refine ⟨stretch x, Or.inr ⟨x, hx, rfl⟩, clip_subset mid 1 ?_⟩
      change stretch x ∈ rightPart X
      rw [← rightReport_recovers X h]
      exact ⟨x, hxX, rfl⟩
    · obtain ⟨x, hx⟩ := left_nonempty_if_right_empty X (Set.not_nonempty_iff_eq_empty.mp h)
      exact ⟨x, Or.inl (hl hx), clip_subset 0 mid hx⟩
  exact ⟨advance A (leftParts_subset A B).1 (hf (rightReport A) (rightReport B)).2.1,
    advance B (leftParts_subset A B).2 (hf (rightReport A) (rightReport B)).2.2.1⟩

end
end LocalCakeSharing

namespace LocalCakeSharing

open Set MeasureTheory OMA.S_mo_364810
open scoped ENNReal
noncomputable section

private theorem split_volume {S T : Set ℝ} (hS : S ⊆ Icc 0 mid) (hT : T ⊆ Icc mid 1)
    (ht : MeasurableSet T) (A : U) :
    volume ((S ∪ T) ∩ A.val) = volume (S ∩ leftPart A) + volume (T ∩ rightPart A) := by
  have hsplit : ((S ∪ T) ∩ A.val : Set ℝ) =ᵐ[volume]
      ((S ∩ leftPart A) ∪ (T ∩ rightPart A) : Set ℝ) := by
    filter_upwards [ae_ne_point 0, ae_ne_point mid, ae_ne_point 1] with x h₀ hm h₁
    apply propext
    constructor
    · rintro ⟨hxS | hxT, hxA⟩
      · have hx := hS hxS
        exact Or.inl ⟨hxS, subset_closure ⟨hxA,
          lt_of_le_of_ne hx.1 h₀.symm, lt_of_le_of_ne hx.2 hm⟩⟩
      · have hx := hT hxT
        exact Or.inr ⟨hxT, subset_closure ⟨hxA,
          lt_of_le_of_ne hx.1 hm.symm, lt_of_le_of_ne hx.2 h₁⟩⟩
    · rintro (⟨hxS, hxL⟩ | ⟨hxT, hxR⟩)
      · exact ⟨Or.inl hxS, clip_subset 0 mid hxL⟩
      · exact ⟨Or.inr hxT, clip_subset mid 1 hxR⟩
  have hd : AEDisjoint volume (S ∩ leftPart A) (T ∩ rightPart A) := by
    apply measure_mono_null _ (measure_singleton (μ := volume) mid)
    rintro x ⟨⟨hxS, _⟩, ⟨hxT, _⟩⟩
    exact mem_singleton_iff.mpr (le_antisymm (hS hxS).2 (hT hxT).1)
  rw [measure_congr hsplit]
  exact measure_union₀ (ht.inter isClosed_closure.measurableSet).nullMeasurableSet hd

private theorem padded_volume (f : U × U → U) (A B X : U) :
    volume ((padded f (A, B)).val ∩ X.val) =
      volume (leftOut A B ∩ leftPart X) + volume (rightOut f A B ∩ rightPart X) :=
  split_volume (leftOut_subset A B) (rightOut_subset f A B)
    (intervalUnion_closed (rightOut_intervals f A B)).measurableSet X

private theorem right_volume (f : U × U → U) (A B X : U) (hX : (rightPart X).Nonempty) :
    volume (rightOut f A B ∩ rightPart X) = ENNReal.ofReal (1 / 2) *
      volume ((smallerOut f A B).val ∩ (rightReport X).val) := by
  rw [← rightReport_recovers X hX, rightOut, ← Set.image_inter stretch.injective, volume_stretch]
  exact ((admissible_closed (smallerOut f A B)).inter (admissible_closed (rightReport X))).measurableSet

private theorem padded_good (f : U × U → U) (hf : Good f) : Good (padded f) := by
  intro A B
  refine ⟨padded_proper f hf A B, (padded_intersects f hf A B).1,
    (padded_intersects f hf A B).2, ?_, ?_⟩
  · intro X
    rw [padded_volume, padded_volume]
    apply add_le_add
    · rw [inter_eq_right.mpr (leftParts_subset A B).1]
      exact measure_mono inter_subset_right
    · by_cases h : (rightPart A).Nonempty
      · rw [right_volume _ _ _ _ h, right_volume _ _ _ _ h]
        exact mul_le_mul_right ((hf (rightReport A) (rightReport B)).2.2.2.1 (rightReport X)) _
      · simp [Set.not_nonempty_iff_eq_empty.mp h]
  · intro X
    rw [padded_volume, padded_volume]
    apply add_le_add
    · rw [inter_eq_right.mpr (leftParts_subset A B).2]
      exact measure_mono inter_subset_right
    · by_cases h : (rightPart B).Nonempty
      · rw [right_volume _ _ _ _ h, right_volume _ _ _ _ h]
        exact mul_le_mul_right ((hf (rightReport A) (rightReport B)).2.2.2.2 (rightReport X)) _
      · simp [Set.not_nonempty_iff_eq_empty.mp h]

private def boxed (l r : ℝ) (hlt : l < r) (hl : 0 ≤ l) (hr : r ≤ 1) : U :=
  ⟨Icc l r, admissible_of_intervalUnion (intervalUnion_Icc hlt)
    ⟨l, ⟨le_rfl, hlt.le⟩⟩ (Icc_subset_Icc hl hr)⟩

private theorem exists_nondiagonal_outcome (f : U × U → U) :
    ∃ C ∈ range (padded f), padded f (C, C) ≠ C := by
  classical
  let A := boxed 0 (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  let B := boxed (1 / 4) (3 / 8) (by norm_num) (by norm_num) (by norm_num)
  let C := padded f (A, B)
  have hne : A ≠ B := by
    intro h
    have hx : (0 : ℝ) ∈ A.val := by change (0 : ℝ) ∈ Icc 0 (1 / 8); norm_num
    rw [h] at hx
    change (0 : ℝ) ∈ Icc (1 / 4) (3 / 8) at hx
    norm_num at hx
  have hout : (7 / 16 : ℝ) ∉ C.val := by
    change (7 / 16 : ℝ) ∉ leftOut A B ∪ rightOut f A B
    rw [leftOut, if_neg hne]
    rintro ((h | h) | h)
    · have h' := clip_subset 0 mid h
      change (7 / 16 : ℝ) ∈ Icc 0 (1 / 8) at h'
      norm_num at h'
    · have h' := clip_subset 0 mid h
      change (7 / 16 : ℝ) ∈ Icc (1 / 4) (3 / 8) at h'
      norm_num at h'
    · have h' := rightOut_subset f A B h
      norm_num at h'
  refine ⟨C, ⟨(A, B), rfl⟩, fun he => hout ?_⟩
  rw [← he]
  change (7 / 16 : ℝ) ∈ leftOut C C ∪ rightOut f C C
  apply Or.inl
  rw [leftOut, if_pos rfl]
  norm_num

/-- The image conjecture holds exactly when no rule satisfying `Good` exists. -/
theorem image_conjecture_iff_no_rule : (type_of% @OMA.S_mo_364810.main) ↔
    ¬ (∃ f : U × U → U, Good f) := by
  constructor
  · rintro h ⟨f, hf⟩
    obtain ⟨C, hC, hne⟩ := exists_nondiagonal_outcome f
    apply hne
    rwa [h (padded f) (padded_good f hf)] at hC
  · intro h f hf
    exact (h ⟨f, hf⟩).elim

end
end LocalCakeSharing

namespace LocalCakeSharing

open Set MeasureTheory OMA.S_mo_364810 Prior312603

private theorem from_piece {S : Set ℝ} (h : Piece S) : IsAdmissible S := by
  induction h with
  | @interval a b ha hab hb => exact (boxed a b hab ha hb).property
  | @union S T hS hT ihS ihT =>
    exact admissible_of_intervalUnion
      (intervalUnion_union (intervalUnion_admissible ⟨S, ihS⟩) (intervalUnion_admissible ⟨T, ihT⟩))
      (ihS.1.mono subset_union_left) (union_subset ihS.2.1 ihT.2.1)

private theorem to_piece (A : U) : Piece A.val := by
  classical
  obtain ⟨hne, hsub, n, a, b, hab, hA⟩ := A.property
  have hp (i : Fin n) : Piece (Icc (a i) (b i)) := by
    have hi : Icc (a i) (b i) ⊆ A.val := by
      rw [hA]
      exact subset_iUnion (fun j => Icc (a j) (b j)) i
    exact .interval (hsub (hi ⟨le_rfl, (hab i).le⟩)).1 (hab i)
      (hsub (hi ⟨(hab i).le, le_rfl⟩)).2
  have pieces (s : Finset (Fin n)) :
      (⋃ i ∈ s, Icc (a i) (b i)) = ∅ ∨ Piece (⋃ i ∈ s, Icc (a i) (b i)) := by
    induction s using Finset.induction_on with
    | empty => exact Or.inl (by simp)
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      rcases ih with hempty | ih
      · rw [hempty, union_empty]
        exact Or.inr (hp i)
      · exact Or.inr (.union (hp i) ih)
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin n)), Icc (a i) (b i)) = A.val := by
    rw [hA]
    simp
  rcases pieces Finset.univ with hempty | hpiece
  · exact (hne.ne_empty (huniv.symm.trans hempty)).elim
  · exact huniv ▸ hpiece

private theorem nonempty_of_positive {S : Set ℝ} (h : 0 < volume S) : S.Nonempty :=
  nonempty_iff_ne_empty.mpr (fun he => by simpa [he] using h)

private theorem exists_good : ∃ f : U × U → U, Good f := by
  obtain ⟨F, hF⟩ := prior_rule
  let report (A : U) : Report := ⟨A.val, to_piece A⟩
  let f (p : U × U) : U :=
    let C := F (report p.1) (report p.2)
    ⟨C.val, from_piece C.property⟩
  refine ⟨f, fun A B => ?_⟩
  obtain ⟨hneq, hfirst, hsecond, hbest⟩ := hF (report A) (report B)
  refine ⟨hneq, nonempty_of_positive ?_, nonempty_of_positive ?_, ?_, ?_⟩
  · simpa only [inter_comm] using hfirst
  · simpa only [inter_comm] using hsecond
  · intro X
    simpa only [inter_comm] using (hbest (report X)).1
  · intro X
    simpa only [inter_comm] using (hbest (report X)).2

theorem disproof_with_prior_rule : ¬ (type_of% @OMA.S_mo_364810.main) :=
  fun h => image_conjecture_iff_no_rule.mp h exists_good

end LocalCakeSharing

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364810.main) :=
  LocalCakeSharing.disproof_with_prior_rule
