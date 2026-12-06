import OMAStatements.S_opg_what_outer_reloids_are_equal_to_inner_ones
open OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones
open Set Filter

namespace OMA.Opg

lemma contact_mono {A B : Type*} (f : Funcoid A B)
    {X U : Set A} {Y V : Set B} (hX : X ⊆ U) (hY : Y ⊆ V)
    (h : f.contact X Y) : f.contact U V := by
  have h₁ : f.contact U Y := by
    rw [← Set.union_eq_right.mpr hX]
    exact (f.union_left X U Y).2 (Or.inl h)
  rw [← Set.union_eq_right.mpr hY]
  exact (f.union_right U Y V).2 (Or.inl h₁)

lemma contact_split {A B : Type*} (f : Funcoid A B)
    {X U : Set A} {Y V : Set B} (h : f.contact X Y) (hn : ¬ f.contact U V) :
    f.contact (X \ U) Y ∨ f.contact X (Y \ V) := by
  have eX : (X \ U) ∪ (X ∩ U) = X := by
    ext x
    simp
  have eY : (Y \ V) ∪ (Y ∩ V) = Y := by
    ext y
    simp
  rw [← eX, f.union_left] at h
  rcases h with h | h
  · exact Or.inl h
  rw [← eY, f.union_right] at h
  rcases h with h | h
  · exact Or.inr (contact_mono f Set.inter_subset_left (Subset.rfl) h)
  exact (hn (contact_mono f Set.inter_subset_right Set.inter_subset_right h)).elim

lemma avoid_rectangles {A B : Type*} (f : Funcoid A B) (s : Finset (Set A × Set B))
    {X : Set A} {Y : Set B} (h : f.contact X Y)
    (hs : ∀ i ∈ s, ¬ f.contact i.1 i.2 ∨ Disjoint (X ×ˢ Y) (i.1 ×ˢ i.2)) :
    ((X ×ˢ Y) \ rectangles s).Nonempty := by
  classical
  induction s using Finset.induction_on generalizing X Y with
  | empty =>
    have hX : X.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
      exact f.empty_left Y h
    have hY : Y.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
      exact f.empty_right X h
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    exact ⟨(x, y), ⟨hx, hy⟩, by simp [rectangles]⟩
  | @insert i s hi ih =>
    have step {U : Set A} {V : Set B} (hU : U ⊆ X) (hV : V ⊆ Y)
        (hc : f.contact U V) (hd : Disjoint (U ×ˢ V) (i.1 ×ˢ i.2)) :
        ((X ×ˢ Y) \ rectangles (insert i s)).Nonempty := by
      have hsub : U ×ˢ V ⊆ X ×ˢ Y := fun _ hp => ⟨hU hp.1, hV hp.2⟩
      obtain ⟨z, hz, hzs⟩ := ih hc (fun j hj => (hs j (Finset.mem_insert_of_mem hj)).imp
        id (Disjoint.mono_left hsub))
      refine ⟨z, ⟨hU hz.1, hV hz.2⟩, ?_⟩
      rintro ⟨j, hj, hjz⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Set.disjoint_left.mp hd hz hjz
      · exact hzs ⟨j, hj, hjz⟩
    rcases hs i (Finset.mem_insert_self i s) with hn | hd
    · rcases contact_split f h hn with hc | hc
      · exact step Set.sdiff_subset Subset.rfl hc
          (Set.disjoint_left.mpr fun _ hp hq => hp.1.2 hq.1)
      · exact step Subset.rfl Set.sdiff_subset hc
          (Set.disjoint_left.mpr fun _ hp hq => hp.2.2 hq.2)
    · exact step Subset.rfl Subset.rfl h hd

lemma compact_rectangles {A B : Type*} (D : Set (A × B)) (P : Set A × Set B → Prop)
    (h : ∀ s : Finset (Set A × Set B), (∀ i ∈ s, P i) → (D \ rectangles s).Nonempty) :
    ∃ w : Ultrafilter (A × B), D ∈ (w : Filter (A × B)) ∧
      ∀ i, P i → (i.1 ×ˢ i.2)ᶜ ∈ (w : Filter (A × B)) := by
  classical
  let F : Filter (A × B) :=
    { sets := {T | ∃ s : Finset (Set A × Set B), (∀ i ∈ s, P i) ∧ D \ rectangles s ⊆ T}
      univ_sets := ⟨∅, by simp, Set.subset_univ _⟩
      sets_of_superset := by
        rintro T U ⟨s, hs, ht⟩ htu
        exact ⟨s, hs, ht.trans htu⟩
      inter_sets := by
        rintro T U ⟨s, hs, ht⟩ ⟨t, ht', hu⟩
        refine ⟨s ∪ t, ?_, ?_⟩
        · intro i hi
          exact (Finset.mem_union.mp hi).elim (hs i) (ht' i)
        · intro z hz
          have aux (v : Finset (Set A × Set B)) (hv : v ⊆ s ∪ t) :
              z ∈ D \ rectangles v := by
            refine ⟨hz.1, ?_⟩
            rintro ⟨i, hi, hiz⟩
            exact hz.2 ⟨i, hv hi, hiz⟩
          exact ⟨ht (aux s Finset.subset_union_left), hu (aux t Finset.subset_union_right)⟩ }
  have hn : (∅ : Set (A × B)) ∉ F := by
    rintro ⟨s, hs, hsub⟩
    obtain ⟨z, hz⟩ := h s hs
    exact hsub hz
  haveI : NeBot F := by
    refine ⟨fun hbot => hn ?_⟩
    rw [hbot]
    simp
  obtain ⟨w, hw⟩ := Ultrafilter.exists_le F
  refine ⟨w, hw ?_, fun i hi => hw ?_⟩
  · exact ⟨∅, by simp, Set.sdiff_subset⟩
  · refine ⟨{i}, fun j hj => ?_, fun z hz hzi => ?_⟩
    · simpa only [Finset.mem_singleton.mp hj] using hi
    · exact hz.2 ⟨i, Finset.mem_singleton_self i, hzi⟩

lemma linked_maps {A B : Type*} (f : Funcoid A B) (w : Ultrafilter (A × B))
    (h : ∀ i : Set A × Set B, ¬ f.contact i.1 i.2 →
      (i.1 ×ˢ i.2)ᶜ ∈ (w : Filter (A × B))) :
    Linked f (w.map Prod.fst) (w.map Prod.snd) := by
  classical
  intro X hx Y hy
  by_contra hn
  have hxy : X ×ˢ Y ∈ (w : Filter (A × B)) := inter_mem hx hy
  exact (Ultrafilter.compl_notMem_iff.mpr hxy) (h (X, Y) hn)

lemma majorizes_of_mem_inner {A B : Type*} (f : Funcoid A B) {R : Set (A × B)}
    (hR : R ∈ inner f) : Majorizes f R := by
  intro X Y hc
  obtain ⟨w, hw, hn⟩ := compact_rectangles (X ×ˢ Y) (fun i => ¬ f.contact i.1 i.2)
    (fun s hs => avoid_rectangles f s hc (fun i hi => Or.inl (hs i hi)))
  have hl := linked_maps f w hn
  have hprod := Filter.mem_iSup.mp hR ⟨(w.map Prod.fst, w.map Prod.snd), hl⟩
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_prod_iff.mp hprod
  have hUV : U ×ˢ V ∈ (w : Filter (A × B)) := inter_mem hU hV
  obtain ⟨z, hz, hz'⟩ := Filter.nonempty_of_mem (inter_mem hw hUV)
  exact ⟨z.1, hz.1, z.2, hz.2, hsub hz'⟩

lemma finite_of_mem_inner {A B : Type*} (f : Funcoid A B) {R : Set (A × B)}
    (hR : R ∈ inner f) :
    ∃ s : Finset (Set A × Set B), rectangles s ⊆ R ∧ Majorizes f (rectangles s) := by
  classical
  by_contra hnone
  let P : Set A × Set B → Prop := fun i =>
    ¬ f.contact i.1 i.2 ∨ i.1 ×ˢ i.2 ⊆ R
  have h (s : Finset (Set A × Set B)) (hs : ∀ i ∈ s, P i) :
      ((Set.univ : Set (A × B)) \ rectangles s).Nonempty := by
    let t := s.filter (fun i => i.1 ×ˢ i.2 ⊆ R)
    have hsub : rectangles t ⊆ R := by
      rintro z ⟨i, hi, hz⟩
      exact (Finset.mem_filter.mp hi).2 hz
    have hbad : ¬ Majorizes f (rectangles t) := fun hm => hnone ⟨t, hsub, hm⟩
    unfold Majorizes at hbad
    push Not at hbad
    obtain ⟨X, Y, hc, hd⟩ := hbad
    obtain ⟨z, _, hz⟩ := avoid_rectangles f s hc (by
      intro i hi
      rcases hs i hi with hn | hr
      · exact Or.inl hn
      · exact Or.inr (Set.disjoint_left.mpr fun p hp hpi =>
          hd p.1 hp.1 p.2 hp.2 ⟨i, Finset.mem_filter.mpr ⟨hi, hr⟩, hpi⟩))
    exact ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨w, _, hw⟩ := compact_rectangles Set.univ P h
  have hl := linked_maps f w (fun i hi => hw i (Or.inl hi))
  have hprod := Filter.mem_iSup.mp hR ⟨(w.map Prod.fst, w.map Prod.snd), hl⟩
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_prod_iff.mp hprod
  have hUV : U ×ˢ V ∈ (w : Filter (A × B)) := inter_mem hU hV
  exact (Ultrafilter.compl_notMem_iff.mpr hUV) (hw (U, V) (Or.inr hsub))

lemma finite_mem_inner {A B : Type*} (f : Funcoid A B) (s : Finset (Set A × Set B))
    (hs : Majorizes f (rectangles s)) : rectangles s ∈ inner f := by
  classical
  apply Filter.mem_iSup.mpr
  rintro ⟨⟨u, v⟩, hl⟩
  change rectangles s ∈ ((u : Filter A) ×ˢ (v : Filter B))
  by_contra hn
  let F := (u : Filter A) ×ˢ (v : Filter B)
  have hc (i : Set A × Set B) (hi : i ∈ s) : (i.1 ×ˢ i.2)ᶜ ∈ F := by
    have hnot : ¬ (i.1 ∈ (u : Filter A) ∧ i.2 ∈ (v : Filter B)) := by
      rintro ⟨hU, hV⟩
      exact hn (mem_prod_iff.mpr ⟨i.1, hU, i.2, hV, fun z hz => ⟨i, hi, hz⟩⟩)
    by_cases hu : i.1 ∈ (u : Filter A)
    · have hv : i.2ᶜ ∈ (v : Filter B) := Ultrafilter.compl_mem_iff_notMem.mpr
        (fun hv => hnot ⟨hu, hv⟩)
      exact mem_prod_iff.mpr ⟨Set.univ, univ_mem, i.2ᶜ, hv, fun _ hp hq => hp.2 hq.2⟩
    · have hu' : i.1ᶜ ∈ (u : Filter A) := Ultrafilter.compl_mem_iff_notMem.mpr hu
      exact mem_prod_iff.mpr ⟨i.1ᶜ, hu', Set.univ, univ_mem, fun _ hp hq => hp.1 hq.1⟩
  have aux (t : Finset (Set A × Set B)) (ht : t ⊆ s) : (rectangles t)ᶜ ∈ F := by
    induction t using Finset.induction_on with
    | empty => simp [rectangles]
    | @insert i t hi ih =>
      apply mem_of_superset (inter_mem (hc i (ht (Finset.mem_insert_self i t)))
        (ih fun j hj => ht (Finset.mem_insert_of_mem hj)))
      rintro z ⟨hzi, hzt⟩ ⟨j, hj, hz⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hzi hz
      · exact hzt ⟨j, hj, hz⟩
  obtain ⟨X, hX, Y, hY, hsub⟩ := mem_prod_iff.mp (aux s (fun _ hx => hx))
  obtain ⟨x, hx, y, hy, hr⟩ := hs X Y (hl X hX Y hY)
  exact hsub (show (x, y) ∈ X ×ˢ Y from ⟨hx, hy⟩) hr

end OMA.Opg

theorem OMA.solution : type_of% @OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones.main := by
  classical
  intro A B f
  have major_mem (R : Set (A × B)) (h : Majorizes f R) : R ∈ outer f := by
    have hle : outer f ≤ Filter.principal R :=
      iInf_le (fun T : {T : Set (A × B) // Majorizes f T} => Filter.principal T.val) ⟨R, h⟩
    exact hle (by simp)
  constructor
  · intro heq R h
    apply OMA.Opg.finite_of_mem_inner f
    rw [heq]
    exact major_mem R h
  · intro h
    apply le_antisymm
    · unfold outer
      apply le_iInf
      intro ⟨R, hR⟩
      apply Filter.le_principal_iff.mpr
      obtain ⟨s, hsub, hs⟩ := h R hR
      exact mem_of_superset (OMA.Opg.finite_mem_inner f s hs) hsub
    · intro R hR
      exact major_mem R (OMA.Opg.majorizes_of_mem_inner f hR)
