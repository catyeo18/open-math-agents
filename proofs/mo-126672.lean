import OMAStatements.S_mo_126672

open OMA.S_mo_126672
open scoped BigOperators

namespace VariableSizePackingProof

private theorem coordinate_compaction {Item Sheet : Type*}
    (sheet : Item → Sheet) (w x : Item → ℝ) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (s : Finset Item) :
    ∃ z : Item → ℝ,
      (∀ i ∈ s, 0 ≤ z i ∧ z i ≤ x i ∧ ∃ support : Finset Item,
        (∀ k ∈ support, x k < x i) ∧ z i = ∑ k ∈ support, w k) ∧
      (∀ i ∈ s, ∀ j ∈ s, sheet i = sheet j → x i + w i ≤ x j → z i + w i ≤ z j) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj, hjmax⟩ := s.exists_max_image x hs
      let rest := s.erase j
      obtain ⟨u, hu, hpreserve⟩ := ih rest (Finset.erase_ssubset hj)
      let earlier := rest.filter fun i => sheet i = sheet j ∧ x i + w i ≤ x j
      let vals := insert 0 (earlier.image fun i => u i + w i)
      have hvals : vals.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
      let m := vals.max' hvals
      let z : Item → ℝ := Function.update u j m
      have hzj : z j = m := Function.update_self j m u
      have hz_ne {i : Item} (hi : i ≠ j) : z i = u i := Function.update_of_ne hi m u
      have hm0 : 0 ≤ m := Finset.le_max' vals 0 (Finset.mem_insert_self _ _)
      have hmle : m ≤ x j := by
        apply Finset.max'_le
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hx j
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hirest, _, hix⟩ := Finset.mem_filter.mp hi
          linarith only [(hu i hirest).2.1, hix]
      have hsupport : ∃ support : Finset Item,
          (∀ k ∈ support, x k < x j) ∧ m = ∑ k ∈ support, w k := by
        have hm : m ∈ vals := Finset.max'_mem vals hvals
        rcases Finset.mem_insert.mp hm with hzero | hm
        · exact ⟨∅, by simp, by simpa using hzero⟩
        · obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hm
          obtain ⟨hirest, _, hix⟩ := Finset.mem_filter.mp hi
          obtain ⟨support, hsupport, hui⟩ := (hu i hirest).2.2
          have hbefore : x i < x j := lt_of_lt_of_le (lt_add_of_pos_right _ (hw i)) hix
          have hinot : i ∉ support := fun hmem => lt_irrefl _ (hsupport i hmem)
          refine ⟨insert i support, ?_, ?_⟩
          · intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hk
            · exact hbefore
            · exact (hsupport k hk).trans hbefore
          · rw [← hi_eq, Finset.sum_insert hinot, hui, add_comm]
      refine ⟨z, ?_, ?_⟩
      · intro i hi
        by_cases hij : i = j
        · subst i
          rw [hzj]
          exact ⟨hm0, hmle, hsupport⟩
        · rw [hz_ne hij]
          exact hu i (Finset.mem_erase.mpr ⟨hij, hi⟩)
      · intro i hi k hk hsame hsep
        have hine : i ≠ j := by
          intro hij
          have hstrict : x i < x k := lt_of_lt_of_le (lt_add_of_pos_right _ (hw i)) hsep
          exact (not_lt_of_ge (hjmax k hk)) (by simpa only [hij] using hstrict)
        have hirest : i ∈ rest := Finset.mem_erase.mpr ⟨hine, hi⟩
        rw [hz_ne hine]
        by_cases hkj : k = j
        · subst k
          rw [hzj]
          have himem : i ∈ earlier := Finset.mem_filter.mpr ⟨hirest, hsame, hsep⟩
          exact Finset.le_max' vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ himem))
        · rw [hz_ne hkj]
          exact hpreserve i hirest k (Finset.mem_erase.mpr ⟨hkj, hk⟩) hsame hsep
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨x, by simp, by simp⟩

private theorem mem_sums {Item : Type*} [Fintype Item] (w : Item → ℝ)
    (s : Finset Item) : (∑ i ∈ s, w i) ∈ subsetSums w := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr (Finset.subset_univ s))

private theorem axis {Item Sheet TypeIndex : Type*} [Fintype Item]
    (sheet : Item → Sheet) (kind : Sheet → TypeIndex) (w x : Item → ℝ)
    (low cap : TypeIndex → ℝ) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (hbound : ∀ i, x i + w i ≤ cap (kind (sheet i))) (hcap : ∀ t, low t ≤ cap t) :
    ∃ (z : Item → ℝ) (size : TypeIndex → ℝ),
      (∀ i, 0 ≤ z i ∧ z i ≤ x i ∧ z i ∈ subsetSums w ∧ z i + w i ≤ size (kind (sheet i))) ∧
      (∀ t, low t ≤ size t ∧ size t ≤ cap t ∧ size t ∈ insert (low t) (subsetSums w)) ∧
      (∀ i j, sheet i = sheet j → x i + w i ≤ x j → z i + w i ≤ z j) := by
  classical
  obtain ⟨z, hz, hsep⟩ := coordinate_compaction sheet w x hw hx Finset.univ
  let items (t : TypeIndex) := (Finset.univ : Finset Item).filter fun i => kind (sheet i) = t
  let vals (t : TypeIndex) := insert (low t) ((items t).image fun i => z i + w i)
  have hvals (t : TypeIndex) : (vals t).Nonempty := ⟨low t, Finset.mem_insert_self _ _⟩
  let size (t : TypeIndex) := (vals t).max' (hvals t)
  have hedge (i : Item) : z i + w i ∈ subsetSums w := by
    obtain ⟨support, hsupport, heq⟩ := (hz i (Finset.mem_univ i)).2.2
    have hinot : i ∉ support := fun hmem => lt_irrefl _ (hsupport i hmem)
    rw [heq, add_comm, ← Finset.sum_insert hinot]
    exact mem_sums w (insert i support)
  refine ⟨z, size, ?_, ?_, fun i j => hsep i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  · intro i
    obtain ⟨hzi, hzle, support, _, hsum⟩ := hz i (Finset.mem_univ i)
    refine ⟨hzi, hzle, hsum ▸ mem_sums w support, ?_⟩
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, rfl⟩))
  · intro t
    refine ⟨Finset.le_max' (vals t) _ (Finset.mem_insert_self _ _), ?_, ?_⟩
    · apply Finset.max'_le
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hcap t
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hit := (Finset.mem_filter.mp hi).2
        rw [← hit]
        linarith only [(hz i (Finset.mem_univ i)).2.1, hbound i]
    · have hm := Finset.max'_mem (vals t) (hvals t)
      rcases Finset.mem_insert.mp hm with heq | hm
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hm
        change (vals t).max' (hvals t) ∈ insert (low t) (subsetSums w)
        rw [← hi_eq]
        exact Finset.mem_insert_of_mem (hedge i)

private theorem rounded {Item Sheet TypeIndex : Type*} [Fintype Item]
    (sheet : Item → Sheet) (kind : Sheet → TypeIndex)
    (w h : Item → ℝ) (minW maxW minH maxH : TypeIndex → ℝ)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i)
    (p : Packing Item TypeIndex) (hp : Feasible sheet kind w h minW maxW minH maxH p) :
    ∃ q : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH q ∧
      OnGrid w h minW minH q ∧
      (∀ i, q.x i ≤ p.x i ∧ q.y i ≤ p.y i) ∧
      (∀ t, q.width t ≤ p.width t ∧ q.height t ≤ p.height t) := by
  classical
  obtain ⟨x, W, hx, hW, hxsep⟩ := axis sheet kind w p.x minW p.width hw
    (fun i => (hp.2.1 i).1) (fun i => (hp.2.1 i).2.2.1) (fun t => (hp.1 t).1)
  obtain ⟨y, H, hy, hH, hysep⟩ := axis sheet kind h p.y minH p.height hh
    (fun i => (hp.2.1 i).2.1) (fun i => (hp.2.1 i).2.2.2) (fun t => (hp.1 t).2.2.1)
  let q : Packing Item TypeIndex := ⟨x, y, W, H⟩
  refine ⟨q, ?_, ?_, fun i => ⟨(hx i).2.1, (hy i).2.1⟩,
    fun t => ⟨(hW t).2.1, (hH t).2.1⟩⟩
  · refine ⟨fun t => ⟨(hW t).1, (hW t).2.1.trans (hp.1 t).2.1,
      (hH t).1, (hH t).2.1.trans (hp.1 t).2.2.2⟩,
      fun i => ⟨(hx i).1, (hy i).1, (hx i).2.2.2, (hy i).2.2.2⟩, ?_⟩
    intro i j hij hsame
    rcases hp.2.2 i j hij hsame with hb | hb | hb | hb
    · exact Or.inl (hxsep i j hsame hb)
    · exact Or.inr (Or.inl (hxsep j i hsame.symm hb))
    · exact Or.inr (Or.inr (Or.inl (hysep i j hsame hb)))
    · exact Or.inr (Or.inr (Or.inr (hysep j i hsame.symm hb)))
  · exact ⟨fun i => ⟨(hx i).2.2.1, (hy i).2.2.1⟩,
      fun t => ⟨(hW t).2.2, (hH t).2.2⟩⟩

private theorem grid_optimum {Item Sheet TypeIndex : Type*} [Fintype Item] [Fintype TypeIndex]
    (sheet : Item → Sheet) (kind : Sheet → TypeIndex)
    (w h : Item → ℝ) (minW maxW minH maxH : TypeIndex → ℝ)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i)
    (cost : (TypeIndex → ℝ) → (TypeIndex → ℝ) → ℝ)
    (hcost : ∀ W W' H H' : TypeIndex → ℝ, W ≤ W' → H ≤ H' → cost W H ≤ cost W' H')
    (hne : ∃ p : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH p) :
    ∃ q : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH q ∧
      OnGrid w h minW minH q ∧
      ∀ p : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH p →
        cost q.width q.height ≤ cost p.width p.height := by
  classical
  let Grid :=
    (Item → ↥(subsetSums w)) × (Item → ↥(subsetSums h)) ×
    ((t : TypeIndex) → ↥(insert (minW t) (subsetSums w))) ×
    ((t : TypeIndex) → ↥(insert (minH t) (subsetSums h)))
  let _ : Fintype Grid := inferInstanceAs (Fintype (_ × _ × _ × _))
  let pack (g : Grid) : Packing Item TypeIndex :=
    ⟨fun i => (g.1 i).val, fun i => (g.2.1 i).val,
      fun t => (g.2.2.1 t).val, fun t => (g.2.2.2 t).val⟩
  have hon (g : Grid) : OnGrid w h minW minH (pack g) :=
    ⟨fun i => ⟨(g.1 i).property, (g.2.1 i).property⟩,
      fun t => ⟨(g.2.2.1 t).property, (g.2.2.2 t).property⟩⟩
  have hgrid (p : Packing Item TypeIndex) (hp : OnGrid w h minW minH p) :
      ∃ g : Grid, pack g = p := by
    refine ⟨⟨fun i => ⟨p.x i, (hp.1 i).1⟩, fun i => ⟨p.y i, (hp.1 i).2⟩,
      fun t => ⟨p.width t, (hp.2 t).1⟩, fun t => ⟨p.height t, (hp.2 t).2⟩⟩, ?_⟩
    cases p
    rfl
  let valid := (Finset.univ : Finset Grid).filter
    fun g => Feasible sheet kind w h minW maxW minH maxH (pack g)
  have valid_nonempty : valid.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨q, hq, hqgrid, _, _⟩ := rounded sheet kind w h minW maxW minH maxH hw hh p hp
    obtain ⟨g, rfl⟩ := hgrid q hqgrid
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hq⟩⟩
  obtain ⟨g, hg, hbest⟩ := valid.exists_min_image
    (fun g => cost (pack g).width (pack g).height) valid_nonempty
  refine ⟨pack g, (Finset.mem_filter.mp hg).2, hon g, ?_⟩
  intro p hp
  obtain ⟨q, hq, hqgrid, _, hsmall⟩ := rounded sheet kind w h minW maxW minH maxH hw hh p hp
  obtain ⟨r, rfl⟩ := hgrid q hqgrid
  have hvalid : r ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hq⟩
  exact (hbest r hvalid).trans (hcost _ _ _ _ (fun t => (hsmall t).1) (fun t => (hsmall t).2))

end VariableSizePackingProof

theorem OMA.solution : type_of% @OMA.S_mo_126672.main := by
  intro Item Sheet TypeIndex _ _ sheet kind w h minW maxW minH maxH hw hh
  exact ⟨VariableSizePackingProof.rounded sheet kind w h minW maxW minH maxH hw hh,
    VariableSizePackingProof.grid_optimum sheet kind w h minW maxW minH maxH hw hh⟩
