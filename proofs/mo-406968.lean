import OMAStatements.S_mo_406968
open OMA.S_mo_406968

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_406968.main := by
  classical
  constructor
  · intro κ hκ L _ hL hc ha
    by_contra hn
    have heq : Cardinal.mk L = κ := le_antisymm hL (le_of_not_gt hn)
    have htype : Cardinal.mk κ.ord.ToType = Cardinal.mk L := by
      rw [heq]
      simp
    obtain ⟨e⟩ := Cardinal.eq.mp htype
    let c : κ.ord.ToType → κ.ord.ToType → Bool :=
      fun i j => if e i ≤ e j ∨ e j ≤ e i then true else false
    obtain ⟨H, hH, b, hb⟩ := hκ.2 c
    let f : H → L := fun i => e i
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (e.injective h)
    let C : Set L := Set.range f
    have hC : Cardinal.mk C = κ :=
      (Cardinal.mk_congr (Equiv.ofInjective f hf)).symm.trans hH
    have hpair (i j : H) (hij : i ≠ j) :
        (if e i ≤ e j ∨ e j ≤ e i then true else false) = b := by
      have hne : (i : κ.ord.ToType) ≠ j := fun h => hij (Subtype.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hb i i.property j j.property hlt
      · simpa only [c, or_comm] using hb j j.property i i.property hgt
    cases b
    · have hA : IsAntichain (· ≤ ·) C := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij hle
        have h := hpair i j (fun h => hij (congrArg f h))
        simp at h
        exact h.1 hle
      exact (ha C hA).ne hC
    · have hchain : IsChain (· ≤ ·) C := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
        have h := hpair i j (fun h => hij (congrArg f h))
        simpa using h
      exact (hc C hchain).ne hC
  · intro κ hκ
    have hω : Cardinal.aleph0 < κ := hκ.aleph0_lt
    refine ⟨Finset κ.ord.ToType, inferInstance, ?_, ?_⟩
    · have htype : Cardinal.mk κ.ord.ToType = κ := by simp
      have hinf : Cardinal.aleph0 ≤ Cardinal.mk κ.ord.ToType := by
        rw [htype]
        exact hω.le
      have : Infinite κ.ord.ToType := Cardinal.aleph0_le_mk_iff.mp hinf
      rw [← htype]
      first
      | exact Cardinal.mk_finset_eq_mk _
      | exact Cardinal.mk_finset_of_infinite _
      | exact Cardinal.mk_finset _
      | simp [hinf]
      | apply?
    · intro C hC
      let g : C → ℕ := fun s => s.val.card
      have hg : Function.Injective g := by
        intro s t hst
        by_contra hne
        have hval : s.val ≠ t.val := fun h => hne (Subtype.ext h)
        rcases hC s.property t.property hval with h | h
        · exact hval (Finset.eq_of_subset_of_card_le h hst.ge)
        · exact hval (Finset.eq_of_subset_of_card_le h hst.le).symm
      have hm : Cardinal.mk C ≤ Cardinal.mk (ULift ℕ) :=
        Cardinal.mk_le_of_injective (f := fun s : C => ULift.up (g s))
          (fun _ _ h => hg (congrArg ULift.down h))
      exact hm.trans_lt (by simpa using hω)
