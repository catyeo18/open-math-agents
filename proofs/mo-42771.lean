import OMAStatements.S_mo_42771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42771.main := by
  intro V G I target htarget p _ hdisj S hSI
  classical
  have key : ∀ s : S, ∃ d ∈ (p ⟨s.1, hSI s.2⟩).darts, d.toProd.1 ∈ S ∧ d.toProd.2 ∉ S :=
    fun s => (p ⟨s.1, hSI s.2⟩).exists_boundary_dart S s.2 (fun h => htarget _ (hSI h))
  choose d hd h1 h2 using key
  refine ⟨⟨fun s => ⟨(d s).edge, (d s).toProd.1, h1 s, (d s).toProd.2, h2 s, (d s).adj, rfl⟩, ?_⟩⟩
  intro s t hst
  have he : (d s).edge = (d t).edge := congrArg Subtype.val hst
  by_contra hne
  have hne' : (⟨s.1, hSI s.2⟩ : I) ≠ ⟨t.1, hSI t.2⟩ :=
    fun h => hne (Subtype.ext (Subtype.mk.inj h))
  have hs : (d s).edge ∈ (p ⟨s.1, hSI s.2⟩).edgeSet := by
    rw [SimpleGraph.Walk.mem_edgeSet]
    exact List.mem_map_of_mem (hd s)
  have ht : (d t).edge ∈ (p ⟨t.1, hSI t.2⟩).edgeSet := by
    rw [SimpleGraph.Walk.mem_edgeSet]
    exact List.mem_map_of_mem (hd t)
  rw [he] at hs
  exact Set.disjoint_left.mp (hdisj hne') hs ht
