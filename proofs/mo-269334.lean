import OMAStatements.S_mo_269334
import Mathlib

open OMA.S_mo_269334 Finset

/-!
Labelling each vertex by the set of bicliques containing it identifies label assignments with biclique families: induced left right = ⋃ᵢ {x | i ∈ left x} × {y | i ∈ right y}, and conversely a family (Aᵢ, Bᵢ) gives labels x ↦ {i | x ∈ Aᵢ}. So the minimum over labellings is ≤ k iff some cover F ⊇ E by N bicliques adds at most k edges.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269334.main := by
  intro m n N E k
  have key : ∀ (left : Fin m → Finset (Fin N)) (right : Fin n → Finset (Fin N)),
      induced left right = univ.biUnion fun i =>
        (univ.filter fun x => i ∈ left x) ×ˢ (univ.filter fun y => i ∈ right y) := by
    intro left right
    ext ⟨x, y⟩
    simp [induced, Finset.Nonempty, Finset.mem_inter]
  unfold minimumAdded
  refine (Finset.inf_le_iff (by simp)).trans ?_
  constructor
  · rintro ⟨⟨left, right⟩, hmem, hcard⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨induced left right, fun i => univ.filter fun x => i ∈ left x,
      fun i => univ.filter fun y => i ∈ right y, hmem, ?_, key left right⟩
    exact_mod_cast hcard
  · rintro ⟨F, A, B, hEF, hcard, hF⟩
    set left : Fin m → Finset (Fin N) := fun x => univ.filter fun i => x ∈ A i
    set right : Fin n → Finset (Fin N) := fun y => univ.filter fun i => y ∈ B i
    have hind : induced left right = F := by
      rw [hF, key]
      congr 1
      ext i ⟨x, y⟩
      simp [left, right]
    refine ⟨(left, right), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hind]; exact hEF
    · simp only
      rw [hind]
      exact_mod_cast hcard
