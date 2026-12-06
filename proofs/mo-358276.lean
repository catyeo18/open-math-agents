import OMAStatements.S_mo_358276
import Mathlib

/-!
The statement is false for n = d = 1. The boundary lattice points are 0 and 1, and the affine span
of a single point is that point, so no cutting hyperplane meets the open interval (0, 1). Hence the
uncut interior is the whole open cube, which is convex and nonempty, so connected: there is exactly
one region, and 2 does not divide 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro h
  have hU : OMA.S_mo_358276.uncutInterior 1 1 = OMA.S_mo_358276.openCube 1 1 := by
    ext x
    rw [OMA.S_mo_358276.uncutInterior, Set.mem_sep_iff]
    constructor
    · intro hx
      exact hx.1
    · intro hx
      refine ⟨hx, fun p hp _ hmem => ?_⟩
      rw [Set.range_unique, AffineSubspace.mem_affineSpan_singleton] at hmem
      obtain ⟨a, ha, i, hi⟩ := hp default
      have hxi : x i ∈ Set.Ioo (0 : ℝ) ((1 : ℕ) : ℝ) := hx i (Set.mem_univ i)
      have hpi : x i = (a i : ℝ) := by
        rw [hmem]
        exact (ha i).2
      rcases hi with h0 | h1
      · rw [hpi, h0] at hxi
        simp at hxi
      · rw [hpi, h1] at hxi
        simp at hxi
  have hconv : Convex ℝ (OMA.S_mo_358276.openCube 1 1) :=
    convex_pi (fun _ _ => convex_Ioo _ _)
  have hne : (OMA.S_mo_358276.openCube 1 1).Nonempty := ⟨fun _ => 1 / 2, fun _ _ => by norm_num⟩
  have hc : ConnectedSpace (OMA.S_mo_358276.openCube 1 1) :=
    isConnected_iff_connectedSpace.1 (hconv.isConnected hne)
  have h1 : OMA.S_mo_358276.regionCount 1 1 = 1 := by
    rw [OMA.S_mo_358276.regionCount, hU, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨ConnectedComponents.mk ⟨_, hne.some_mem⟩⟩⟩
  have h2 := h 1 1 le_rfl le_rfl
  rw [h1] at h2
  norm_num at h2
