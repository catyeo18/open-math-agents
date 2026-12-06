import OMAStatements.S_mo_283945

-- Problem: Notion of contractive map for certain set-valued functions
-- Upstream: formal-conjectures statements/mo-283945.lean:0 (declaration OMA.S_mo_283945.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Polynomial
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by
  classical
  constructor
  · intro ι _ a b K ha z w
    have roots_eq (t : ℂ) :
        (∏ i, (X - C (a i * t + b i))).roots =
          (Finset.univ : Finset ι).val.map (fun i => a i * t + b i) := by
      rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
      simp only [roots_X_sub_C, Multiset.bind_singleton]
    rw [roots_eq z, roots_eq w, Multiset.rel_map]
    apply Multiset.rel_refl_of_refl_on
    intro i _
    change dist (a i * z + b i) (a i * w + b i) ≤ K * dist z w
    rw [dist_eq_norm, dist_eq_norm,
      show a i * z + b i - (a i * w + b i) = a i * (z - w) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  · intro P K hK hKlt hP hcontract
    constructor
    · let B : ℝ := ((P 0).roots.map (fun u => ‖u‖)).sum
      refine ⟨B / (1 - K), ?_⟩
      intro z hz u hu
      obtain ⟨v, hv, huv⟩ := Multiset.exists_mem_of_rel_of_mem (hcontract z 0) hu
      have hvB : ‖v‖ ≤ B := by
        apply Multiset.single_le_sum _ _ (Multiset.mem_map.mpr ⟨v, hv, rfl⟩)
        intro r hr
        obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hr
        exact norm_nonneg t
      have hTriangle : ‖u‖ ≤ dist u v + ‖v‖ := by
        simpa only [dist_zero_right] using dist_triangle u v 0
      have hLarge : B < ‖z‖ * (1 - K) := (div_lt_iff₀ (sub_pos.mpr hKlt)).mp hz
      rw [dist_zero_right] at huv
      calc
        ‖u‖ ≤ dist u v + ‖v‖ := hTriangle
        _ ≤ K * ‖z‖ + B := add_le_add huv hvB
        _ < ‖z‖ := by linarith [mul_comm K ‖z‖]
    · intro w hw z
      have hwroot : w ∈ (P w).roots := (mem_roots (hP w)).mpr hw
      have hstep (y : ℂ) : ∃ u ∈ (P y).roots, dist u w ≤ K * dist y w := by
        obtain ⟨u, hu, hdist⟩ := Multiset.exists_mem_of_rel_of_mem (hcontract w y) hwroot
        exact ⟨u, hu, by simpa only [dist_comm w u, dist_comm w y] using hdist⟩
      choose next hnext_root hnext_dist using hstep
      let x : ℕ → ℂ := fun n => Nat.rec z (fun _ y => next y) n
      refine ⟨x, rfl, fun n => hnext_root (x n), ?_⟩
      have hbound (n : ℕ) : dist (x n) w ≤ K ^ n * dist z w := by
        induction n with
        | zero => simp [x]
        | succ n ih =>
          change dist (next (x n)) w ≤ K ^ (n + 1) * dist z w
          calc
            dist (next (x n)) w ≤ K * dist (x n) w := hnext_dist (x n)
            _ ≤ K * (K ^ n * dist z w) := mul_le_mul_of_nonneg_left ih hK
            _ = K ^ (n + 1) * dist z w := by rw [pow_succ]; ring
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) hbound ?_
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hK hKlt).mul
          (tendsto_const_nhds (x := dist z w))
