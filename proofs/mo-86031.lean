import OMAStatements.S_mo_86031
open OMA.S_mo_86031
open scoped RealInnerProductSpace

lemma mo86031_isometry (N : ℕ) (u v : Space N) (hn : ‖u‖ = ‖v‖) :
    ∃ L : Space N ≃ₗᵢ[ℝ] Space N, L u = v := by
  let K := ℝ ∙ (u + v)
  let L := K.reflection
  have ha : u + v ∈ K := Submodule.mem_span_singleton_self _
  have hab : ⟪u + v, u - v⟫ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hn, real_inner_comm v u]
    ring
  have hb : u - v ∈ Kᗮ := by
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [real_inner_smul_left, hab, mul_zero]
  have hLa : L (u + v) = u + v := by
    dsimp [L]
    exact?
  have hLb : L (u - v) = -(u - v) := by
    dsimp [L]
    exact?
  refine ⟨L, ?_⟩
  calc
    L u = (1 / 2 : ℝ) • (L (u + v) + L (u - v)) := by
      rw [← map_add, ← map_smul]
      congr 1
      module
    _ = v := by
      rw [hLa, hLb]
      module

lemma mo86031_gradient {N : ℕ} {V : Space N → ℝ}
    (hV : ∀ y z, ‖y‖ = ‖z‖ → V y = V z)
    (L : Space N ≃ₗᵢ[ℝ] Space N) {x g : Space N}
    (hg : HasGradientAt V g x) : HasGradientAt V (L g) (L x) := by
  have heq : V ∘ L.symm = V := by
    funext y
    exact hV _ _ (L.symm.norm_map y)
  have hg' : HasFDerivAt V ((InnerProductSpace.toDual ℝ (Space N)) g) (L.symm (L x)) := by
    simpa only [L.symm_apply_apply] using hg.hasFDerivAt
  have hc := hg'.comp (L x) L.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hf :
      ((InnerProductSpace.toDual ℝ (Space N)) g).comp
        L.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      (InnerProductSpace.toDual ℝ (Space N)) (L g) := by
    ext y
    change ⟪g, L.symm y⟫ = ⟪L g, y⟫
    simpa only [L.apply_symm_apply] using (L.inner_map_map g (L.symm y)).symm
  have h' : HasFDerivAt V ((InnerProductSpace.toDual ℝ (Space N)) (L g)) (L x) := by
    rw [← heq, ← hf]
    exact hc
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h'.hasGradientAt

theorem OMA.solution : type_of% @OMA.S_mo_86031.main := by
  intro N hN V hV T hT hex
  obtain ⟨x, ⟨hp, v, a, hd⟩, s, t, hst⟩ := hex
  let u := x s - x t
  have hu : u ≠ 0 := sub_ne_zero.mpr hst
  let e : Space N := WithLp.toLp 2 (fun _ : Fin N => (1 : ℝ))
  have he : e ≠ 0 := by
    intro h
    let i : Fin N := ⟨0, by omega⟩
    have hh := congrArg (fun y : Space N => y i) h
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  let c := ‖u‖ / ‖e‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr he)
  have hn : ‖u‖ = ‖c • e‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)).symm
  obtain ⟨L, hL⟩ := mo86031_isometry N u (c • e) hn
  refine ⟨fun r => L (x r), ⟨fun r => congrArg L (hp r), ?_⟩, ?_⟩
  · refine ⟨fun r => L (v r), fun r => L (a r), ?_⟩
    intro r
    obtain ⟨hx, hv, ha⟩ := hd r
    let M := L.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨M.hasFDerivAt.comp_hasDerivAt r hx, M.hasFDerivAt.comp_hasDerivAt r hv, ?_⟩
    simpa only [map_neg] using mo86031_gradient hV L ha
  · intro i
    refine ⟨s, t, ?_⟩
    intro hi
    have hh := congrArg (fun y : Space N => y i) hL
    rw [show L u = L (x s) - L (x t) from map_sub L _ _] at hh
    change (L (x s)) i - (L (x t)) i = c * 1 at hh
    exact hc.ne' (by simpa [hi] using hh.symm)
