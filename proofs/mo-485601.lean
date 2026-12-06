import OMAStatements.S_mo_485601
namespace OMA.Aux_hodge
theorem kerL {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (d : V →ₗ[ℝ] V) (h : V)
    (hL : (d.comp d.adjoint + d.adjoint.comp d) h = 0) :
    d.adjoint h = 0 ∧ d h = 0 := by
  have h1 : inner ℝ ((d.comp d.adjoint + d.adjoint.comp d) h) h = 0 := by rw [hL]; simp
  have h2 : inner ℝ ((d.comp d.adjoint + d.adjoint.comp d) h) h
      = inner ℝ (d.adjoint h) (d.adjoint h) + inner ℝ (d h) (d h) := by
    have e1 : inner ℝ (d (d.adjoint h)) h = inner ℝ (d.adjoint h) (d.adjoint h) :=
      (LinearMap.adjoint_inner_right d (d.adjoint h) h).symm
    have e2 : inner ℝ (d.adjoint (d h)) h = inner ℝ (d h) (d h) :=
      LinearMap.adjoint_inner_left d h (d h)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
    rw [e1, e2]
  rw [h2] at h1
  have a := real_inner_self_nonneg (x := d.adjoint h)
  have b := real_inner_self_nonneg (x := d h)
  constructor
  · exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)
  · exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)
end OMA.Aux_hodge
theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hd δ L
  have hc : ∀ x, d (d x) = 0 := fun x => by
    have := congrArg (fun f => f x) hd; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [L, δ, LinearMap.comp_apply, LinearMap.add_apply, map_add, hc]
    simp
  · intro z hz
    simp [L, δ, hz]
  · intro z hz
    have hdd : ∀ y, d (d y) = 0 := hc
    obtain ⟨p, hp, w, hw, hpw⟩ : ∃ p ∈ LinearMap.range d, ∃ w ∈ (LinearMap.range d)ᗮ, p + w = z := by
      have h2 : z ∈ LinearMap.range d ⊔ (LinearMap.range d)ᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      exact Submodule.mem_sup.mp h2
    have hdw : ∀ w ∈ (LinearMap.range d)ᗮ, δ w = 0 := by
      intro w hw
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      show inner ℝ (d.adjoint w) (d.adjoint w) = 0
      rw [LinearMap.adjoint_inner_right]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self d _) hw
    have hdw2 : ∀ w ∈ (LinearMap.range d)ᗮ, δ w = 0 := hdw
    obtain ⟨y, rfl⟩ := hp
    refine ⟨w, ⟨?_, y, by rw [add_comm]; exact hpw.symm⟩, ?_⟩
    · have h0 : d w = 0 := by
        have : d w = d z - d (d y) := by rw [← hpw]; simp
        rw [this, hz, hdd]; simp
      simp [L, h0, hdw2 w hw]
    · rintro h ⟨hLh, y', hy'⟩
      obtain ⟨k1, k2⟩ := OMA.Aux_hodge.kerL d h hLh
      have e : h - w = d (y - y') := by
        have : h = z - d y' := by rw [hy']; simp
        rw [map_sub]; rw [this, ← hpw]; abel
      have k3 : δ (h - w) = 0 := by rw [map_sub, hdw2 w hw]; simpa using k1
      have : inner ℝ (h - w) (h - w) = 0 := by
        nth_rewrite 2 [e]
        rw [← LinearMap.adjoint_inner_left]
        show inner ℝ (d.adjoint (h - w)) _ = 0
        rw [show d.adjoint (h - w) = 0 from k3]; simp
      have := (inner_self_eq_zero (𝕜 := ℝ)).mp this
      exact sub_eq_zero.mp this
