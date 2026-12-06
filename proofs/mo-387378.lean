import OMAStatements.S_mo_387378
import Mathlib

/-! The quotient `V/W` is identified with `Wᗮ` through the orthogonal projection; since `Q`
maps `W` into the next `W`, projecting after `Q` kills the `W`-part, which gives the chain
map property and `d ∘ d = 0`; the adjoint of the compressed differential is `Q†` because
`Q† y ⊥ W`; and finite-dimensional Hodge theory gives the unique harmonic representative. -/

namespace OMA.X387378

open Submodule

section gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem subP (W : Submodule ℂ E) (x : E) : x - ((Wᗮ.orthogonalProjectionOnto x : Wᗮ) : E) ∈ W := by
  have h := Wᗮ.sub_starProjection_mem_orthogonal x
  rw [Submodule.orthogonal_orthogonal] at h
  simpa [Submodule.coe_orthogonalProjectionOnto_apply] using h

theorem killP (W : Submodule ℂ E) {w : E} (hw : w ∈ W) : Wᗮ.orthogonalProjectionOnto w = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.le_orthogonal_orthogonal W hw)

theorem eqP (W W' : Submodule ℂ E) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (Q : E →ₗ[ℂ] F) (W2 : Submodule ℂ F) (hW : ∀ w ∈ W, Q w ∈ W2)
    (u v : E) (huv : u - v ∈ W) :
    W2ᗮ.orthogonalProjectionOnto (Q u) = W2ᗮ.orthogonalProjectionOnto (Q v) := by
  have : W2ᗮ.orthogonalProjectionOnto (Q (u - v)) = 0 := killP W2 (hW _ huv)
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact this

end gen

section hodge

variable {A H B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]

theorem harm_iff (p : A →ₗ[ℂ] H) (d : H →ₗ[ℂ] B) (y : H) :
    ((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) y = 0 ↔ d y = 0 ∧ p.adjoint y = 0 := by
  constructor
  · intro h
    have h1 : inner ℂ (((d.adjoint ∘ₗ d) + (p ∘ₗ p.adjoint)) y) y = 0 := by rw [h, inner_zero_left]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left,
      LinearMap.adjoint_inner_left] at h1
    have h2 : inner ℂ (p (p.adjoint y)) y = inner ℂ (p.adjoint y) (p.adjoint y) := by
      rw [← LinearMap.adjoint_inner_right p (p.adjoint y) y]
    rw [h2] at h1
    have h3 : ‖d y‖ ^ 2 + ‖p.adjoint y‖ ^ 2 = 0 := by
      have := congrArg (RCLike.re : ℂ → ℝ) h1
      rwa [map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, map_zero] at this
    have a1 := sq_nonneg ‖d y‖
    have a2 := sq_nonneg ‖p.adjoint y‖
    constructor
    · have : ‖d y‖ ^ 2 = 0 := by linarith
      simpa using this
    · have : ‖p.adjoint y‖ ^ 2 = 0 := by linarith
      simpa using this
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem hodge (p : A →ₗ[ℂ] H) (d : H →ₗ[ℂ] B) (hdp : d ∘ₗ p = 0) (x : H) (hx : d x = 0) :
    ∃! y : H, (d y = 0 ∧ p.adjoint y = 0) ∧ x - y ∈ LinearMap.range p := by
  set R := LinearMap.range p
  have orth : ∀ y : H, y ∈ Rᗮ ↔ p.adjoint y = 0 := by
    intro y
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      apply ext_inner_right ℂ
      intro a
      rw [inner_zero_left, ← inner_conj_symm, LinearMap.adjoint_inner_right, h _ ⟨a, rfl⟩]
      simp
    · rintro h u ⟨a, rfl⟩
      rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]
  have dR : ∀ r ∈ R, d r = 0 := by
    rintro r ⟨a, rfl⟩
    have := congrArg (fun f => f a) hdp
    simpa using this
  refine ⟨x - (R.orthogonalProjectionOnto x : H), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [map_sub, hx, dR _ (R.orthogonalProjectionOnto x).2, sub_zero]
  · rw [← orth]
    simpa [Submodule.coe_orthogonalProjectionOnto_apply] using R.sub_starProjection_mem_orthogonal x
  · simp
  · rintro y ⟨⟨_, hy⟩, hxy⟩
    have hmem : y - (x - (R.orthogonalProjectionOnto x : H)) ∈ R := by
      have : y - (x - (R.orthogonalProjectionOnto x : H)) =
          (R.orthogonalProjectionOnto x : H) - (x - y) := by abel
      rw [this]
      exact R.sub_mem (R.orthogonalProjectionOnto x).2 hxy
    have hort : y - (x - (R.orthogonalProjectionOnto x : H)) ∈ Rᗮ := by
      apply Rᗮ.sub_mem ((orth y).mpr hy)
      simpa [Submodule.coe_orthogonalProjectionOnto_apply] using R.sub_starProjection_mem_orthogonal x
    have := (Submodule.mem_orthogonal _ _).mp hort _ hmem
    rw [inner_self_eq_zero, sub_eq_zero] at this
    exact this

end hodge

end OMA.X387378

open OMA.X387378 OMA.S_mo_387378 in
theorem OMA.solution : type_of% @OMA.S_mo_387378.main := by
  intro V _ _ _ Q W hQ hW
  have hWm : ∀ i, ∀ w ∈ W i, Q i w ∈ W (i + 1) := fun i w hw => hW i hw
  have hd : ∀ i (y : (W i)ᗮ), compressedDiff Q W i y =
      (W (i + 1))ᗮ.orthogonalProjectionOnto (Q i (y : V i)) := fun i y => rfl
  let φ : ∀ i, (V i ⧸ W i) ≃ₗ[ℂ] (W i)ᗮ := fun i =>
    Submodule.quotientEquivOfIsCompl (W i) (W i)ᗮ
      (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection)
  have hφ : ∀ i x, φ i ((W i).mkQ x) = (W i)ᗮ.orthogonalProjectionOnto x := by
    intro i x
    have : (W i).mkQ x = Submodule.Quotient.mk (((W i)ᗮ.orthogonalProjectionOnto x : (W i)ᗮ) : V i) := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact subP (W i) x
    rw [this]
    exact Submodule.quotientEquivOfIsCompl_apply_mk_right _ _
  refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
  · intro i x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      have e1 : (W i).mapQ (W (i + 1)) (Q i) (hW i) (Submodule.Quotient.mk v) =
          (W (i + 1)).mkQ (Q i v) := rfl
      have e2 : (Submodule.Quotient.mk v : V i ⧸ W i) = (W i).mkQ v := rfl
      rw [e1, hφ, e2, hφ, hd]
      exact eqP (W i) (W i) (Q i) (W (i + 1)) (hWm i) _ _ (subP (W i) v)
  · intro i y
    have hz : (Q i).adjoint (y : V (i + 1)) ∈ (W i)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [LinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal _ _).mp y.2 _ (hWm i u hu)
    have : (compressedDiff Q W i).adjoint y = ⟨_, hz⟩ := by
      apply ext_inner_right ℂ
      intro v
      rw [LinearMap.adjoint_inner_left, hd, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
        Submodule.coe_inner, ← LinearMap.adjoint_inner_left]
    rw [this]
  · intro i
    cases i with
    | zero => exact LinearMap.comp_zero _
    | succ j =>
      show compressedDiff Q W (j + 1) ∘ₗ compressedDiff Q W j = 0
      ext x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
      rw [hd, hd]
      have := eqP (W (j + 1)) (W (j + 1)) (Q (j + 1)) (W (j + 1 + 1)) (hWm (j + 1)) _ _
        (subP (W (j + 1)) (Q j (x : V j)))
      rw [← this]
      have h0 : Q (j + 1) (Q j (x : V j)) = 0 := by
        have := congrArg (fun f => f (x : V j)) (hQ j)
        simpa using this
      rw [h0, map_zero]
      rfl
  · intro i x hx
    have hdp : compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0 := by
      cases i with
      | zero => exact LinearMap.comp_zero _
      | succ j =>
        show compressedDiff Q W (j + 1) ∘ₗ compressedDiff Q W j = 0
        ext x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
        rw [hd, hd]
        have := eqP (W (j + 1)) (W (j + 1)) (Q (j + 1)) (W (j + 1 + 1)) (hWm (j + 1)) _ _
          (subP (W (j + 1)) (Q j (x : V j)))
        rw [← this]
        have h0 : Q (j + 1) (Q j (x : V j)) = 0 := by
          have := congrArg (fun f => f (x : V j)) (hQ j)
          simpa using this
        rw [h0, map_zero]
        rfl
    obtain ⟨y, hy, huniq⟩ := hodge (incomingDiff Q W i) (compressedDiff Q W i) hdp x hx
    refine ⟨y, ⟨(harm_iff _ _ y).mpr hy.1, hy.2⟩, fun y' hy' => huniq y' ⟨(harm_iff _ _ y').mp hy'.1, hy'.2⟩⟩
