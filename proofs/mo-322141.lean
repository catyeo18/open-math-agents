import OMAStatements.S_mo_322141
import Mathlib

/-!
The unit sphere is not convex (it contains `e` and `-e` but not their midpoint `0`). It is compact,
so the continuous quartic attains its maximum at some `x`. By the Lagrange multiplier rule, and
since the derivative `2⟪x, ·⟫` of the constraint does not vanish at `x`, the point `x` is a
constrained stationary point; so its value is also the greatest value on the stationary set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  intro n m hn M sphere q
  have hNdef : ∀ y : OMA.S_mo_322141.Space n, OMA.S_mo_322141.normSquare n y = ‖y‖ ^ 2 :=
    fun _ => rfl
  let e : OMA.S_mo_322141.Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he : e ∈ sphere := by
    show OMA.S_mo_322141.normSquare n e = 1
    rw [hNdef]
    simp [e]
  have hne : -e ∈ sphere := by
    show OMA.S_mo_322141.normSquare n (-e) = 1
    rw [hNdef]
    simp [e]
  refine ⟨fun hconv => ?_, ?_⟩
  · have h0 := hconv he hne (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    rw [smul_neg, add_neg_cancel] at h0
    have h1 : OMA.S_mo_322141.normSquare n 0 = 1 := h0
    rw [hNdef] at h1
    simp at h1
  have hcont : ContDiff ℝ 1 q := by
    show ContDiff ℝ 1 (OMA.S_mo_322141.quartic n m M)
    unfold OMA.S_mo_322141.quartic
    fun_prop
  have hNc : Continuous (OMA.S_mo_322141.normSquare n) := by
    unfold OMA.S_mo_322141.normSquare
    fun_prop
  have hclosed : IsClosed sphere :=
    isClosed_eq (f := OMA.S_mo_322141.normSquare n) (g := fun _ => (1 : ℝ)) hNc continuous_const
  have hcpt : IsCompact sphere :=
    (isCompact_closedBall (0 : OMA.S_mo_322141.Space n) 1).of_isClosed_subset hclosed
      (fun y hy => by
        have hy' : ‖y‖ ^ 2 = 1 := hy
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg y])
  obtain ⟨x, hx, hmax⟩ := hcpt.exists_isMaxOn ⟨e, he⟩ hcont.continuous.continuousOn
  have hx1 : ‖x‖ ^ 2 = 1 := hx
  have hN : HasStrictFDerivAt (OMA.S_mo_322141.normSquare n) (2 • innerSL ℝ x) x :=
    hasStrictFDerivAt_norm_sq x
  have hq : HasStrictFDerivAt q (fderiv ℝ q x) x :=
    hcont.contDiffAt.hasStrictFDerivAt (by norm_num)
  have hextr : IsLocalExtrOn q
      {y | OMA.S_mo_322141.normSquare n y = OMA.S_mo_322141.normSquare n x} x := by
    have hset : {y | OMA.S_mo_322141.normSquare n y = OMA.S_mo_322141.normSquare n x} =
        sphere := by
      rw [show OMA.S_mo_322141.normSquare n x = 1 from hx]
    rw [hset]
    exact Or.inr hmax.localize
  obtain ⟨a, b, hab, hlin⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d hN hq
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a ≠ 0 := fun ha => hab (by rw [ha]; rfl)
    have h3 := congrArg (fun L : StrongDual ℝ (OMA.S_mo_322141.Space n) => L x) hlin
    simp [hx1] at h3
    exact ha h3
  have hfd : fderiv ℝ (OMA.S_mo_322141.normSquare n) x = 2 • innerSL ℝ x :=
    hN.hasFDerivAt.fderiv
  have h2 : b • fderiv ℝ q x = (-a) • (2 • innerSL ℝ x) := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
    exact hlin
  refine ⟨x, hx, ⟨Set.mem_image_of_mem q hx, ?_⟩, ⟨Set.mem_image_of_mem q ⟨hx, b⁻¹ * -a, ?_⟩, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact isMaxOn_iff.1 hmax y hy
  · rw [hfd, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ hb, one_smul]
  · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
    exact isMaxOn_iff.1 hmax y hy
