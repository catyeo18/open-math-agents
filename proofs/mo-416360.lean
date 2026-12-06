import OMAStatements.S_mo_416360

open OMA.S_mo_416360

namespace OMA.P_mo_416360

lemma cont_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous fun x : Point n => ‖MvPolynomial.eval x p‖ :=
  continuous_norm.comp (MvPolynomial.continuous_eval p)

lemma poly_RS {n : ℕ} (T : Finset (MvPolynomial (Fin n) ℂ × ℝ)) :
    RungeStein {w : Point n | ∀ q ∈ T, ‖MvPolynomial.eval w q.1‖ < q.2} := by
  constructor
  · have h : {w : Point n | ∀ q ∈ T, ‖MvPolynomial.eval w q.1‖ < q.2} =
        ⋂ q ∈ T, {w : Point n | ‖MvPolynomial.eval w q.1‖ < q.2} := by
      ext w
      simp
    rw [h]
    exact isOpen_biInter_finset (fun q _ => isOpen_lt (cont_eval q.1) continuous_const)
  · intro L hL hLc z hz q hq
    rcases L.eq_empty_or_nonempty with he | hne
    · subst he
      have h1 := hz 0 (-1) (fun x hx => by simp at hx)
      have h0 := norm_nonneg (MvPolynomial.eval z (0 : MvPolynomial (Fin n) ℂ))
      linarith
    · obtain ⟨x, hxL, hx⟩ := hLc.exists_isMaxOn hne (cont_eval q.1).continuousOn
      have h1 := hz q.1 ‖MvPolynomial.eval x q.1‖ (fun y hy => isMaxOn_iff.mp hx y hy)
      exact lt_of_le_of_lt h1 (hL hxL q hq)

end OMA.P_mo_416360

theorem OMA.solution : type_of% @OMA.S_mo_416360.main := by
  classical
  intro n K hKc
  constructor
  · intro hK V hV hKV
    obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
    obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ, R1 = |R| + 1 := ⟨_, rfl⟩
    have hR1pos : 0 < R1 := by
      have := abs_nonneg R
      linarith
    have hDc : IsCompact (Metric.closedBall (0 : Point n) R1 ∩ Vᶜ) :=
      (isCompact_closedBall 0 R1).inter_right hV.isClosed_compl
    obtain ⟨b, hbQ, hbfin, hbcov⟩ := hDc.elim_finite_subcover_image
      (b := {q : MvPolynomial (Fin n) ℂ × ℝ | ∀ x ∈ K, ‖MvPolynomial.eval x q.1‖ < q.2})
      (c := fun q => {w : Point n | q.2 < ‖MvPolynomial.eval w q.1‖})
      (fun q _ => isOpen_lt continuous_const (OMA.P_mo_416360.cont_eval q.1))
      (by
        intro z hz
        have hzK : z ∉ hull K := by
          rw [hK]
          exact fun h => hz.2 (hKV h)
        change ¬ ∀ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
          (∀ x ∈ K, ‖MvPolynomial.eval x p‖ ≤ r) → ‖MvPolynomial.eval z p‖ ≤ r at hzK
        push_neg at hzK
        obtain ⟨p, r, hpr, hlt⟩ := hzK
        refine Set.mem_iUnion₂.mpr ⟨(p, (r + ‖MvPolynomial.eval z p‖) / 2), ?_, ?_⟩
        · intro x hx
          have := hpr x hx
          show ‖MvPolynomial.eval x p‖ < (r + ‖MvPolynomial.eval z p‖) / 2
          linarith
        · show (r + ‖MvPolynomial.eval z p‖) / 2 < ‖MvPolynomial.eval z p‖
          linarith)
    refine ⟨{w : Point n | ∀ q ∈ hbfin.toFinset ∪
        Finset.univ.image (fun j : Fin n => ((MvPolynomial.X j : MvPolynomial (Fin n) ℂ), R1)),
        ‖MvPolynomial.eval w q.1‖ < q.2}, OMA.P_mo_416360.poly_RS _, ?_, ?_⟩
    · intro x hx q hq
      rcases Finset.mem_union.mp hq with h | h
      · exact hbQ (hbfin.mem_toFinset.mp h) x hx
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        have h1 : ‖x j‖ ≤ ‖x‖ := norm_le_pi_norm x j
        have h2 := hR x hx
        have h3 : R ≤ |R| := le_abs_self R
        show ‖MvPolynomial.eval x (MvPolynomial.X j : MvPolynomial (Fin n) ℂ)‖ < R1
        rw [MvPolynomial.eval_X]
        linarith
    · intro w hw
      by_contra hwV
      have hwD : w ∈ Metric.closedBall (0 : Point n) R1 ∩ Vᶜ := by
        refine ⟨?_, hwV⟩
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR1pos.le]
        intro j
        have h1 := hw ((MvPolynomial.X j : MvPolynomial (Fin n) ℂ), R1)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        simp only [MvPolynomial.eval_X] at h1
        exact h1.le
      obtain ⟨q, hqb, hq⟩ := Set.mem_iUnion₂.mp (hbcov hwD)
      have hq' : q.2 < ‖MvPolynomial.eval w q.1‖ := hq
      have h2 := hw q (Finset.mem_union_left _ (hbfin.mem_toFinset.mpr hqb))
      exact lt_irrefl _ (lt_trans hq' h2)
  · intro h
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hzK
      obtain ⟨U, hU, hKU, hUV⟩ := h {z}ᶜ isOpen_compl_singleton
        (fun x hx hxz => hzK ((Set.mem_singleton_iff.mp hxz) ▸ hx))
      exact hUV (hU.2 K hKU hKc hz) (Set.mem_singleton z)
    · intro z hz p r hp
      exact hp z hz
