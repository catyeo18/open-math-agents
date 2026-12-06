import OMAStatements.S_mo_373344
import Mathlib

namespace OMA.P373344

open OMA.S_mo_373344

noncomputable def H (p : ℝ) : ℝ := p - Real.sin p

noncomputable def F (t : ℝ) (x : Phase) : Phase := (x.1 + t * (1 - Real.cos x.2), x.2)

theorem deriv_H (p : ℝ) : deriv H p = 1 - Real.cos p := by
  have : HasDerivAt H (1 - Real.cos p) p := (hasDerivAt_id p).sub (Real.hasDerivAt_sin p)
  exact this.deriv

theorem cos_pt (n : ℕ) : Real.cos (n * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi n

theorem sin_pt (n : ℕ) : Real.sin (n * (2 * Real.pi)) = 0 := by
  rw [show (n:ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
  exact Real.sin_nat_mul_pi _

theorem mem_ends (n : ℕ) : ((0:ℝ), (n:ℝ) * (2 * Real.pi)) ∈ ends F := by
  refine ⟨⟨(0, n * (2 * Real.pi)), rfl, ?_⟩, rfl⟩
  simp [F, cos_pt]

theorem action_pt (n : ℕ) : action H F ((0:ℝ), (n:ℝ) * (2 * Real.pi)) = -((n:ℝ) * (2 * Real.pi)) := by
  have hz : ∀ t, F t (F (-1) ((0:ℝ), (n:ℝ) * (2 * Real.pi))) =
      ((0:ℝ), (n:ℝ) * (2 * Real.pi)) := by
    intro t
    simp [F, cos_pt]
  unfold action
  simp only [hz]
  simp [H, sin_pt]

end OMA.P373344

open OMA.P373344 in
theorem OMA.solution : type_of% @OMA.S_mo_373344.main := by
  refine ⟨H, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold H
    exact contDiff_id.sub Real.contDiff_sin
  · unfold F
    fun_prop
  · intro x
    simp [F]
  · intro s t x
    simp only [F]
    ext <;> simp; ring
  · intro t x
    simp only [F, deriv_H]
    have h1 : HasDerivAt (fun s : ℝ => x.1 + s * (1 - Real.cos x.2)) (1 - Real.cos x.2) t := by
      simpa using ((hasDerivAt_id t).mul_const (1 - Real.cos x.2)).const_add x.1
    exact h1.prodMk (hasDerivAt_const t x.2)
  · intro hc
    obtain ⟨b, hb⟩ := (hc.image continuous_snd).isBounded.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt b
    have := hb ⟨_, mem_ends n, rfl⟩
    simp only at this
    have hp : (n:ℝ) ≤ n * (2 * Real.pi) := by
      have := Real.pi_gt_three
      nlinarith
    linarith
  · intro hc
    obtain ⟨b, hb⟩ := hc.isBounded.bddBelow
    obtain ⟨n, hn⟩ := exists_nat_gt (-b)
    have := hb ⟨_, mem_ends n, action_pt n⟩
    have hp : (n:ℝ) ≤ n * (2 * Real.pi) := by
      have := Real.pi_gt_three
      nlinarith
    linarith
