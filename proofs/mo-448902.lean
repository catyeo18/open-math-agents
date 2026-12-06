import OMAStatements.S_mo_448902
import Mathlib

open OMA.S_mo_448902

theorem OMA.bddK {K : Type*} [NormedField K] {D : Set K} {f : K → K}
    (hf : krasnerAnalytic D f) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ D, ‖f x‖ ≤ A := by
  obtain ⟨p, q, _, ⟨C, hC⟩, h⟩ := hf 1 one_pos
  refine ⟨max C 0 + 1, by positivity, fun x hx => ?_⟩
  have h1 : ‖f x‖ ≤ ‖f x - p.eval x / q.eval x‖ + ‖p.eval x / q.eval x‖ := by
    simpa using norm_add_le (f x - p.eval x / q.eval x) (p.eval x / q.eval x)
  have h2 := h x hx
  have h3 := hC x hx
  have h4 := le_max_left C 0
  linarith

theorem OMA.mulK {K : Type*} [NormedField K] {D : Set K} {f g : K → K}
    (hf : krasnerAnalytic D f) (hg : krasnerAnalytic D g) :
    krasnerAnalytic D (fun x => f x * g x) := by
  intro ε hε
  obtain ⟨A, hA0, hA⟩ := OMA.bddK hf
  obtain ⟨B, hB0, hB⟩ := OMA.bddK hg
  set δ := min 1 (ε / (A + B + 2)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hδ2 : δ * (A + B + 2) ≤ ε := by
    have := min_le_right 1 (ε / (A + B + 2))
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨p1, q1, hq1, _, h1⟩ := hf δ hδ
  obtain ⟨p2, q2, hq2, _, h2⟩ := hg δ hδ
  have e : ∀ x, (p1 * p2).eval x / (q1 * q2).eval x
      = (p1.eval x / q1.eval x) * (p2.eval x / q2.eval x) := by
    intro x; simp only [Polynomial.eval_mul]; rw [mul_div_mul_comm]
  have hs : ∀ x ∈ D, ‖p2.eval x / q2.eval x‖ ≤ B + 1 := by
    intro x hx
    have h0 : ‖p2.eval x / q2.eval x‖ ≤ ‖g x‖ + ‖g x - p2.eval x / q2.eval x‖ := by
      have := norm_sub_le (g x) (g x - p2.eval x / q2.eval x)
      simpa using this
    have := h2 x hx; have := hB x hx
    have : δ ≤ 1 := min_le_left _ _
    linarith
  have hr : ∀ x ∈ D, ‖p1.eval x / q1.eval x‖ ≤ A + 1 := by
    intro x hx
    have h0 : ‖p1.eval x / q1.eval x‖ ≤ ‖f x‖ + ‖f x - p1.eval x / q1.eval x‖ := by
      have := norm_sub_le (f x) (f x - p1.eval x / q1.eval x)
      simpa using this
    have := h1 x hx; have := hA x hx
    have : δ ≤ 1 := min_le_left _ _
    linarith
  refine ⟨p1 * p2, q1 * q2, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Polynomial.eval_mul]
    exact mul_ne_zero (hq1 x hx) (hq2 x hx)
  · refine ⟨(A + 1) * (B + 1), fun x hx => ?_⟩
    show ‖(p1 * p2).eval x / (q1 * q2).eval x‖ ≤ _
    rw [e, norm_mul]
    exact mul_le_mul (hr x hx) (hs x hx) (norm_nonneg _) (by linarith)
  · intro x hx
    rw [e]
    have key : f x * g x - (p1.eval x / q1.eval x) * (p2.eval x / q2.eval x)
        = f x * (g x - p2.eval x / q2.eval x)
          + (f x - p1.eval x / q1.eval x) * (p2.eval x / q2.eval x) := by ring
    rw [key]
    have ha := hA x hx
    have hb := hs x hx
    have hh1 := h1 x hx
    have hh2 := h2 x hx
    calc _ ≤ ‖f x * (g x - p2.eval x / q2.eval x)‖
          + ‖(f x - p1.eval x / q1.eval x) * (p2.eval x / q2.eval x)‖ := norm_add_le _ _
      _ = ‖f x‖ * ‖g x - p2.eval x / q2.eval x‖
          + ‖f x - p1.eval x / q1.eval x‖ * ‖p2.eval x / q2.eval x‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ A * δ + δ * (B + 1) := by
            gcongr
      _ < ε := by nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hf
    · have := OMA.mulK (ih hk) hf
      simp only [pow_succ]
      exact this
