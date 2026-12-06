import OMAStatements.S_mo_370851
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370851.main := by
  intro a b c d e f g h k hdet
  constructor
  · intro H
    have h1 := (H 0 0 1).1 (by simp)
    simp only [mul_zero, zero_add, mul_one] at h1
    have h1r := congrArg Complex.re h1
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re] at h1r
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg f]
    have hf : f = 0 := by nlinarith [sq_nonneg c, sq_nonneg f]
    subst hc hf
    have h2 := (H 1 Complex.I 0).1 (by simp [sq])
    have h2r := congrArg Complex.re h2
    have h2i := congrArg Complex.im h2
    simp [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] at h2r h2i
    have hr : a ^ 2 - b ^ 2 + d ^ 2 - e ^ 2 = 0 := by nlinarith
    have hm : a * b + d * e = 0 := by nlinarith
    have hS : ((b + d) ^ 2 + (e - a) ^ 2) * ((b - d) ^ 2 + (e + a) ^ 2) = 0 := by
      linear_combination (a ^ 2 - b ^ 2 + d ^ 2 - e ^ 2) * hr + 4 * (a * b + d * e) * hm
    have hrel : (a = e ∧ d = -b) ∨ (a = -e ∧ d = b) := by
      rcases mul_eq_zero.1 hS with hS | hS
      · left
        have : b + d = 0 := by nlinarith [sq_nonneg (b + d), sq_nonneg (e - a)]
        have : e - a = 0 := by nlinarith [sq_nonneg (b + d), sq_nonneg (e - a)]
        constructor <;> linarith
      · right
        have : b - d = 0 := by nlinarith [sq_nonneg (b - d), sq_nonneg (e + a)]
        have : e + a = 0 := by nlinarith [sq_nonneg (b - d), sq_nonneg (e + a)]
        constructor <;> linarith
    have hk : k ≠ 0 := by
      rintro rfl; apply hdet; ring
    have hab : 0 < a ^ 2 + b ^ 2 := by
      by_contra hn
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      apply hdet; subst ha hb; ring
    refine ⟨rfl, rfl, hk, div_pos hab (by positivity), hrel, ?_⟩
    intro u v U V
    rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · field_simp; ring
    · field_simp; ring
  · rintro ⟨rfl, rfl, hk, hpos, hrel, -⟩ x y z
    have hab : 0 < a ^ 2 + b ^ 2 := by
      have := mul_pos hpos (by positivity : (0 : ℝ) < k ^ 2)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have hab' : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
      have : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hab.ne'
      push_cast at this; exact this
    have key : ((a : ℂ) * x + b * y + ((0 : ℝ) : ℂ) * z) ^ 2 + ((d : ℂ) * x + e * y + ((0 : ℝ) : ℂ) * z) ^ 2
        = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * (x ^ 2 + y ^ 2) := by
      rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, show e = a from h1.symm]; push_cast; ring
      · rw [h2, show e = -a by linarith]; push_cast; ring
    rw [key]
    constructor
    · intro hxy; rw [hxy, mul_zero]
    · intro h0
      exact (mul_eq_zero.1 h0).resolve_left hab'
