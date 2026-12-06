import OMAStatements.S_mo_376033
import Mathlib

/-!
Perspective duality g t = t * f (1/t). Convexity of g: the point 1/(a x + b y) is the convex
combination of 1/x and 1/y with weights a x / m and b y / m, so convexity of f, multiplied by
m = a x + b y, gives the inequality. The involution and the epigraph claim follow by the
substitution x = 1/y and multiplying by a positive number.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_376033.main := by
  intro f hf hf1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    simp only [smul_eq_mul, OMA.S_mo_376033.perspectiveDual]
    have hm : 0 < a * x + b * y := by
      rcases le_total x y with hxy | hxy
      · have e1 : a * x + b * x = x := by linear_combination x * hab
        linarith [mul_le_mul_of_nonneg_left hxy hb]
      · have e1 : a * y + b * y = y := by linear_combination y * hab
        linarith [mul_le_mul_of_nonneg_left hxy ha]
    have hm1 : (a * x + b * y) * (a * x + b * y)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
    have hy1 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0.ne'
    have hα : 0 ≤ a * x * (a * x + b * y)⁻¹ :=
      mul_nonneg (mul_nonneg ha hx0.le) (inv_nonneg.mpr hm.le)
    have hβ : 0 ≤ b * y * (a * x + b * y)⁻¹ :=
      mul_nonneg (mul_nonneg hb hy0.le) (inv_nonneg.mpr hm.le)
    have hαβ : a * x * (a * x + b * y)⁻¹ + b * y * (a * x + b * y)⁻¹ = 1 := by
      linear_combination hm1
    have h := hf.2 (show x⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hx0)
      (show y⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hy0) hα hβ hαβ
    simp only [smul_eq_mul] at h
    have e : a * x * (a * x + b * y)⁻¹ * x⁻¹ + b * y * (a * x + b * y)⁻¹ * y⁻¹
        = (a * x + b * y)⁻¹ := by
      linear_combination (a * (a * x + b * y)⁻¹) * hx1 + (b * (a * x + b * y)⁻¹) * hy1
        + (a * x + b * y)⁻¹ * hab
    have h2 : f (a * x + b * y)⁻¹ ≤ a * x * (a * x + b * y)⁻¹ * f x⁻¹
        + b * y * (a * x + b * y)⁻¹ * f y⁻¹ := by
      calc f (a * x + b * y)⁻¹
          = f (a * x * (a * x + b * y)⁻¹ * x⁻¹ + b * y * (a * x + b * y)⁻¹ * y⁻¹) := by
            rw [e]
        _ ≤ _ := h
    have h3 := mul_le_mul_of_nonneg_left h2 hm.le
    have e2 : (a * x + b * y) * (a * x * (a * x + b * y)⁻¹ * f x⁻¹
        + b * y * (a * x + b * y)⁻¹ * f y⁻¹) = a * (x * f x⁻¹) + b * (y * f y⁻¹) := by
      linear_combination (a * x * f x⁻¹ + b * y * f y⁻¹) * hm1
    exact h3.trans e2.le
  · show (1 : ℝ) * f 1⁻¹ = 0
    rw [inv_one, one_mul, hf1]
  · intro t ht
    show t * (t⁻¹ * f t⁻¹⁻¹) = f t
    rw [inv_inv, mul_inv_cancel_left₀ (show (0 : ℝ) < t from ht).ne']
  · intro u v
    constructor
    · intro h y hy
      have h1 : u * y⁻¹ - y⁻¹ * f y⁻¹⁻¹ ≤ v := h y⁻¹ (inv_pos.mpr hy)
      rw [inv_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hy.le
      have e : y * (u * y⁻¹ - y⁻¹ * f y) = u - f y := by
        linear_combination (u - f y) * (mul_inv_cancel₀ hy.ne')
      show -v * y - f y ≤ -u
      linarith
    · intro h x hx
      have h1 : -v * x⁻¹ - f x⁻¹ ≤ -u := h x⁻¹ (inv_pos.mpr hx)
      have h2 := mul_le_mul_of_nonneg_left h1 hx.le
      have e : x * (-v * x⁻¹ - f x⁻¹) = -v - x * f x⁻¹ := by
        linear_combination (-v) * (mul_inv_cancel₀ hx.ne')
      show u * x - x * f x⁻¹ ≤ v
      linarith
