import OMAStatements.S_mo_330905
import Mathlib

/-!
# MathOverflow 330905 (Ehud Meir's double contour integral is rational in `x`)

We apply the residue theorem twice, as suggested in the question itself, but in a form that
only needs Mathlib's circle-integral lemmas: for fixed `b` on the circle the integrand is
written (`pfA`) as an explicit partial-fraction sum of terms `k * (z - p)⁻¹`,
`k * ((z - p) ^ 2)⁻¹` (poles `x, b x, x / b` inside the circle) and `k * (1 - z t)⁻¹`,
`k * ((1 - z t) ^ 2)⁻¹` (poles outside). Each such term integrates to `2πi k`, `0`, `0`, `0`.
The inner integral is `2πi · Fb b x` with `Fb` rational; the same decomposition in `b`
(`pfB`, poles `x, x², -x` inside) gives
`(2πi)² (x¹⁰ - x⁸ - x⁷ + 2x⁶ + 2x⁵ + 2x⁴ - x³ - x² + 1) / ((1-x)⁶ (1+x)⁶ (x²+1)² (x²+x+1)³)`.
The partial fractions were found with a computer algebra system and are checked here by
`field_simp; ring`. The question has no answers on MathOverflow.
-/

namespace OMA.MO330905

open Complex Metric

lemma sub_ne_of_norm_lt {u v : ℂ} (h : ‖v‖ < ‖u‖) : u - v ≠ 0 := by
  intro h'; rw [sub_eq_zero] at h'; rw [h'] at h; exact lt_irrefl _ h

lemma ci_add {f g : ℂ → ℂ} (hf : CircleIntegrable f 0 (99 / 100 : ℝ))
    (hg : CircleIntegrable g 0 (99 / 100 : ℝ)) :
    CircleIntegrable (fun z => f z + g z) 0 (99 / 100 : ℝ) := hf.add hg

lemma ci_in1 (k p : ℂ) (hp : ‖p‖ < 99 / 100) :
    CircleIntegrable (fun z => k * (z - p)⁻¹) 0 (99 / 100 : ℝ) := by
  refine ContinuousOn.circleIntegrable (by norm_num) ?_
  refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ ?_)
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  exact sub_ne_of_norm_lt (by simp only [id]; rw [hz]; exact hp)

lemma ci_in2 (k p : ℂ) (hp : ‖p‖ < 99 / 100) :
    CircleIntegrable (fun z => k * ((z - p) ^ 2)⁻¹) 0 (99 / 100 : ℝ) := by
  refine ContinuousOn.circleIntegrable (by norm_num) ?_
  refine continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).pow 2).inv₀ ?_)
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  exact pow_ne_zero _ (sub_ne_of_norm_lt (by simp only [id]; rw [hz]; exact hp))

lemma one_sub_ne {z t : ℂ} (hz : ‖z‖ ≤ 99 / 100) (ht : ‖t‖ < 1) : 1 - z * t ≠ 0 := by
  refine sub_ne_of_norm_lt ?_
  rw [norm_mul, norm_one]
  calc ‖z‖ * ‖t‖ ≤ 99 / 100 * 1 := mul_le_mul hz ht.le (norm_nonneg _) (by norm_num)
    _ < 1 := by norm_num

lemma ci_out1 (k t : ℂ) (ht : ‖t‖ < 1) :
    CircleIntegrable (fun z => k * (1 - z * t)⁻¹) 0 (99 / 100 : ℝ) := by
  refine ContinuousOn.circleIntegrable (by norm_num) ?_
  refine continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀ ?_)
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  exact one_sub_ne hz.le ht

lemma ci_out2 (k t : ℂ) (ht : ‖t‖ < 1) :
    CircleIntegrable (fun z => k * ((1 - z * t) ^ 2)⁻¹) 0 (99 / 100 : ℝ) := by
  refine ContinuousOn.circleIntegrable (by norm_num) ?_
  refine continuousOn_const.mul
    (((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).pow 2).inv₀ ?_)
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  exact pow_ne_zero _ (one_sub_ne hz.le ht)

lemma int_in1 (k p : ℂ) (hp : ‖p‖ < 99 / 100) :
    (∮ z in C(0, (99 / 100 : ℝ)), k * (z - p)⁻¹) = k * (2 * (Real.pi : ℂ) * I) := by
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball]
  simpa using hp

lemma int_in2 (k p : ℂ) :
    (∮ z in C(0, (99 / 100 : ℝ)), k * ((z - p) ^ 2)⁻¹) = 0 := by
  rw [circleIntegral.integral_const_mul]
  have h := circleIntegral.integral_sub_zpow_of_ne (n := -2) (by norm_num) 0 p (99 / 100 : ℝ)
  have e : (fun z : ℂ => ((z - p) ^ 2)⁻¹) = fun z => (z - p) ^ (-2 : ℤ) := by
    funext z; rw [zpow_neg, zpow_ofNat]
  rw [e, h, mul_zero]

lemma int_out_gen (k t : ℂ) (n : ℕ) (ht : ‖t‖ < 1) :
    (∮ z in C(0, (99 / 100 : ℝ)), k * ((1 - z * t) ^ n)⁻¹) = 0 := by
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
    Set.countable_empty ?_ ?_
  · refine continuousOn_const.mul
      (((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).pow n).inv₀ ?_)
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact pow_ne_zero _ (one_sub_ne hz ht)
  · intro z hz
    have hz' : ‖z‖ ≤ 99 / 100 := by
      have := hz.1; rw [mem_ball_zero_iff] at this; exact this.le
    refine (differentiableAt_const _).mul (DifferentiableAt.inv ?_ (pow_ne_zero _ (one_sub_ne hz' ht)))
    exact ((differentiableAt_const _).sub (differentiableAt_id.mul (differentiableAt_const _))).pow n

lemma int_out1 (k t : ℂ) (ht : ‖t‖ < 1) :
    (∮ z in C(0, (99 / 100 : ℝ)), k * (1 - z * t)⁻¹) = 0 := by
  simpa using int_out_gen k t 1 ht

lemma int_out2 (k t : ℂ) (ht : ‖t‖ < 1) :
    (∮ z in C(0, (99 / 100 : ℝ)), k * ((1 - z * t) ^ 2)⁻¹) = 0 :=
  int_out_gen k t 2 ht

lemma integrand_eq (a b x : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (h1 : 1 - a * b * x ≠ 0)
    (h2 : b - a * x ≠ 0) (h3 : a - b * x ≠ 0) (h4 : a * b - x ≠ 0) (h5 : 1 - a * x ≠ 0)
    (h6 : a - x ≠ 0) (h7 : 1 - b * x ≠ 0) (h8 : b - x ≠ 0) :
    OMA.S_mo_330905.integrand a b x = a ^ 3 * (1 - a) * b ^ 3 * (1 - b) /
      ((1 - a * b * x) * (b - a * x) * (a - b * x) * (a * b - x) * (1 - a * x) ^ 2 *
        (a - x) ^ 2 * (1 - b * x) ^ 2 * (b - x) ^ 2) := by
  have e1 : 1 - a * b⁻¹ * x = (b - a * x) / b := by field_simp
  have e2 : 1 - a⁻¹ * b * x = (a - b * x) / a := by field_simp
  have e3 : 1 - a⁻¹ * b⁻¹ * x = (a * b - x) / (a * b) := by field_simp
  have e4 : 1 - a⁻¹ * x = (a - x) / a := by field_simp
  have e5 : 1 - b⁻¹ * x = (b - x) / b := by field_simp
  have e6 : a⁻¹ - 1 = (1 - a) / a := by field_simp
  have e7 : b⁻¹ - 1 = (1 - b) / b := by field_simp
  rw [OMA.S_mo_330905.integrand, e1, e2, e3, e4, e5, e6, e7]
  field_simp

noncomputable def Fb (b x : ℂ) : ℂ :=
  ((1 - b) * (b)^3 * (b^2*x^3 + b*x^6 + b*x^4 + 2*b*x^3 + b*x^2 + b + x^3) / ((1 - x) * (1 + x)^3 * (b + x) * (1 + b * x) * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2 * (1 - b * x ^ 2)^2))

noncomputable def Rx (x : ℂ) : ℂ :=
  ((x^10 - x^8 - x^7 + 2*x^6 + 2*x^5 + 2*x^4 - x^3 - x^2 + 1) / ((1 - x)^6 * (1 + x)^6 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3))

lemma pfA (z b x : ℂ) (hz0 : z ≠ 0) (hb0 : b ≠ 0) (f1 : b - x ≠ 0) (f2 : b - x ^ 2 ≠ 0) (f3 : 1 - b ≠ 0) (f4 : 1 - x ≠ 0) (f5 : 1 + x ≠ 0) (f6 : 1 - b * x ≠ 0) (f7 : 1 + b * x ≠ 0) (f8 : 1 - b * x ^ 2 ≠ 0) (f9 : 1 + b ≠ 0) (f10 : b + x ≠ 0)
    (g1 : 1 - z * b * x ≠ 0) (g2 : b - z * x ≠ 0) (g3 : z - b * x ≠ 0) (g4 : z * b - x ≠ 0) (g5 : 1 - z * x ≠ 0) (g6 : z - x ≠ 0) (g7 : z - x / b ≠ 0) (g8 : 1 - z * (x / b) ≠ 0) (g9 : 1 - z * (b * x) ≠ 0) :
    z ^ 3 * (1 - z) * b ^ 3 * (1 - b) / ((1 - z * b * x) * (b - z * x) * (z - b * x) * (z * b - x) * (1 - z * x) ^ 2 * (z - x) ^ 2 * (1 - b * x) ^ 2 * (b - x) ^ 2) =
      ((b)^3 * (b^2*x^2 + b*x^5 - b*x - 2*b + x^2) / ((1 - b) * (1 - x) * (1 + x)^3 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2 * (1 - b * x ^ 2)^2)) * (z - (x))⁻¹ + (-((x) * (b)^3) / ((1 - b) * (1 - x) * (1 + x)^2 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2) * (1 - b * x ^ 2))) * ((z - (x)) ^ 2)⁻¹ + (-((b)^5) / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (1 + b * x) * (b - x)^2 * (1 - b * x)^2 * (1 - b * x ^ 2)^2)) * (z - (b*x))⁻¹ + ((b)^4 / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (b + x) * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2)) * (z - (x/b))⁻¹ + (-((b)^3 * (-b^2*x^3 + 2*b*x^5 + b*x^4 - b - x^3)) / ((1 - b) * (1 - x) * (1 + x)^3 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2 * (1 - b * x ^ 2)^2)) * (1 - z * (x))⁻¹ + ((b)^3 / ((1 - b) * (1 - x) * (1 + x)^2 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2) * (1 - b * x ^ 2))) * ((1 - z * (x)) ^ 2)⁻¹ + ((b)^5 / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (1 + b * x) * (b - x)^2 * (1 - b * x)^2 * (1 - b * x ^ 2)^2)) * (1 - z * (b*x))⁻¹ + (-((b)^4) / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (b + x) * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2)) * (1 - z * (x/b))⁻¹ := by
  field_simp
  ring

lemma sumA (b x : ℂ) (hb0 : b ≠ 0) (f1 : b - x ≠ 0) (f2 : b - x ^ 2 ≠ 0) (f3 : 1 - b ≠ 0) (f4 : 1 - x ≠ 0) (f5 : 1 + x ≠ 0) (f6 : 1 - b * x ≠ 0) (f7 : 1 + b * x ≠ 0) (f8 : 1 - b * x ^ 2 ≠ 0) (f9 : 1 + b ≠ 0) (f10 : b + x ≠ 0) :
    ((b)^3 * (b^2*x^2 + b*x^5 - b*x - 2*b + x^2) / ((1 - b) * (1 - x) * (1 + x)^3 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2 * (1 - b * x ^ 2)^2)) * (2 * (Real.pi : ℂ) * I) + (-((b)^5) / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (1 + b * x) * (b - x)^2 * (1 - b * x)^2 * (1 - b * x ^ 2)^2)) * (2 * (Real.pi : ℂ) * I) + ((b)^4 / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (b + x) * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2)) * (2 * (Real.pi : ℂ) * I) =
      2 * (Real.pi : ℂ) * I * Fb b x := by
  unfold Fb
  field_simp
  ring


set_option maxRecDepth 100000 in
lemma pfB (z x : ℂ) (hz0 : z ≠ 0) (f1 : z - x ≠ 0) (f2 : z - x ^ 2 ≠ 0) (f3 : 1 - z ≠ 0) (f4 : 1 - x ≠ 0) (f5 : 1 + x ≠ 0) (f6 : 1 - z * x ≠ 0) (f7 : 1 + z * x ≠ 0) (f8 : 1 - z * x ^ 2 ≠ 0) (f9 : 1 + z ≠ 0) (f10 : z + x ≠ 0) (e1 : x ^ 2 + 1 ≠ 0) (e2 : x ^ 2 + x + 1 ≠ 0)
    (h1 : z - x ≠ 0) (h2 : z - x ^ 2 ≠ 0) (h3 : z - -x ≠ 0) (h4 : 1 - z * -x ≠ 0) :
    Fb z x = ((x^12 - 5*x^11 - 9*x^10 - 22*x^9 - 33*x^8 - 53*x^7 - 48*x^6 - 47*x^5 - 23*x^4 - 14*x^3 - 3*x^2 - 3*x + 3) / (4 * (1 + x)^6 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (z - (x))⁻¹ + ((x) * (x^6 + 2*x^4 + 2*x^3 + 2*x^2 + 1) / (2 * (1 + x)^5 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((z - (x)) ^ 2)⁻¹ + ((x)^3 * (3*x^6 + 3*x^5 + 6*x^4 + 5*x^3 + 7*x^2 + 4*x + 4) / ((1 + x)^5 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (z - (x^2))⁻¹ + ((x)^5 / ((1 + x)^4 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((z - (x^2)) ^ 2)⁻¹ + (1 / (4 * (1 - x)^2 * (1 + x)^5 * (x ^ 2 + 1)^2)) * (z - (-x))⁻¹ + (-((3*x^12 - 3*x^11 - 3*x^10 - 14*x^9 - 23*x^8 - 47*x^7 - 48*x^6 - 53*x^5 - 33*x^4 - 22*x^3 - 9*x^2 - 5*x + 1)) / (4 * (1 + x)^6 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (1 - z * (x))⁻¹ + (-((x^6 + 2*x^4 + 2*x^3 + 2*x^2 + 1)) / (2 * (1 + x)^5 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((1 - z * (x)) ^ 2)⁻¹ + ((-1) / (4 * (1 - x)^2 * (1 + x)^5 * (x ^ 2 + 1)^2)) * (1 - z * (-x))⁻¹ + (-((x)^3 * (4*x^6 + 4*x^5 + 7*x^4 + 5*x^3 + 6*x^2 + 3*x + 3)) / ((1 + x)^5 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (1 - z * (x^2))⁻¹ + (-((x)^3) / ((1 + x)^4 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((1 - z * (x^2)) ^ 2)⁻¹ := by
  unfold Fb
  rw [show z - -x = z + x by ring, show 1 - z * -x = 1 + z * x by ring]
  have e3 : x * (x + 1) + 1 ≠ 0 := by rw [show x * (x + 1) + 1 = x ^ 2 + x + 1 by ring]; exact e2
  field_simp
  ring

lemma sumB (x : ℂ) (f4 : 1 - x ≠ 0) (f5 : 1 + x ≠ 0) (e1 : x ^ 2 + 1 ≠ 0) (e2 : x ^ 2 + x + 1 ≠ 0) :
    ((x^12 - 5*x^11 - 9*x^10 - 22*x^9 - 33*x^8 - 53*x^7 - 48*x^6 - 47*x^5 - 23*x^4 - 14*x^3 - 3*x^2 - 3*x + 3) / (4 * (1 + x)^6 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (2 * (Real.pi : ℂ) * I) + ((x)^3 * (3*x^6 + 3*x^5 + 6*x^4 + 5*x^3 + 7*x^2 + 4*x + 4) / ((1 + x)^5 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (2 * (Real.pi : ℂ) * I) + (1 / (4 * (1 - x)^2 * (1 + x)^5 * (x ^ 2 + 1)^2)) * (2 * (Real.pi : ℂ) * I) =
      2 * (Real.pi : ℂ) * I * Rx x := by
  unfold Rx
  have e3 : x * (x + 1) + 1 ≠ 0 := by rw [show x * (x + 1) + 1 = x ^ 2 + x + 1 by ring]; exact e2
  field_simp
  ring

lemma add_ne_of_norm_lt {u v : ℂ} (h : ‖v‖ < ‖u‖) : u + v ≠ 0 := by
  have := sub_ne_of_norm_lt (u := u) (v := -v) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at this

lemma stageA (b x : ℂ) (hb : ‖b‖ = 99 / 100) (hx : ‖x‖ < 1 / 10) :
    (∮ z in C(0, (99 / 100 : ℝ)), OMA.S_mo_330905.integrand z b x) = 2 * (Real.pi : ℂ) * I * Fb b x := by
  have hxn := norm_nonneg x
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb; norm_num at hb
  have nxb : ‖x / b‖ < 1 / 9 := by rw [norm_div, hb, div_lt_iff₀ (by norm_num)]; linarith
  have f1 : b - x ≠ 0 := sub_ne_of_norm_lt (by rw [hb]; linarith)
  have f2 : b - x ^ 2 ≠ 0 := sub_ne_of_norm_lt (by rw [hb, norm_pow]; nlinarith)
  have f3 : 1 - b ≠ 0 := sub_ne_of_norm_lt (by rw [hb, norm_one]; norm_num)
  have f4 : 1 - x ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one]; linarith)
  have f5 : 1 + x ≠ 0 := add_ne_of_norm_lt (by rw [norm_one]; linarith)
  have f6 : 1 - b * x ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one, norm_mul, hb]; nlinarith)
  have f7 : 1 + b * x ≠ 0 := add_ne_of_norm_lt (by rw [norm_one, norm_mul, hb]; nlinarith)
  have f8 : 1 - b * x ^ 2 ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one, norm_mul, norm_pow, hb]; nlinarith)
  have f9 : 1 + b ≠ 0 := add_ne_of_norm_lt (by rw [norm_one, hb]; norm_num)
  have f10 : b + x ≠ 0 := add_ne_of_norm_lt (by rw [hb]; linarith)
  have px : ‖x‖ < 99 / 100 := by linarith
  have tx : ‖x‖ < 1 := by linarith
  have pbx : ‖b * x‖ < 99 / 100 := by simp only [norm_mul, norm_pow, norm_neg, norm_one, hb]; nlinarith [norm_nonneg x, nxb, hx]
  have tbx : ‖b * x‖ < 1 := by simp only [norm_mul, norm_pow, norm_neg, norm_one, hb]; nlinarith [norm_nonneg x, nxb, hx]
  have pxb : ‖x / b‖ < 99 / 100 := by linarith
  have txb : ‖x / b‖ < 1 := by linarith
  have key : Set.EqOn (fun z => OMA.S_mo_330905.integrand z b x)
      (fun z : ℂ => ((b)^3 * (b^2*x^2 + b*x^5 - b*x - 2*b + x^2) / ((1 - b) * (1 - x) * (1 + x)^3 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2 * (1 - b * x ^ 2)^2)) * (z - (x))⁻¹ + (-((x) * (b)^3) / ((1 - b) * (1 - x) * (1 + x)^2 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2) * (1 - b * x ^ 2))) * ((z - (x)) ^ 2)⁻¹ + (-((b)^5) / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (1 + b * x) * (b - x)^2 * (1 - b * x)^2 * (1 - b * x ^ 2)^2)) * (z - (b*x))⁻¹ + ((b)^4 / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (b + x) * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2)) * (z - (x/b))⁻¹ + (-((b)^3 * (-b^2*x^3 + 2*b*x^5 + b*x^4 - b - x^3)) / ((1 - b) * (1 - x) * (1 + x)^3 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2 * (1 - b * x ^ 2)^2)) * (1 - z * (x))⁻¹ + ((b)^3 / ((1 - b) * (1 - x) * (1 + x)^2 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2) * (1 - b * x ^ 2))) * ((1 - z * (x)) ^ 2)⁻¹ + ((b)^5 / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (1 + b * x) * (b - x)^2 * (1 - b * x)^2 * (1 - b * x ^ 2)^2)) * (1 - z * (b*x))⁻¹ + (-((b)^4) / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (b + x) * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2)) * (1 - z * (x/b))⁻¹) (sphere (0 : ℂ) (99 / 100 : ℝ)) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    have g1 : 1 - z * b * x ≠ 0 := sub_ne_of_norm_lt (by simp only [norm_mul, norm_one, hz, hb]; nlinarith)
    have g2 : b - z * x ≠ 0 := sub_ne_of_norm_lt (by simp only [norm_mul, hz, hb]; nlinarith)
    have g3 : z - b * x ≠ 0 := sub_ne_of_norm_lt (by simp only [norm_mul, hz, hb]; nlinarith)
    have g4 : z * b - x ≠ 0 := sub_ne_of_norm_lt (by simp only [norm_mul, hz, hb]; nlinarith)
    have g5 : 1 - z * x ≠ 0 := sub_ne_of_norm_lt (by simp only [norm_mul, norm_one, hz]; nlinarith)
    have g6 : z - x ≠ 0 := sub_ne_of_norm_lt (by rw [hz]; linarith)
    have g7 : z - x / b ≠ 0 := sub_ne_of_norm_lt (by rw [hz]; linarith)
    have g8 : 1 - z * (x / b) ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one, norm_mul, hz]; nlinarith [norm_nonneg (x / b)])
    have g9 : 1 - z * (b * x) ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one, norm_mul, hz]; nlinarith [norm_nonneg (b * x)])
    beta_reduce
    rw [integrand_eq z b x hz0 hb0 g1 g2 g3 g4 g5 g6 f6 f1]
    exact pfA z b x hz0 hb0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 g1 g2 g3 g4 g5 g6 g7 g8 g9
  rw [circleIntegral.integral_congr (by norm_num) key]
  have i1 : CircleIntegrable (fun z : ℂ => ((b)^3 * (b^2*x^2 + b*x^5 - b*x - 2*b + x^2) / ((1 - b) * (1 - x) * (1 + x)^3 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2 * (1 - b * x ^ 2)^2)) * (z - (x))⁻¹) 0 (99 / 100 : ℝ) := ci_in1 _ _ px
  have i2 : CircleIntegrable (fun z : ℂ => (-((x) * (b)^3) / ((1 - b) * (1 - x) * (1 + x)^2 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2) * (1 - b * x ^ 2))) * ((z - (x)) ^ 2)⁻¹) 0 (99 / 100 : ℝ) := ci_in2 _ _ px
  have i3 : CircleIntegrable (fun z : ℂ => (-((b)^5) / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (1 + b * x) * (b - x)^2 * (1 - b * x)^2 * (1 - b * x ^ 2)^2)) * (z - (b*x))⁻¹) 0 (99 / 100 : ℝ) := ci_in1 _ _ pbx
  have i4 : CircleIntegrable (fun z : ℂ => ((b)^4 / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (b + x) * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2)) * (z - (x/b))⁻¹) 0 (99 / 100 : ℝ) := ci_in1 _ _ pxb
  have i5 : CircleIntegrable (fun z : ℂ => (-((b)^3 * (-b^2*x^3 + 2*b*x^5 + b*x^4 - b - x^3)) / ((1 - b) * (1 - x) * (1 + x)^3 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2 * (1 - b * x ^ 2)^2)) * (1 - z * (x))⁻¹) 0 (99 / 100 : ℝ) := ci_out1 _ _ tx
  have i6 : CircleIntegrable (fun z : ℂ => ((b)^3 / ((1 - b) * (1 - x) * (1 + x)^2 * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2) * (1 - b * x ^ 2))) * ((1 - z * (x)) ^ 2)⁻¹) 0 (99 / 100 : ℝ) := ci_out2 _ _ tx
  have i7 : CircleIntegrable (fun z : ℂ => ((b)^5 / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (1 + b * x) * (b - x)^2 * (1 - b * x)^2 * (1 - b * x ^ 2)^2)) * (1 - z * (b*x))⁻¹) 0 (99 / 100 : ℝ) := ci_out1 _ _ tbx
  have i8 : CircleIntegrable (fun z : ℂ => (-((b)^4) / ((1 - x) * (1 + b) * (1 + x) * (1 - b)^2 * (b + x) * (b - x)^2 * (1 - b * x)^2 * (b - x ^ 2)^2)) * (1 - z * (x/b))⁻¹) 0 (99 / 100 : ℝ) := ci_out1 _ _ txb
  have s1 := i1
  have s2 := ci_add s1 i2
  have s3 := ci_add s2 i3
  have s4 := ci_add s3 i4
  have s5 := ci_add s4 i5
  have s6 := ci_add s5 i6
  have s7 := ci_add s6 i7
  have s8 := ci_add s7 i8
  rw [circleIntegral.integral_add s7 i8, circleIntegral.integral_add s6 i7, circleIntegral.integral_add s5 i6, circleIntegral.integral_add s4 i5, circleIntegral.integral_add s3 i4, circleIntegral.integral_add s2 i3, circleIntegral.integral_add s1 i2]
  rw [int_in1 _ _ px, int_in2, int_in1 _ _ pbx, int_in1 _ _ pxb, int_out1 _ _ tx, int_out2 _ _ tx, int_out1 _ _ tbx, int_out1 _ _ txb]
  rw [← sumA b x hb0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10]
  ring

lemma stageB (x : ℂ) (hx : ‖x‖ < 1 / 10) :
    (∮ z in C(0, (99 / 100 : ℝ)), 2 * (Real.pi : ℂ) * I * Fb z x) =
      (2 * (Real.pi : ℂ) * I) ^ 2 * Rx x := by
  have hxn := norm_nonneg x
  have f4 : 1 - x ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one]; linarith)
  have f5 : 1 + x ≠ 0 := add_ne_of_norm_lt (by rw [norm_one]; linarith)
  have e1 : x ^ 2 + 1 ≠ 0 := by
    rw [add_comm]; exact add_ne_of_norm_lt (by rw [norm_one, norm_pow]; nlinarith)
  have e2 : x ^ 2 + x + 1 ≠ 0 := by
    have h : ‖x ^ 2 + x‖ < ‖(1 : ℂ)‖ := by
      rw [norm_one]
      calc ‖x ^ 2 + x‖ ≤ ‖x ^ 2‖ + ‖x‖ := norm_add_le _ _
        _ < 1 := by rw [norm_pow]; nlinarith
    have := add_ne_of_norm_lt h
    rwa [show (1 : ℂ) + (x ^ 2 + x) = x ^ 2 + x + 1 by ring] at this
  have px : ‖x‖ < 99 / 100 := by linarith
  have tx : ‖x‖ < 1 := by linarith
  have px2 : ‖x ^ 2‖ < 99 / 100 := by rw [norm_pow]; nlinarith
  have tx2 : ‖x ^ 2‖ < 1 := by linarith
  have pnx : ‖-x‖ < 99 / 100 := by rw [norm_neg]; linarith
  have tnx : ‖-x‖ < 1 := by linarith
  rw [circleIntegral.integral_const_mul]
  have key : Set.EqOn (fun z => Fb z x)
      (fun z : ℂ => ((x^12 - 5*x^11 - 9*x^10 - 22*x^9 - 33*x^8 - 53*x^7 - 48*x^6 - 47*x^5 - 23*x^4 - 14*x^3 - 3*x^2 - 3*x + 3) / (4 * (1 + x)^6 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (z - (x))⁻¹ + ((x) * (x^6 + 2*x^4 + 2*x^3 + 2*x^2 + 1) / (2 * (1 + x)^5 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((z - (x)) ^ 2)⁻¹ + ((x)^3 * (3*x^6 + 3*x^5 + 6*x^4 + 5*x^3 + 7*x^2 + 4*x + 4) / ((1 + x)^5 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (z - (x^2))⁻¹ + ((x)^5 / ((1 + x)^4 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((z - (x^2)) ^ 2)⁻¹ + (1 / (4 * (1 - x)^2 * (1 + x)^5 * (x ^ 2 + 1)^2)) * (z - (-x))⁻¹ + (-((3*x^12 - 3*x^11 - 3*x^10 - 14*x^9 - 23*x^8 - 47*x^7 - 48*x^6 - 53*x^5 - 33*x^4 - 22*x^3 - 9*x^2 - 5*x + 1)) / (4 * (1 + x)^6 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (1 - z * (x))⁻¹ + (-((x^6 + 2*x^4 + 2*x^3 + 2*x^2 + 1)) / (2 * (1 + x)^5 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((1 - z * (x)) ^ 2)⁻¹ + ((-1) / (4 * (1 - x)^2 * (1 + x)^5 * (x ^ 2 + 1)^2)) * (1 - z * (-x))⁻¹ + (-((x)^3 * (4*x^6 + 4*x^5 + 7*x^4 + 5*x^3 + 6*x^2 + 3*x + 3)) / ((1 + x)^5 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (1 - z * (x^2))⁻¹ + (-((x)^3) / ((1 + x)^4 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((1 - z * (x^2)) ^ 2)⁻¹) (sphere (0 : ℂ) (99 / 100 : ℝ)) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    have k1 : z - x ≠ 0 := sub_ne_of_norm_lt (by rw [hz]; linarith)
    have k2 : z - x ^ 2 ≠ 0 := sub_ne_of_norm_lt (by rw [hz]; linarith)
    have k3 : 1 - z ≠ 0 := sub_ne_of_norm_lt (by rw [hz, norm_one]; norm_num)
    have k6 : 1 - z * x ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one, norm_mul, hz]; nlinarith)
    have k7 : 1 + z * x ≠ 0 := add_ne_of_norm_lt (by rw [norm_one, norm_mul, hz]; nlinarith)
    have k8 : 1 - z * x ^ 2 ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one, norm_mul, hz]; nlinarith)
    have k9 : 1 + z ≠ 0 := add_ne_of_norm_lt (by rw [norm_one, hz]; norm_num)
    have k10 : z + x ≠ 0 := add_ne_of_norm_lt (by rw [hz]; linarith)
    have k11 : z - -x ≠ 0 := sub_ne_of_norm_lt (by rw [hz]; linarith)
    have k12 : 1 - z * -x ≠ 0 := sub_ne_of_norm_lt (by rw [norm_one, norm_mul, hz]; nlinarith)
    exact pfB z x hz0 k1 k2 k3 f4 f5 k6 k7 k8 k9 k10 e1 e2 k1 k2 k11 k12
  rw [circleIntegral.integral_congr (by norm_num) key]
  have i1 : CircleIntegrable (fun z : ℂ => ((x^12 - 5*x^11 - 9*x^10 - 22*x^9 - 33*x^8 - 53*x^7 - 48*x^6 - 47*x^5 - 23*x^4 - 14*x^3 - 3*x^2 - 3*x + 3) / (4 * (1 + x)^6 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (z - (x))⁻¹) 0 (99 / 100 : ℝ) := ci_in1 _ _ px
  have i2 : CircleIntegrable (fun z : ℂ => ((x) * (x^6 + 2*x^4 + 2*x^3 + 2*x^2 + 1) / (2 * (1 + x)^5 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((z - (x)) ^ 2)⁻¹) 0 (99 / 100 : ℝ) := ci_in2 _ _ px
  have i3 : CircleIntegrable (fun z : ℂ => ((x)^3 * (3*x^6 + 3*x^5 + 6*x^4 + 5*x^3 + 7*x^2 + 4*x + 4) / ((1 + x)^5 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (z - (x^2))⁻¹) 0 (99 / 100 : ℝ) := ci_in1 _ _ px2
  have i4 : CircleIntegrable (fun z : ℂ => ((x)^5 / ((1 + x)^4 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((z - (x^2)) ^ 2)⁻¹) 0 (99 / 100 : ℝ) := ci_in2 _ _ px2
  have i5 : CircleIntegrable (fun z : ℂ => (1 / (4 * (1 - x)^2 * (1 + x)^5 * (x ^ 2 + 1)^2)) * (z - (-x))⁻¹) 0 (99 / 100 : ℝ) := ci_in1 _ _ pnx
  have i6 : CircleIntegrable (fun z : ℂ => (-((3*x^12 - 3*x^11 - 3*x^10 - 14*x^9 - 23*x^8 - 47*x^7 - 48*x^6 - 53*x^5 - 33*x^4 - 22*x^3 - 9*x^2 - 5*x + 1)) / (4 * (1 + x)^6 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (1 - z * (x))⁻¹) 0 (99 / 100 : ℝ) := ci_out1 _ _ tx
  have i7 : CircleIntegrable (fun z : ℂ => (-((x^6 + 2*x^4 + 2*x^3 + 2*x^2 + 1)) / (2 * (1 + x)^5 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((1 - z * (x)) ^ 2)⁻¹) 0 (99 / 100 : ℝ) := ci_out2 _ _ tx
  have i8 : CircleIntegrable (fun z : ℂ => ((-1) / (4 * (1 - x)^2 * (1 + x)^5 * (x ^ 2 + 1)^2)) * (1 - z * (-x))⁻¹) 0 (99 / 100 : ℝ) := ci_out1 _ _ tnx
  have i9 : CircleIntegrable (fun z : ℂ => (-((x)^3 * (4*x^6 + 4*x^5 + 7*x^4 + 5*x^3 + 6*x^2 + 3*x + 3)) / ((1 + x)^5 * (1 - x)^7 * (x ^ 2 + 1)^2 * (x ^ 2 + x + 1)^3)) * (1 - z * (x^2))⁻¹) 0 (99 / 100 : ℝ) := ci_out1 _ _ tx2
  have i10 : CircleIntegrable (fun z : ℂ => (-((x)^3) / ((1 + x)^4 * (1 - x)^6 * (x ^ 2 + 1) * (x ^ 2 + x + 1)^2)) * ((1 - z * (x^2)) ^ 2)⁻¹) 0 (99 / 100 : ℝ) := ci_out2 _ _ tx2
  have s1 := i1
  have s2 := ci_add s1 i2
  have s3 := ci_add s2 i3
  have s4 := ci_add s3 i4
  have s5 := ci_add s4 i5
  have s6 := ci_add s5 i6
  have s7 := ci_add s6 i7
  have s8 := ci_add s7 i8
  have s9 := ci_add s8 i9
  have s10 := ci_add s9 i10
  rw [circleIntegral.integral_add s9 i10, circleIntegral.integral_add s8 i9, circleIntegral.integral_add s7 i8, circleIntegral.integral_add s6 i7, circleIntegral.integral_add s5 i6, circleIntegral.integral_add s4 i5, circleIntegral.integral_add s3 i4, circleIntegral.integral_add s2 i3, circleIntegral.integral_add s1 i2]
  rw [int_in1 _ _ px, int_in2, int_in1 _ _ px2, int_in2, int_in1 _ _ pnx, int_out1 _ _ tx, int_out2 _ _ tx, int_out1 _ _ tnx, int_out1 _ _ tx2, int_out2 _ _ tx2]
  rw [show (2 * (Real.pi : ℂ) * I) ^ 2 * Rx x = 2 * (Real.pi : ℂ) * I * (2 * (Real.pi : ℂ) * I * Rx x) by ring,
    ← sumB x f4 f5 e1 e2]
  ring

end OMA.MO330905

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_330905.main := by
  refine ⟨Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ 2) *
      (X ^ 10 - X ^ 8 - X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 - X ^ 3 - X ^ 2 + 1),
    (1 - X) ^ 6 * (1 + X) ^ 6 * (X ^ 2 + 1) ^ 2 * (X ^ 2 + X + 1) ^ 3, ?_⟩
  intro x hx
  have hxn := norm_nonneg x
  have f4 : 1 - x ≠ 0 := OMA.MO330905.sub_ne_of_norm_lt (by rw [norm_one]; linarith)
  have f5 : 1 + x ≠ 0 := OMA.MO330905.add_ne_of_norm_lt (by rw [norm_one]; linarith)
  have e1 : x ^ 2 + 1 ≠ 0 := by
    rw [add_comm]; exact OMA.MO330905.add_ne_of_norm_lt (by rw [norm_one, norm_pow]; nlinarith)
  have e2 : x ^ 2 + x + 1 ≠ 0 := by
    have h : ‖x ^ 2 + x‖ < ‖(1 : ℂ)‖ := by
      rw [norm_one]
      calc ‖x ^ 2 + x‖ ≤ ‖x ^ 2‖ + ‖x‖ := norm_add_le _ _
        _ < 1 := by rw [norm_pow]; nlinarith
    have := OMA.MO330905.add_ne_of_norm_lt h
    rwa [show (1 : ℂ) + (x ^ 2 + x) = x ^ 2 + x + 1 by ring] at this
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X, eval_C, eval_ofNat]
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ f4) (pow_ne_zero _ f5))
    (pow_ne_zero _ e1)) (pow_ne_zero _ e2), ?_⟩
  unfold OMA.S_mo_330905.doubleIntegral
  rw [circleIntegral.integral_congr (by norm_num)
      (fun b hb => OMA.MO330905.stageA b x (mem_sphere_zero_iff_norm.mp hb) hx),
    OMA.MO330905.stageB x hx]
  unfold OMA.MO330905.Rx
  ring

