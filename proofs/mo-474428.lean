import OMAStatements.S_mo_474428
import Mathlib

open Real MeasureTheory Set

namespace OMA.S_mo_474428.Pf

/-- the binomial coefficients `(1-y)_n / n!` -/
noncomputable def c (y : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (1 - y) / n.factorial

theorem choose_eq (y : ℝ) (n : ℕ) : Ring.choose (1 - y + n - 1) n = c y n := by
  have h1 : (n.factorial : ℝ) * Ring.choose (1 - y + n - 1) n = (ascPochhammer ℝ n).eval (1 - y) := by
    rw [← nsmul_eq_mul, Ring.choose, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
    congr 1; ring
  rw [c, ← h1]
  field_simp

theorem binom (y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n => c y n * t ^ n) ((1 - t) ^ (y - 1)) := by
  have H := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 - y)
  have hmem : t ∈ Metric.eball (0 : ℝ) 1 := by
    show edist t 0 < 1
    rw [edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact (ENNReal.ofReal_lt_one).mpr ht1
  have := H.hasSum hmem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul] at this
  have hc : (fun n : ℕ => Ring.choose (1 - y + (n : ℝ) - 1) n * t ^ n) = fun n => c y n * t ^ n :=
    funext fun n => by rw [choose_eq]
  have hv : 1 / (1 - t) ^ (1 - y) = (1 - t) ^ (y - 1) := by
    rw [one_div, ← Real.rpow_neg (by linarith)]; congr 1; ring
  rw [hc, hv] at this
  exact this

theorem c_succ (y : ℝ) (n : ℕ) : c y (n + 1) = c y n * ((1 - y + n) / (n + 1)) := by
  unfold c
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

theorem c_stable (y : ℝ) (N : ℕ) (hN : y ≤ N) :
    ∀ k : ℕ, ∃ q : ℝ, 0 ≤ q ∧ c y (N + k) = c y N * q := by
  intro k
  induction k with
  | zero => exact ⟨1, zero_le_one, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq, hc⟩ := ih
    refine ⟨q * ((1 - y + ((N + k : ℕ) : ℝ)) / (((N + k : ℕ) : ℝ) + 1)), ?_, ?_⟩
    · apply mul_nonneg hq
      apply div_nonneg
      · push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      · positivity
    · rw [← add_assoc, c_succ, hc]; ring

theorem partial_le (a : ℕ → ℝ) (A : ℝ) (hA : HasSum a A) (N : ℕ) (hpos : ∀ n ≥ N, 0 ≤ a n)
    (K : ℕ) : ∑ n ∈ Finset.range K, |a n| ≤ A + ∑ n ∈ Finset.range N, 2 * |a n| := by
  have hK : ∑ n ∈ Finset.range K, |a n| ≤ ∑ n ∈ Finset.range (max K N), |a n| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (le_max_left _ _))
      (fun _ _ _ => abs_nonneg _)
  refine hK.trans ?_
  set L := max K N
  have h1 : ∑ n ∈ Finset.range L, a n ≤ A := by
    refine sum_le_hasSum _ (fun i hi => hpos i ?_) hA
    simp only [Finset.mem_range, not_lt] at hi
    exact le_trans (le_max_right _ _) hi
  have h2 : ∑ n ∈ Finset.range L, (|a n| - a n) ≤ ∑ n ∈ Finset.range N, 2 * |a n| := by
    have : ∑ n ∈ Finset.range L, (|a n| - a n) = ∑ n ∈ Finset.range N, (|a n| - a n) := by
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) ?_).symm
      intro i hi hni
      simp only [Finset.mem_range, not_lt] at hni
      rw [abs_of_nonneg (hpos i hni), sub_self]
    rw [this]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [neg_abs_le (a i)]
  have h3 : ∑ n ∈ Finset.range L, |a n| =
      ∑ n ∈ Finset.range L, a n + ∑ n ∈ Finset.range L, (|a n| - a n) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

theorem bound (y : ℝ) : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ K : ℕ,
    ∑ n ∈ Finset.range K, |c y n| * t ^ n ≤ (1 - t) ^ (y - 1) + M := by
  set N := ⌈y⌉₊
  have hN : y ≤ N := Nat.le_ceil y
  set σ : ℝ := if 0 ≤ c y N then 1 else -1
  refine ⟨∑ n ∈ Finset.range N, 2 * |c y n|, fun t ht0 ht1 K => ?_⟩
  have hσ : |σ| = 1 := by by_cases h : 0 ≤ c y N <;> simp [σ, h]
  have hσc : 0 ≤ σ * c y N := by
    by_cases h : 0 ≤ c y N
    · simp [σ, h]
    · simp only [σ, h, if_false]; push Not at h; linarith
  have hA := (binom y t ht0 ht1).mul_left σ
  have hpos : ∀ n ≥ N, 0 ≤ σ * (c y n * t ^ n) := by
    intro n hn
    obtain ⟨q, hq, hc⟩ := c_stable y N hN (n - N)
    rw [Nat.add_sub_cancel' hn] at hc
    rw [hc, ← mul_assoc, ← mul_assoc]
    exact mul_nonneg (mul_nonneg hσc hq) (pow_nonneg ht0 _)
  have hp := partial_le _ _ hA N hpos K
  have e1 : ∀ n, |σ * (c y n * t ^ n)| = |c y n| * t ^ n := by
    intro n; rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
  simp_rw [e1] at hp
  have hrp : 0 ≤ (1 - t) ^ (y - 1) := Real.rpow_nonneg (by linarith) _
  have hσle : σ * (1 - t) ^ (y - 1) ≤ (1 - t) ^ (y - 1) := by
    by_cases h : 0 ≤ c y N <;> simp [σ, h] <;> linarith
  have hM : ∑ n ∈ Finset.range N, 2 * (|c y n| * t ^ n) ≤ ∑ n ∈ Finset.range N, 2 * |c y n| := by
    refine Finset.sum_le_sum fun n _ => ?_
    have : t ^ n ≤ 1 := pow_le_one₀ ht0 ht1.le
    have := abs_nonneg (c y n)
    nlinarith
  linarith

theorem int_rpow (s : ℝ) (hs : -1 < s) : ∫ t in (0 : ℝ)..1, t ^ s = 1 / (s + 1) := by
  rw [integral_rpow (Or.inl hs), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

theorem beta_real_int (a y : ℝ) (ha : 0 < a) (hy : 0 < y) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (y - 1)) volume 0 1 := by
  have h := (Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (y : ℂ))
    (by simpa using ha) (by simpa using hy)).norm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h ⊢
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioo
  have h1 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  simp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, h1,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [ht.2])]
  simp

theorem summable_abs (a y : ℝ) (ha : 0 < a) (hy : 0 < y) :
    Summable (fun n : ℕ => |c y n| / (n + a)) := by
  obtain ⟨M, hM⟩ := bound y
  set g : ℝ → ℝ := fun t => t ^ (a - 1) * (1 - t) ^ (y - 1) + M * t ^ (a - 1)
  have hg : IntervalIntegrable g volume 0 1 :=
    (beta_real_int a y ha hy).add ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M)
  refine summable_of_sum_range_le (c := ∫ t in (0 : ℝ)..1, g t)
    (fun n => div_nonneg (abs_nonneg _) (by positivity)) (fun K => ?_)
  have hi : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ => |c y n| * t ^ ((n : ℝ) + a - 1)) volume 0 1 :=
    fun n => (intervalIntegral.intervalIntegrable_rpow'
      (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)).const_mul _
  have e : ∑ n ∈ Finset.range K, |c y n| / (n + a) =
      ∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.range K, |c y n| * t ^ ((n : ℝ) + a - 1) := by
    rw [intervalIntegral.integral_finsetSum (fun n _ => hi n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul,
      int_rpow _ (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)]
    congr 1; ring_nf
  rw [e]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (by
      have hfun : (fun t : ℝ => ∑ n ∈ Finset.range K, |c y n| * t ^ ((n : ℝ) + a - 1)) =
          ∑ n ∈ Finset.range K, (fun t : ℝ => |c y n| * t ^ ((n : ℝ) + a - 1)) := by
        funext t; simp [Finset.sum_apply]
      rw [hfun]; exact IntervalIntegrable.sum _ (fun n _ => hi n)) hg (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have hsplit : ∀ n : ℕ, |c y n| * t ^ ((n : ℝ) + a - 1) = t ^ (a - 1) * (|c y n| * t ^ n) := by
    intro n
    rw [show (n : ℝ) + a - 1 = (a - 1) + n by ring, Real.rpow_add ht0, Real.rpow_natCast]; ring
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  have := hM t ht0.le ht.2 K
  have hp : 0 ≤ t ^ (a - 1) := Real.rpow_nonneg ht0.le _
  simp only [g]
  nlinarith

theorem ioo_eq (f : ℝ → ℂ) : ∫ t in Ioo (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem main_hasSum (x : ℂ) (y : ℝ) (hx : 0 < x.re) (hy : 0 < y) :
    HasSum (fun n : ℕ => ((c y n : ℝ) : ℂ) * (1 / (x + n))) (Complex.betaIntegral x y) := by
  set F : ℕ → ℝ → ℂ := fun n t => ((c y n : ℝ) : ℂ) * (t : ℂ) ^ (x - 1 + n) with hF
  have hre : ∀ n : ℕ, -1 < (x - 1 + n).re := by
    intro n; simp; have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro n
    have := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) (hre n)).const_mul
      ((c y n : ℝ) : ℂ)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
    exact this
  have hnorm : ∀ n, ∫ t in Ioo (0 : ℝ) 1, ‖F n t‖ = |c y n| / (n + x.re) := by
    intro n
    have e : ∀ t ∈ Ioo (0 : ℝ) 1, ‖F n t‖ = |c y n| * t ^ ((n : ℝ) + x.re - 1) := by
      intro t ht
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      congr 2; simp; ring
    rw [setIntegral_congr_fun measurableSet_Ioo e]
    have := int_rpow ((n : ℝ) + x.re - 1) (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at this
    rw [integral_const_mul, this, show (n:ℝ) + x.re - 1 + 1 = n + x.re by ring]
    ring
  have hsum : Summable fun n => ∫ t in Ioo (0 : ℝ) 1, ‖F n t‖ := by
    simp_rw [hnorm]; exact summable_abs x.re y hx hy
  have H := hasSum_integral_of_summable_integral_norm hint hsum
  have hval : ∀ n : ℕ, ∫ t in Ioo (0 : ℝ) 1, F n t = ((c y n : ℝ) : ℂ) * (1 / (x + n)) := by
    intro n
    rw [ioo_eq, intervalIntegral.integral_const_mul, integral_cpow (Or.inl (hre n))]
    have hne : x - 1 + n + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      have := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      linarith
    rw [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hne, sub_zero]
    congr 1; congr 1; ring
  have hlim : (∫ t in Ioo (0 : ℝ) 1, ∑' n, F n t) = Complex.betaIntegral x y := by
    rw [Complex.betaIntegral, ← ioo_eq]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have hb := (binom y t ht.1.le ht.2)
    have hbc : HasSum (fun n => ((c y n * t ^ n : ℝ) : ℂ)) (((1 - t) ^ (y - 1) : ℝ) : ℂ) :=
      Complex.hasSum_ofReal.mpr hb
    have hbm := hbc.mul_left ((t : ℂ) ^ (x - 1))
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have e1 : ∀ n : ℕ, (t : ℂ) ^ (x - 1) * ((c y n * t ^ n : ℝ) : ℂ) = F n t := by
      intro n
      simp only [hF]
      rw [Complex.cpow_add _ _ ht0, Complex.cpow_natCast]
      push_cast; ring
    simp_rw [e1] at hbm
    rw [hbm.tsum_eq, Complex.ofReal_cpow (by linarith [ht.2])]
    push_cast
    ring_nf
  rw [← hlim]
  simp_rw [← hval]
  exact H

end OMA.S_mo_474428.Pf

open OMA.S_mo_474428.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_474428.main := by
  intro x y hx hy
  have hy' : 0 < ((y : ℂ)).re := by simpa using hy
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hx hy'
  have hne : Complex.Gamma (x + y) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hval : Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y) =
      Complex.betaIntegral x y := by
    rw [hG]; field_simp
  rw [hval]
  have H := main_hasSum x y hx hy
  convert H using 1
  funext n
  have h1 : x + (n : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h2 : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [c]
  push_cast
  field_simp
