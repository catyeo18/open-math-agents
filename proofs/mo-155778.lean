import OMAStatements.S_mo_155778

/-!
# Analytic continuation without ordinary Dirichlet-series convergence

Give opposite real weights to consecutive primes and extend completely
multiplicatively. Bounded prime partial sums continue the logarithm of the
Euler product after summing the higher prime-power terms separately. Ordinary
convergence at 7/8 would impose a linear growth bound on the resulting
continuation along the line with real part 15/16.

The normalized real parts of the prime sums on that line form a family of
continuous linear functionals on the bounded sequences of pair weights.
Cosine averaging and Chebyshev's prime count show that their norms are
unbounded. Banach–Steinhaus gives a single sequence whose prime sum forces
the Euler product to exceed the bound.

Yıldırım A. posed the question at https://mathoverflow.net/questions/155778.
The paired primes and the use of vertical growth follow @strickvl's desk
notes 516018 and 516072. Ralph Furman proposed the related vertical-growth
obstruction at https://mathoverflow.net/questions/365905/convergence-of-euler-product-and-dirichlet-series-in-the-same-half-plane.
-/

namespace Worker3Mo155778

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

theorem norm_cpow_neg_sub_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {s : ℂ}
    {r : ℝ} (hr : 0 < r) (hrs : r ≤ s.re) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (‖s‖ / r) * (x ^ (-r) - y ^ (-r)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs := hr.trans_le hrs
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl _ hs)
  have hder (z : ℝ) (hz : 0 < z) :=
    hasDerivAt_ofReal_cpow_const hz.ne' hs0
  have h01 : (0 : ℝ) ∉ uIcc x y := by
    rw [uIcc_of_le hxy]
    exact fun h ↦ hx0.not_ge h.1
  have hpow : ContinuousOn (fun z : ℝ ↦ z ^ (-r - 1)) (uIcc x y) := by
    intro z hz
    rw [uIcc_of_le hxy] at hz
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le hx0 hz.1).ne')).continuousWithinAt
  calc
    _ = ‖(y : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ := norm_sub_rev _ _
    _ ≤ ∫ z in x..y, ‖s‖ * z ^ (-r - 1) := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le hxy
      · exact fun z hz ↦ (hder z (lt_of_lt_of_le hx0 hz.1)).continuousAt.continuousWithinAt
      · exact fun z hz ↦ (hder z (hx0.trans hz.1)).differentiableAt.differentiableWithinAt
      · filter_upwards with z hz
        rw [(hder z (hx0.trans hz.1)).deriv, norm_mul, norm_neg,
          Complex.norm_cpow_eq_rpow_re_of_pos (hx0.trans hz.1), Complex.sub_re,
          Complex.neg_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (hx.trans hz.1.le) (by linarith)) (norm_nonneg _)
      · exact (hpow.const_mul _).intervalIntegrable
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h01⟩)]
      rw [sub_add_cancel]
      field_simp
      ring

noncomputable def powerDrop (r : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-r) - ((n : ℝ) + 2) ^ (-r)

theorem powerDrop_nonneg {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 ≤ powerDrop r n := by
  apply sub_nonneg.mpr
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hr.le)

theorem hasSum_powerDrop {r : ℝ} (hr : 0 < r) : HasSum (powerDrop r) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (powerDrop_nonneg hr)]
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, powerDrop r n =
      1 - ((N : ℝ) + 1) ^ (-r) := by
    simpa [powerDrop, add_assoc, one_add_one_eq_two] using
      (Finset.sum_range_sub' (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-r)) N)
  simp_rw [hsum]
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop hr).comp htop)

noncomputable def abelTerm (A : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  A n * (((n : ℂ) + 1) ^ (-s) - ((n : ℂ) + 2) ^ (-s))

noncomputable def abelExtension (A : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n, abelTerm A s n

theorem norm_abelTerm_le {A : ℕ → ℂ} {C r : ℝ} (hA : ∀ n, ‖A n‖ ≤ C)
    (hr : 0 < r) {s : ℂ} (hs : r ≤ s.re) (n : ℕ) :
    ‖abelTerm A s n‖ ≤ (C * (‖s‖ / r)) * powerDrop r n := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  have h := norm_cpow_neg_sub_le (x := (n : ℝ) + 1) (y := (n : ℝ) + 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith) hr hs
  push_cast at h
  rw [abelTerm, norm_mul, mul_assoc]
  exact mul_le_mul (hA n) h (norm_nonneg _) hC

theorem summable_norm_abelTerm {A : ℕ → ℂ} {C : ℝ} (hA : ∀ n, ‖A n‖ ≤ C)
    {s : ℂ} (hs : 0 < s.re) : Summable (fun n ↦ ‖abelTerm A s n‖) :=
  ((hasSum_powerDrop hs).summable.mul_left (C * (‖s‖ / s.re))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_abelTerm_le hA hs le_rfl)

theorem norm_abelExtension_le {A : ℕ → ℂ} {C : ℝ} (hA : ∀ n, ‖A n‖ ≤ C)
    {s : ℂ} (hs : 0 < s.re) : ‖abelExtension A s‖ ≤ C * (‖s‖ / s.re) := by
  have hm := (hasSum_powerDrop hs).mul_left (C * (‖s‖ / s.re))
  calc
    _ ≤ ∑' n, ‖abelTerm A s n‖ := norm_tsum_le_tsum_norm (summable_norm_abelTerm hA hs)
    _ ≤ ∑' n, (C * (‖s‖ / s.re)) * powerDrop s.re n :=
      (summable_norm_abelTerm hA hs).tsum_le_tsum (norm_abelTerm_le hA hs le_rfl) hm.summable
    _ = _ := by rw [hm.tsum_eq, mul_one]

theorem differentiableOn_abelExtension {A : ℕ → ℂ} {C : ℝ} (hA : ∀ n, ‖A n‖ ≤ C) :
    DifferentiableOn ℂ (abelExtension A) {s | 0 < s.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  let r := z.re / 2
  let R := ‖z‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  let U : Set ℂ := {s | r < s.re} ∩ Metric.ball 0 R
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hzU : z ∈ U := by
    refine ⟨by change r < z.re; dsimp [r]; linarith, ?_⟩
    simp [Metric.mem_ball, dist_zero_right, R]
  have hdiff : DifferentiableOn ℂ (abelExtension A) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((hasSum_powerDrop hr).summable.mul_left (C * (R / r))) ?_ hU ?_
    · intro n
      have hn₁ : NeZero ((n : ℂ) + 1) := ⟨by exact_mod_cast Nat.succ_ne_zero n⟩
      have hn₂ : NeZero ((n : ℂ) + 2) := ⟨by exact_mod_cast Nat.succ_ne_zero (n + 1)⟩
      exact (Differentiable.mul (differentiable_const (c := A n))
        (((differentiable_const_cpow_of_neZero _).comp
        differentiable_neg).sub ((differentiable_const_cpow_of_neZero _).comp
        differentiable_neg))).differentiableOn
    · intro n w hw
      have hwr : r ≤ w.re := le_of_lt hw.1
      have hwR : ‖w‖ ≤ R := by
        have h : w ∈ Metric.ball (0 : ℂ) R := hw.2
        exact (by simpa [Metric.mem_ball, dist_zero_right] using h : ‖w‖ < R).le
      exact (norm_abelTerm_le hA hr hwr n).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwR hr.le) hC)
          (powerDrop_nonneg hr n))
  exact (hdiff.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

open Finset

theorem sum_mul_eq_abel (b w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ range N, b n * w n =
      (∑ n ∈ range N, (∑ k ∈ range (n + 1), b k) * (w n - w (n + 1))) +
        (∑ k ∈ range N, b k) * w N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [sum_range_succ _ N, ih]
    ring

theorem tendsto_sum_abelExtension (b : ℕ → ℂ) {C : ℝ}
    (hb : ∀ n, ‖∑ k ∈ range (n + 1), b k‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N ↦ ∑ n ∈ range N, b n * ((n : ℂ) + 1) ^ (-s)) atTop
      (𝓝 (abelExtension (fun n ↦ ∑ k ∈ range (n + 1), b k) s)) := by
  let A : ℕ → ℂ := fun n ↦ ∑ k ∈ range (n + 1), b k
  have hb' (N : ℕ) : ‖∑ k ∈ range N, b k‖ ≤ C := by
    cases N with
    | zero => simpa using (norm_nonneg _).trans (hb 0)
    | succ N => exact hb N
  have hlim : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, b k) * ((N : ℂ) + 1) ^ (-s))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htop : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hs).comp htop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ ↦ norm_nonneg _) ?_
    intro N
    change ‖(∑ k ∈ range N, b k) * ((N : ℂ) + 1) ^ (-s)‖ ≤
      C * ((N : ℝ) + 1) ^ (-s.re)
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb' N) (by positivity)
  have hts := (summable_norm_abelTerm (A := A) hb hs).of_norm.hasSum.tendsto_sum_nat
  have htotal := hts.add hlim
  simpa only [add_zero, abelExtension, A] using (htotal.congr fun N ↦ by
    rw [sum_mul_eq_abel b (fun n ↦ ((n : ℂ) + 1) ^ (-s)) N]
    simp [abelTerm, A, add_assoc, one_add_one_eq_two])

theorem sum_range_succ_eq_Icc (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ range N, f (n + 1)) = ∑ n ∈ Icc 1 N, f n := by
  apply Finset.sum_bij (fun i _ ↦ i + 1)
  · simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · simp

theorem tendsto_range_LSeries {a : ℕ → ℝ} {s : ℂ}
    (h : LSeriesSummable (fun n ↦ (a n : ℂ)) s) :
    Tendsto (fun N ↦ ∑ n ∈ range N, (a (n + 1) : ℂ) * ((n : ℂ) + 1) ^ (-s))
      atTop (𝓝 (LSeries (fun n ↦ (a n : ℂ)) s)) := by
  have ht := h.hasSum.tendsto_sum_nat.comp
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
  refine ht.congr fun N ↦ ?_
  simp only [Function.comp_apply, id_eq]
  rw [Finset.sum_range_succ']
  simp only [LSeries.term_zero, add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  rw [LSeries.term_of_ne_zero (by omega : n + 1 ≠ 0), Nat.cast_add, Nat.cast_one,
    Complex.cpow_neg, div_eq_mul_inv]

theorem continuation_growth_of_tendsto {a : ℕ → ℝ} {F : ℂ → ℂ} {δ β : ℝ}
    (hδβ : δ ≤ β) (hβ : β < 1)
    (hF : DifferentiableOn ℂ F {s | δ < s.re})
    (hEq : ∀ s : ℂ, 1 < s.re → F s = LSeries (fun n ↦ (a n : ℂ)) s)
    (hSummable : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (a n : ℂ)) s)
    {z : ℂ} (h : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N,
      (a n : ℂ) / (n : ℂ) ^ (β : ℂ)) atTop (𝓝 z)) :
    ∃ C : ℝ, ∀ s : ℂ, β < s.re →
      ‖F s‖ ≤ C * (‖s - (β : ℂ)‖ / (s.re - β)) := by
  let b : ℕ → ℂ := fun n ↦ (a (n + 1) : ℂ) / ((n : ℂ) + 1) ^ (β : ℂ)
  let A : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range (n + 1), b k
  have hAeq (n : ℕ) : A n = ∑ k ∈ Finset.Icc 1 (n + 1), (a k : ℂ) / (k : ℂ) ^ (β : ℂ) := by
    simpa [A, b] using sum_range_succ_eq_Icc (fun k ↦ (a k : ℂ) / (k : ℂ) ^ (β : ℂ)) (n + 1)
  have hlim : Tendsto A atTop (𝓝 z) := by
    exact ((tendsto_add_atTop_iff_nat 1).mpr h).congr fun n ↦ (hAeq n).symm
  obtain ⟨C, hC'⟩ := (Metric.isBounded_range_of_tendsto A hlim).exists_norm_le
  have hC (n : ℕ) : ‖A n‖ ≤ C := hC' _ ⟨n, rfl⟩
  let G : ℂ → ℂ := fun s ↦ abelExtension A (s - (β : ℂ))
  let U : Set ℂ := {s | β < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hg : DifferentiableOn ℂ G U := by
    apply (differentiableOn_abelExtension hC).comp
      (differentiable_id.sub_const (β : ℂ)).differentiableOn
    intro s hs
    change 0 < (s - (β : ℂ)).re
    simpa only [Complex.sub_re, Complex.ofReal_re, sub_pos] using (show β < s.re from hs)
  have hGL (s : ℂ) (hs : 1 < s.re) : G s = LSeries (fun n ↦ (a n : ℂ)) s := by
    have hpos : 0 < (s - (β : ℂ)).re := by simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    have h₁ := tendsto_sum_abelExtension b hC hpos
    have h₂ := tendsto_range_LSeries (hSummable s hs)
    refine tendsto_nhds_unique h₁ (h₂.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_)
    have hc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    dsimp only [b]
    rw [div_eq_mul_inv, ← Complex.cpow_neg, mul_assoc, ← Complex.cpow_add _ _ hc]
    congr 2
    ring
  have hconv : Convex ℝ U :=
    convex_halfSpace_gt Complex.reLm.isLinear β
  have hFU : DifferentiableOn ℂ F U := hF.mono fun _ hs ↦ hδβ.trans_lt hs
  have hagree : Set.EqOn F G U := by
    have htwo : (2 : ℂ) ∈ U := by
      change β < (2 : ℂ).re
      norm_num
      linarith
    apply hFU.analyticOnNhd hU |>.eqOn_of_preconnected_of_eventuallyEq
      (hg.analyticOnNhd hU) hconv.isPreconnected htwo
    have he : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [he] with s hs using (hEq s hs).trans (hGL s hs).symm
  refine ⟨C, fun s hs ↦ ?_⟩
  have hpos : 0 < (s - (β : ℂ)).re := by simpa only [Complex.sub_re, Complex.ofReal_re, sub_pos]
  rw [hagree hs]
  simpa only [Complex.sub_re, Complex.ofReal_re] using norm_abelExtension_le hC hpos

noncomputable def primeTerm (a : ℕ → ℝ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  (a p : ℂ) * (p.val : ℂ) ^ (-s)

noncomputable def eulerRemainder (a : ℕ → ℝ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  -Complex.log (1 - primeTerm a s p) - primeTerm a s p

theorem norm_primeTerm_le {a : ℕ → ℝ} (ha : ∀ p : Nat.Primes, |a p| ≤ 1 / 2)
    {r : ℝ} {s : ℂ} (hrs : r ≤ s.re) (p : Nat.Primes) :
    ‖primeTerm a s p‖ ≤ (p.val : ℝ) ^ (-r) / 2 := by
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_lt.le
  rw [primeTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hp), Complex.neg_re]
  rw [div_eq_inv_mul, inv_eq_one_div]
  exact mul_le_mul (ha p) (Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hrs))
    (by positivity) (by norm_num)

theorem norm_primeTerm_le_half {a : ℕ → ℝ} (ha : ∀ p : Nat.Primes, |a p| ≤ 1 / 2)
    {s : ℂ} (hs : 0 ≤ s.re) (p : Nat.Primes) : ‖primeTerm a s p‖ ≤ 1 / 2 := by
  simpa using norm_primeTerm_le ha hs p

theorem norm_eulerRemainder_le {a : ℕ → ℝ} (ha : ∀ p : Nat.Primes, |a p| ≤ 1 / 2)
    {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hrs : r ≤ s.re) (p : Nat.Primes) :
    ‖eulerRemainder a s p‖ ≤ (p.val : ℝ) ^ (-r * 2) := by
  have hz := norm_primeTerm_le_half ha (hr.trans hrs) p
  have ht : ‖primeTerm a s p‖ < 1 := by linarith
  have hinv : (1 - ‖primeTerm a s p‖)⁻¹ ≤ 2 := by
    apply inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
    norm_num
    linarith
  have hlog := Complex.norm_log_one_add_sub_self_le (z := -primeTerm a s p)
    (by rwa [norm_neg])
  simp only [norm_neg, ← sub_eq_add_neg] at hlog
  have he : eulerRemainder a s p = -(Complex.log (1 - primeTerm a s p) - -primeTerm a s p) := by
    unfold eulerRemainder
    ring
  rw [he, norm_neg]
  calc
    _ ≤ ‖primeTerm a s p‖ ^ 2 * (1 - ‖primeTerm a s p‖)⁻¹ / 2 := hlog
    _ ≤ ‖primeTerm a s p‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖primeTerm a s p‖ ^ 2 := by ring
    _ ≤ ((p.val : ℝ) ^ (-r)) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      have h := norm_primeTerm_le ha hrs p
      linarith [Real.rpow_nonneg (Nat.cast_nonneg p.val) (-r)]
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p.val)]; norm_num

theorem summable_euler_bound {r : ℝ} (hr : 1 / 2 < r) :
    Summable (fun p : Nat.Primes ↦ (p.val : ℝ) ^ (-r * 2)) :=
  (Real.summable_nat_rpow.mpr (by linarith : -r * 2 < -1)).subtype Nat.Prime

theorem differentiableOn_eulerRemainder {a : ℕ → ℝ}
    (ha : ∀ p : Nat.Primes, |a p| ≤ 1 / 2) :
    DifferentiableOn ℂ (fun s ↦ ∑' p, eulerRemainder a s p) {s | (1 / 2 : ℝ) < s.re} := by
  intro z hz
  obtain ⟨r, hr, hrz⟩ := exists_between (show (1 / 2 : ℝ) < z.re from hz)
  have hr0 : 0 ≤ r := by linarith
  let U : Set ℂ := {s | r < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (fun s ↦ ∑' p, eulerRemainder a s p) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_euler_bound hr) ?_ hU ?_
    · intro p s hs
      have hp : NeZero (p.val : ℂ) := ⟨by exact_mod_cast p.prop.ne_zero⟩
      have hd : Differentiable ℂ (fun w ↦ primeTerm a w p) :=
        Differentiable.mul (differentiable_const (a p : ℂ))
          ((differentiable_const_cpow_of_neZero _).comp differentiable_neg)
      have hnorm : ‖-primeTerm a s p‖ < 1 := by
        rw [norm_neg]
        exact (norm_primeTerm_le_half ha (hr0.trans (le_of_lt hs)) p).trans_lt (by norm_num)
      have hslit := Complex.mem_slitPlane_of_norm_lt_one hnorm
      rw [← sub_eq_add_neg] at hslit
      have hlog := (DifferentiableAt.sub (differentiableAt_const (c := (1 : ℂ))) (hd s)).clog hslit
      exact (hlog.neg.sub (hd s)).differentiableWithinAt
    · exact fun p _ hs ↦ norm_eulerRemainder_le ha hr0 (le_of_lt hs) p
  exact (hd.differentiableAt (hU.mem_nhds hrz)).differentiableWithinAt

noncomputable def primePartial (a : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑ p ∈ Nat.primesLE (n + 1), (a p : ℂ)

theorem primePartial_eq_sum (a : ℕ → ℝ) (n : ℕ) :
    primePartial a n = ∑ k ∈ Finset.range (n + 1),
      if (k + 1).Prime then (a (k + 1) : ℂ) else 0 := by
  rw [sum_range_succ_eq_Icc (fun k ↦ if k.Prime then (a k : ℂ) else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext p
  simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨h, hp⟩ ↦ ⟨⟨hp.pos, by omega⟩, hp⟩, fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨by omega, hp⟩⟩

theorem abelExtension_prime_eq_tsum {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, 0 < n → |a n| ≤ 1)
    {C : ℝ} (hA : ∀ n, ‖primePartial a n‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    abelExtension (primePartial a) s = ∑' p, primeTerm a s p := by
  let b : ℕ → ℂ := fun k ↦ if (k + 1).Prime then (a (k + 1) : ℂ) else 0
  have hB n : ∑ k ∈ Finset.range (n + 1), b k = primePartial a n :=
    (primePartial_eq_sum a n).symm
  have hB' n : ‖∑ k ∈ Finset.range (n + 1), b k‖ ≤ C := hB n ▸ hA n
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have h₁ := tendsto_sum_abelExtension b hB' hs0
  simp_rw [hB] at h₁
  let g : ℕ → ℂ := fun n ↦ (a n : ℂ) * (n : ℂ) ^ (-s)
  have hnorm : Summable (fun n : ℕ ↦ ‖g n‖) :=
    (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      by_cases hn : n = 0
      · subst n
        simp [g, Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs0))]
      · change ‖(a n : ℂ) * (n : ℂ) ^ (-s)‖ ≤ ‖(n : ℂ) ^ (-s)‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha n (Nat.pos_of_ne_zero hn))
  have h₂ : HasSum (Set.indicator (Set.ofPred Nat.Prime) g) (∑' p, primeTerm a s p) :=
    hasSum_subtype_iff_indicator.mp (hnorm.of_norm.subtype Nat.Prime).hasSum
  have ht := h₂.tendsto_sum_nat.comp ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
  refine tendsto_nhds_unique h₁ (ht.congr fun N ↦ ?_)
  simp only [Function.comp_apply, id_eq]
  rw [Finset.sum_range_succ']
  have h0 : Set.indicator (Set.ofPred Nat.Prime) g 0 = 0 :=
    Set.indicator_of_notMem Nat.not_prime_zero _
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : (n + 1).Prime <;> simp [Set.indicator, hp, b, g]

theorem exp_prime_remainder_eq_LSeries {a : ℕ → ℝ}
    (ha1 : a 1 = 1) (ha_mul : ∀ m n : ℕ, 0 < m → 0 < n → a (m * n) = a m * a n)
    (ha : ∀ n : ℕ, 0 < n → |a n| ≤ 1)
    (hap : ∀ p : Nat.Primes, |a p| ≤ 1 / 2)
    {C : ℝ} (hA : ∀ n, ‖primePartial a n‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (abelExtension (primePartial a) s + ∑' p, eulerRemainder a s p) =
      LSeries (fun n ↦ (a n : ℂ)) s := by
  let g : ℕ →*₀ ℂ :=
    { toFun := fun n ↦ (a n : ℂ) * (n : ℂ) ^ (-s)
      map_zero' := by simp [Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))]
      map_one' := by simp [ha1]
      map_mul' := by
        intro m n
        obtain rfl | hm := eq_or_ne m 0
        · simp [Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))]
        obtain rfl | hn := eq_or_ne n 0
        · simp [Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))]
        simp only [ha_mul _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn), Complex.ofReal_mul,
          Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring }
  have hnorm : Summable (fun n : ℕ ↦ ‖g n‖) :=
    (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      by_cases hn : n = 0
      · subst n
        simp
      · change ‖(a n : ℂ) * (n : ℂ) ^ (-s)‖ ≤ ‖(n : ℂ) ^ (-s)‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha n (Nat.pos_of_ne_zero hn))
  have hr :=
    (summable_euler_bound (show (1 / 2 : ℝ) < 1 by norm_num)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (norm_eulerRemainder_le hap zero_le_one hs.le)
  have hgp : Summable (primeTerm a s) := hnorm.of_norm.subtype Nat.Prime
  rw [abelExtension_prime_eq_tsum ha hA hs, ← hgp.tsum_add hr.of_norm]
  simp only [eulerRemainder, add_comm (primeTerm a _ _), sub_add_cancel]
  calc
    _ = ∑' n, g n := EulerProduct.exp_tsum_primes_log_eq_tsum hnorm
    _ = _ := by
      apply tsum_congr
      intro n
      change (a n : ℂ) * (n : ℂ) ^ (-s) = LSeries.term (fun k ↦ (a k : ℂ)) s n
      rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs), div_eq_mul_inv, Complex.cpow_neg]

noncomputable def eulerExtension (a : ℕ → ℝ) (s : ℂ) : ℂ :=
  Complex.exp (abelExtension (primePartial a) s + ∑' p, eulerRemainder a s p)

theorem differentiableOn_eulerExtension {a : ℕ → ℝ}
    (hap : ∀ p : Nat.Primes, |a p| ≤ 1 / 2)
    {C : ℝ} (hA : ∀ n, ‖primePartial a n‖ ≤ C) :
    DifferentiableOn ℂ (eulerExtension a) {s | (1 / 2 : ℝ) < s.re} := by
  have hP := (differentiableOn_abelExtension hA).mono
    (fun (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) ↦ (by linarith : 0 < s.re))
  exact (hP.add (differentiableOn_eulerRemainder hap)).cexp

theorem uniform_eulerRemainder {a : ℕ → ℝ}
    (hap : ∀ p : Nat.Primes, |a p| ≤ 1 / 2) :
    ∃ K : ℝ, ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → ‖∑' p, eulerRemainder a s p‖ ≤ K := by
  have hs := summable_euler_bound (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
  refine ⟨∑' p : Nat.Primes, (p.val : ℝ) ^ (-(3 / 4 : ℝ) * 2), fun s hs' ↦ ?_⟩
  have h := norm_eulerRemainder_le hap (by norm_num) hs'
  have hnorm := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum h hs)

theorem divergence_of_large_prime_sum {a : ℕ → ℝ}
    (ha1 : a 1 = 1) (ha_mul : ∀ m n : ℕ, 0 < m → 0 < n → a (m * n) = a m * a n)
    (ha : ∀ n : ℕ, 0 < n → |a n| ≤ 1)
    (hap : ∀ p : Nat.Primes, |a p| ≤ 1 / 2)
    {C : ℝ} (hA : ∀ n, ‖primePartial a n‖ ≤ C)
    (hgrowth : ∀ M : ℝ, ∃ s : ℂ, s.re = 15 / 16 ∧
      M * ‖s - (7 / 8 : ℂ)‖ < Real.exp (abelExtension (primePartial a) s).re) :
    ¬ ∃ z : ℂ, Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N,
      (a n : ℂ) / (n : ℂ) ^ (7 / 8 : ℂ)) atTop (𝓝 z) := by
  rintro ⟨z, hz⟩
  have hAb : LSeries.abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_le_const
    exact ⟨1, fun n hn ↦ by simpa using ha n (Nat.pos_of_ne_zero hn)⟩
  have hS (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun n ↦ (a n : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (hAb.trans_lt (by exact_mod_cast hs))
  obtain ⟨B, hB⟩ := continuation_growth_of_tendsto (a := a) (F := eulerExtension a)
    (δ := 1 / 2) (β := 7 / 8) (by norm_num) (by norm_num)
    (differentiableOn_eulerExtension hap hA)
    (fun s hs ↦ exp_prime_remainder_eq_LSeries ha1 ha_mul ha hap hA hs) hS
    (by simpa using hz)
  obtain ⟨K, hK⟩ := uniform_eulerRemainder hap
  obtain ⟨s, hs, hlarge⟩ := hgrowth (Real.exp K * (16 * B))
  have hσ : (7 / 8 : ℝ) < s.re := by rw [hs]; norm_num
  have hσ' : (3 / 4 : ℝ) ≤ s.re := by rw [hs]; norm_num
  have hu := hB s hσ
  rw [hs, show (15 / 16 : ℝ) - 7 / 8 = 1 / 16 by norm_num] at hu
  have hu' : ‖eulerExtension a s‖ ≤ (16 * B) * ‖s - (7 / 8 : ℂ)‖ := by
    push_cast at hu
    convert hu using 1
    ring
  have hRe := (Complex.abs_re_le_norm (∑' p, eulerRemainder a s p)).trans (hK s hσ')
  have hlow : Real.exp (abelExtension (primePartial a) s).re ≤
      Real.exp K * ‖eulerExtension a s‖ := by
    rw [eulerExtension, Complex.norm_exp, ← Real.exp_add, Complex.add_re]
    exact Real.exp_le_exp.mpr (by linarith [neg_le_of_abs_le hRe])
  rw [mul_assoc] at hlarge
  exact (hlarge.trans_le (hlow.trans
    (mul_le_mul_of_nonneg_left hu' (Real.exp_pos K).le))).false

noncomputable def extendPrimeWeights (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  n.factorization.prod (fun p e ↦ (w p) ^ e)

theorem extendPrimeWeights_one (w : ℕ → ℝ) : extendPrimeWeights w 1 = 1 := by
  simp [extendPrimeWeights]

theorem extendPrimeWeights_mul (w : ℕ → ℝ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    extendPrimeWeights w (m * n) = extendPrimeWeights w m * extendPrimeWeights w n := by
  simp only [extendPrimeWeights, Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (by simp) (fun _ _ _ ↦ pow_add _ _ _)

theorem extendPrimeWeights_prime (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    extendPrimeWeights w p = w p := by
  simp [extendPrimeWeights, hp.factorization]

theorem abs_extendPrimeWeights_le_one {w : ℕ → ℝ} (hw : ∀ p, p.Prime → |w p| ≤ 1) (n : ℕ) :
    |extendPrimeWeights w n| ≤ 1 := by
  simp only [extendPrimeWeights, Finsupp.prod, Finset.abs_prod, abs_pow]
  exact Finset.prod_le_one (fun p _ ↦ by positivity) fun p hp ↦
    pow_le_one₀ (abs_nonneg _) (hw p (Nat.prime_of_mem_primeFactors hp))

noncomputable def pairedWeight (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then v (i / 2) else -v (i / 2)

theorem sum_pairedWeight_even (v : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range (2 * j), pairedWeight v i = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, zero_add]
    have h₀ : 2 * j % 2 = 0 := by omega
    have h₂ : (2 * j) / 2 = j := by omega
    have h₃ : (2 * j + 1) / 2 = j := by omega
    simp [pairedWeight, h₀, h₂, h₃]

theorem abs_sum_pairedWeight_le {v : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ j, |v j| ≤ C) (n : ℕ) :
    |∑ i ∈ Finset.range n, pairedWeight v i| ≤ C := by
  obtain ⟨j, hj | hj⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
  · rw [hj, sum_pairedWeight_even, abs_zero]
    exact hC
  · rw [hj, Finset.sum_range_succ, sum_pairedWeight_even, zero_add]
    have h₀ : 2 * j % 2 = 0 := by omega
    have h₂ : (2 * j) / 2 = j := by omega
    simpa [pairedWeight, h₀, h₂] using hv j

noncomputable def pairedPrimeFunction (v : ℕ → ℝ) : ℕ → ℝ :=
  extendPrimeWeights (fun p ↦ pairedWeight v (Nat.count Nat.Prime p))

theorem pairedPrimeFunction_nth (v : ℕ → ℝ) (i : ℕ) :
    pairedPrimeFunction v (Nat.nth Nat.Prime i) = pairedWeight v i := by
  rw [pairedPrimeFunction, extendPrimeWeights_prime _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _),
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

theorem primePartial_pairedPrimeFunction (v : ℕ → ℝ) (n : ℕ) :
    primePartial (pairedPrimeFunction v) n =
      ((∑ i ∈ Finset.range (Nat.count Nat.Prime (n + 2)), pairedWeight v i : ℝ) : ℂ) := by
  push_cast
  unfold primePartial
  symm
  apply Finset.sum_bij (fun i _ ↦ Nat.nth Nat.Prime i)
  · intro i hi
    have hlt := Nat.nth_lt_of_lt_count (Finset.mem_range.mp hi)
    have hprime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, hprime⟩
  · intro i _ j _ hij
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij
  · intro p hp
    simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr (Nat.count_strict_mono hp.2 hp.1), ?_⟩
    exact Nat.nth_count hp.2
  · intro i _
    rw [pairedPrimeFunction_nth]

theorem norm_primePartial_paired {v : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, |v i| ≤ C) (n : ℕ) :
    ‖primePartial (pairedPrimeFunction v) n‖ ≤ C := by
  rw [primePartial_pairedPrimeFunction, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sum_pairedWeight_le hC hv _

noncomputable def pairedPartial (n : ℕ) : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℂ where
  toFun v := primePartial (pairedPrimeFunction v) n
  map_add' v w := by
    simp only [primePartial_pairedPrimeFunction, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold pairedWeight
    split <;> simp [add_comm]
  map_smul' c v := by
    simp only [primePartial_pairedPrimeFunction, RingHom.id_apply, Complex.real_smul,
      ← Complex.ofReal_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold pairedWeight
    split <;> simp [mul_neg]

theorem summable_abelTerm_pairedPartial (v : ℕ →ᵇ ℝ) {s : ℂ} (hs : 0 < s.re) :
    Summable (abelTerm (fun n ↦ pairedPartial n v) s) :=
  (summable_norm_abelTerm
    (fun n ↦ norm_primePartial_paired (norm_nonneg v) (by simpa using v.norm_coe_le_norm) n) hs).of_norm

noncomputable def primeLineWeight (s : ℂ) : ℝ :=
  Real.log (Real.exp 1 + ‖s - (7 / 8 : ℂ)‖)

theorem one_le_primeLineWeight (s : ℂ) : 1 ≤ primeLineWeight s := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  exact le_add_of_nonneg_right (norm_nonneg _)

noncomputable def primeLineMapAux (s : ℂ) (hs : 0 < s.re) : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun v := (abelExtension (primePartial (pairedPrimeFunction v)) s).re / primeLineWeight s
  map_add' v w := by
    change (∑' n, abelTerm (fun i ↦ pairedPartial i (v + w)) s n).re / primeLineWeight s = _
    have h (n : ℕ) :
        abelTerm (fun i ↦ pairedPartial i (v + w)) s n =
          abelTerm (fun i ↦ pairedPartial i v) s n + abelTerm (fun i ↦ pairedPartial i w) s n := by
      simp only [abelTerm, map_add, add_mul]
    simp_rw [h]
    rw [(summable_abelTerm_pairedPartial v hs).tsum_add (summable_abelTerm_pairedPartial w hs),
      Complex.add_re, add_div]
    rfl
  map_smul' c v := by
    change (∑' n, abelTerm (fun i ↦ pairedPartial i (c • v)) s n).re / primeLineWeight s = _
    have h (n : ℕ) : abelTerm (fun i ↦ pairedPartial i (c • v)) s n =
        (c : ℂ) * abelTerm (fun i ↦ pairedPartial i v) s n := by
      simp only [abelTerm, map_smul, Complex.real_smul, mul_assoc]
    simp_rw [h]
    rw [tsum_mul_left]
    simp only [RingHom.id_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    change c * (abelExtension (primePartial (pairedPrimeFunction v)) s).re / primeLineWeight s =
      c * ((abelExtension (primePartial (pairedPrimeFunction v)) s).re / primeLineWeight s)
    ring

noncomputable def primeLineMap (s : ℂ) (hs : 0 < s.re) : (ℕ →ᵇ ℝ) →L[ℝ] ℝ :=
  (primeLineMapAux s hs).mkContinuous (‖s‖ / s.re) fun v ↦ by
    have hw : 1 ≤ primeLineWeight s := one_le_primeLineWeight s
    change ‖(abelExtension (primePartial (pairedPrimeFunction v)) s).re / primeLineWeight s‖ ≤ _
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ primeLineWeight s)]
    calc
      _ ≤ |(abelExtension (primePartial (pairedPrimeFunction v)) s).re| :=
        div_le_self (abs_nonneg _) hw
      _ ≤ ‖abelExtension (primePartial (pairedPrimeFunction v)) s‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * (‖s‖ / s.re) :=
        norm_abelExtension_le (fun n ↦ norm_primePartial_paired (norm_nonneg v)
          (by simpa using v.norm_coe_le_norm) n) hs
      _ = _ := mul_comm _ _

abbrev VerticalLine := {s : ℂ // s.re = (15 / 16 : ℝ)}

theorem verticalLine_pos (s : VerticalLine) : 0 < s.val.re := by
  rw [s.prop]
  norm_num

noncomputable def verticalMap (s : VerticalLine) : (ℕ →ᵇ ℝ) →L[ℝ] ℝ :=
  primeLineMap s.val (verticalLine_pos s)

theorem verticalMap_apply (s : VerticalLine) (v : ℕ →ᵇ ℝ) :
    verticalMap s v = (abelExtension (primePartial (pairedPrimeFunction v)) s.val).re /
      primeLineWeight s.val := rfl

theorem exists_signs_of_unbounded_verticalMap
    (hunbounded : ∀ B : ℝ, ∃ s : VerticalLine, B < ‖verticalMap s‖) :
    ∃ v : ℕ →ᵇ ℝ, ‖v‖ ≤ 1 / 2 ∧ ∀ M : ℝ, ∃ s : VerticalLine,
      M * ‖s.val - (7 / 8 : ℂ)‖ <
        Real.exp (abelExtension (primePartial (pairedPrimeFunction v)) s.val).re := by
  by_contra! h
  have hup (v : ℕ →ᵇ ℝ) (hv : ‖v‖ ≤ 1 / 2) :
      ∃ B : ℝ, ∀ s : VerticalLine, verticalMap s v ≤ B := by
    obtain ⟨M, hM⟩ := h v hv
    let K := max M 1
    have hK1 : 1 ≤ K := le_max_right _ _
    have hK0 : 0 < K := zero_lt_one.trans_le hK1
    refine ⟨Real.log K + 1, fun s ↦ ?_⟩
    let D := Real.exp 1 + ‖s.val - (7 / 8 : ℂ)‖
    have hD : 0 < D := by dsimp [D]; positivity
    have hd := hM s
    have hexp : Real.exp (abelExtension (primePartial (pairedPrimeFunction v)) s.val).re ≤
        K * D := hd.trans ((mul_le_mul_of_nonneg_right (le_max_left M 1) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hK0.le))
    have hre : (abelExtension (primePartial (pairedPrimeFunction v)) s.val).re ≤
        Real.log K + Real.log D := by
      apply Real.exp_le_exp.mp
      rwa [Real.exp_add, Real.exp_log hK0, Real.exp_log hD]
    have hL : 1 ≤ Real.log D := one_le_primeLineWeight s.val
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
    rw [verticalMap_apply, div_le_iff₀ (zero_lt_one.trans_le (one_le_primeLineWeight s.val))]
    change (abelExtension (primePartial (pairedPrimeFunction v)) s.val).re ≤
      (Real.log K + 1) * Real.log D
    nlinarith [mul_nonneg hlogK (sub_nonneg.mpr hL)]
  have hav (v : ℕ →ᵇ ℝ) (hv : ‖v‖ ≤ 1 / 2) :
      ∃ B : ℝ, ∀ s : VerticalLine, ‖verticalMap s v‖ ≤ B := by
    obtain ⟨B₁, hB₁⟩ := hup v hv
    obtain ⟨B₂, hB₂⟩ := hup (-v) (by simpa using hv)
    refine ⟨max B₁ B₂, fun s ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simpa using neg_le_neg ((hB₂ s).trans (le_max_right B₁ B₂)),
      (hB₁ s).trans (le_max_left B₁ B₂)⟩
  have hall (v : ℕ →ᵇ ℝ) : ∃ B : ℝ, ∀ s : VerticalLine, ‖verticalMap s v‖ ≤ B := by
    let k := 2 * (‖v‖ + 1)
    have hk : 0 < k := by dsimp [k]; positivity
    have hv : ‖k⁻¹ • v‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), inv_mul_eq_div, div_le_iff₀ hk]
      dsimp [k]
      linarith
    obtain ⟨B, hB⟩ := hav (k⁻¹ • v) hv
    refine ⟨k * B, fun s ↦ ?_⟩
    have hb' := mul_le_mul_of_nonneg_left (hB s) hk.le
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), ← mul_assoc,
      mul_inv_cancel₀ hk.ne', one_mul] at hb'
    exact hb'
  obtain ⟨B, hB⟩ := banach_steinhaus hall
  obtain ⟨s, hs⟩ := hunbounded B
  exact hs.not_ge (hB s)

theorem disproof_of_unbounded_verticalMap
    (hunbounded : ∀ B : ℝ, ∃ s : VerticalLine, B < ‖verticalMap s‖) :
    ¬ (type_of% @OMA.S_mo_155778.main) := by
  intro h
  obtain ⟨v, hv, hlarge⟩ := exists_signs_of_unbounded_verticalMap hunbounded
  let a := pairedPrimeFunction v
  have hv' (i : ℕ) : |v i| ≤ 1 / 2 := by
    simpa using (v.norm_coe_le_norm i).trans hv
  have hW (i : ℕ) : |pairedWeight v i| ≤ 1 / 2 := by
    unfold pairedWeight
    split <;> simpa using hv' (i / 2)
  have hap (p : Nat.Primes) : |a p| ≤ 1 / 2 := by
    change |extendPrimeWeights _ p.val| ≤ _
    rw [extendPrimeWeights_prime _ p.prop]
    exact hW _
  have hOne : a 1 = 1 := extendPrimeWeights_one _
  have hMul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : a (m * n) = a m * a n :=
    extendPrimeWeights_mul _ m n hm hn
  have hBound (n : ℕ) (_ : 0 < n) : |a n| ≤ 1 :=
    abs_extendPrimeWeights_le_one (fun p _ ↦ (hW (Nat.count Nat.Prime p)).trans (by norm_num)) n
  have hPartial (n : ℕ) : ‖primePartial a n‖ ≤ 1 / 2 :=
    norm_primePartial_paired (by norm_num) hv' n
  have hPrime : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ p ∈ Nat.primesLE N, a p| ≤ C * (N : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    refine ⟨1 / 2, by norm_num, fun N hN ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have h := hPartial k
    rw [primePartial, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (by exact_mod_cast
      (Nat.succ_pos k : 1 ≤ k + 1)) (by norm_num)))
  have hCont : OMA.S_mo_155778.Continues a (1 / 2) := by
    refine ⟨eulerExtension a, ?_, fun s hs ↦ exp_prime_remainder_eq_LSeries hOne hMul hBound hap hPartial hs⟩
    norm_num [differentiableOn_eulerExtension hap hPartial]
  have hc := h (1 / 2) (by norm_num) a hOne hMul hBound hPrime hCont (7 / 8 : ℂ) (by norm_num)
  apply divergence_of_large_prime_sum hOne hMul hBound hap hPartial _ hc
  intro M
  obtain ⟨s, hs⟩ := hlarge M
  exact ⟨s.val, s.prop, hs⟩

noncomputable def frequencyPoint (t : ℝ) : VerticalLine :=
  ⟨(15 / 16 : ℂ) + (t : ℂ) * Complex.I, by simp [Complex.add_re, Complex.mul_re]⟩

noncomputable def pairDifference (j : ℕ) (s : ℂ) : ℂ :=
  (Nat.nth Nat.Prime (2 * j) : ℂ) ^ (-s) -
    (Nat.nth Nat.Prime (2 * j + 1) : ℂ) ^ (-s)

theorem sum_pairDifference (v : ℕ → ℝ) (s : ℂ) (J : ℕ) :
    ∑ i ∈ Finset.range (2 * J),
        (pairedWeight v i : ℂ) * (Nat.nth Nat.Prime i : ℂ) ^ (-s) =
      ∑ j ∈ Finset.range J, (v j : ℂ) * pairDifference j s := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) = (2 * J + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ _ J, ih]
    have h₀ : 2 * J % 2 = 0 := by omega
    have h₂ : (2 * J) / 2 = J := by omega
    have h₃ : (2 * J + 1) / 2 = J := by omega
    simp only [pairedWeight, h₀, h₂, h₃, if_true, show (2 * J + 1) % 2 ≠ 0 by omega,
      if_false, Complex.ofReal_neg, pairDifference]
    ring

theorem abelExtension_paired_finite (v : ℕ →ᵇ ℝ) {J : ℕ} (hv : ∀ j ≥ J, v j = 0)
    {s : ℂ} (hs : 0 < s.re) :
    abelExtension (primePartial (pairedPrimeFunction v)) s =
      ∑ j ∈ Finset.range J, (v j : ℂ) * pairDifference j s := by
  let a := pairedPrimeFunction v
  let b : ℕ → ℂ := fun k ↦ if (k + 1).Prime then (a (k + 1) : ℂ) else 0
  have hb (n : ℕ) : ∑ k ∈ Finset.range (n + 1), b k = primePartial a n :=
    (primePartial_eq_sum a n).symm
  have hb' (n : ℕ) : ‖∑ k ∈ Finset.range (n + 1), b k‖ ≤ ‖v‖ := by
    rw [hb]
    exact norm_primePartial_paired (norm_nonneg v) (by simpa using v.norm_coe_le_norm) n
  have ht := tendsto_sum_abelExtension b hb' hs
  simp_rw [hb] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (Nat.nth Nat.Prime (2 * J))] with N hN
  have hcount : 2 * J ≤ Nat.count Nat.Prime (N + 1) := by
    rw [← Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (2 * J)]
    exact Nat.count_monotone Nat.Prime (Nat.le_succ_of_le hN)
  have hsum :
      ∑ k ∈ Finset.range N, b k * ((k : ℂ) + 1) ^ (-s) =
        ∑ p ∈ Nat.primesLE N, (a p : ℂ) * (p : ℂ) ^ (-s) := by
    have h := sum_range_succ_eq_Icc
      (fun p ↦ if p.Prime then (a p : ℂ) * (p : ℂ) ^ (-s) else 0) N
    conv_rhs at h => rw [← Finset.sum_filter]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro k _
      by_cases hp : (k + 1).Prime <;> simp [b, hp]
    · apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext p
      simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨h, hp⟩ ↦ ⟨⟨hp.pos, by omega⟩, hp⟩,
        fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨by omega, hp⟩⟩
  rw [hsum, ← sum_pairDifference]
  symm
  trans (∑ i ∈ Finset.range (Nat.count Nat.Prime (N + 1)),
    (pairedWeight v i : ℂ) * (Nat.nth Nat.Prime i : ℂ) ^ (-s))
  · symm
    apply Finset.sum_bij (fun i _ ↦ Nat.nth Nat.Prime i)
    · intro i hi
      simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.nth_lt_of_lt_count (Finset.mem_range.mp hi),
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
    · intro i _ j _ h
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    · intro p hp
      simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr (Nat.count_strict_mono hp.2 hp.1),
        Nat.nth_count hp.2⟩
    · intro i _
      dsimp only [a]
      rw [pairedPrimeFunction_nth]
  · symm
    apply Finset.sum_subset (Finset.range_mono hcount)
    intro i _ hi
    have hj : J ≤ i / 2 := by
      simp only [Finset.mem_range, not_lt] at hi
      omega
    simp [pairedWeight, hv (i / 2) hj]

theorem integral_cos_freq_le {w : ℝ} (hw : 0 < w) :
    |∫ t in (0 : ℝ)..1, Real.cos (w * t)| ≤ w⁻¹ := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hw.ne', integral_cos]
  simp only [mul_zero, mul_one, Real.sin_zero, sub_zero, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos hw]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one w) (inv_nonneg.mpr hw.le)

theorem integral_cos_sq_freq_ge {w : ℝ} (hw : 8 ≤ w) :
    (7 / 16 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.cos (w * t) ^ 2 := by
  have hw0 : 0 < w := by linarith
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x ^ 2) hw0.ne', integral_cos_sq]
  simp only [mul_zero, mul_one, Real.sin_zero, mul_zero, sub_zero, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ hw0]
  have hl : (-1 : ℝ) ≤ Real.cos w * Real.sin w :=
    (abs_le.mp (by
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))).1
  linarith

theorem integral_cos_mul_le {w v : ℝ} (hw : 8 ≤ w) (_hv : 8 ≤ v) (hd : 16 ≤ v - w) :
    |∫ t in (0 : ℝ)..1, Real.cos (w * t) * Real.cos (v * t)| ≤ 1 / 16 := by
  have h (t : ℝ) : Real.cos (w * t) * Real.cos (v * t) =
      (2 : ℝ)⁻¹ * (Real.cos ((v - w) * t) + Real.cos ((v + w) * t)) := by
    rw [sub_mul, add_mul, ← Real.two_mul_cos_mul_cos]
    ring
  simp_rw [h, intervalIntegral.integral_const_mul]
  have hc (z : ℝ) : Continuous (fun t : ℝ ↦ Real.cos (z * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_add ((hc (v - w)).intervalIntegrable 0 1)
    ((hc (v + w)).intervalIntegrable 0 1)]
  have h₁ := (integral_cos_freq_le (by linarith : 0 < v - w)).trans
    (inv_anti₀ (by norm_num : (0 : ℝ) < 16) hd)
  have h₂ := (integral_cos_freq_le (by linarith : 0 < v + w)).trans
    (inv_anti₀ (by norm_num : (0 : ℝ) < 16) (by linarith : 16 ≤ v + w))
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  exact le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num)) (by norm_num)

theorem abs_cos_diff_integral_ge {w v a b : ℝ} (hw : 8 ≤ w) (hv : 8 ≤ v)
    (hd : 16 ≤ v - w) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    a / 8 ≤ ∫ t in (0 : ℝ)..1, |a * Real.cos (w * t) - b * Real.cos (v * t)| := by
  let c (z t : ℝ) := Real.cos (z * t)
  let u t := a * c w t - b * c v t
  have hc (z : ℝ) : Continuous (c z) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hu : Continuous u := ((hc w).const_mul a).sub ((hc v).const_mul b)
  have point (t : ℝ) : |u t| ≤ 2 * a := by
    have h₁ : |a * c w t| ≤ a := by
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (Real.abs_cos_le_one _)
    have h₂ : |b * c v t| ≤ b := by
      rw [abs_mul, abs_of_nonneg hb]
      exact mul_le_of_le_one_right hb (Real.abs_cos_le_one _)
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by linarith))
  have hmono : (∫ t in (0 : ℝ)..1, u t ^ 2) ≤
      2 * a * (∫ t in (0 : ℝ)..1, |u t|) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one ((hu.pow 2).intervalIntegrable 0 1)
      ((hu.abs.const_mul _).intervalIntegrable 0 1)
    intro t _
    change u t ^ 2 ≤ 2 * a * |u t|
    rw [← sq_abs]
    calc
      |u t| ^ 2 = |u t| * |u t| := sq _
      _ ≤ (2 * a) * |u t| := mul_le_mul_of_nonneg_right (point t) (abs_nonneg _)
  have heq : (∫ t in (0 : ℝ)..1, u t ^ 2) =
      a ^ 2 * (∫ t in (0 : ℝ)..1, c w t ^ 2) +
      b ^ 2 * (∫ t in (0 : ℝ)..1, c v t ^ 2) -
      (2 * a * b) * (∫ t in (0 : ℝ)..1, c w t * c v t) := by
    have h (t : ℝ) : u t ^ 2 = (a ^ 2 * c w t ^ 2 + b ^ 2 * c v t ^ 2) -
        (2 * a * b) * (c w t * c v t) := by dsimp [u]; ring
    simp_rw [h]
    have hwc : IntervalIntegrable (fun t ↦ a ^ 2 * c w t ^ 2) volume 0 1 :=
      (((hc w).pow 2).const_mul (a ^ 2)).intervalIntegrable 0 1
    have hvc : IntervalIntegrable (fun t ↦ b ^ 2 * c v t ^ 2) volume 0 1 :=
      (((hc v).pow 2).const_mul (b ^ 2)).intervalIntegrable 0 1
    have hwvc : IntervalIntegrable (fun t ↦ (2 * a * b) * (c w t * c v t)) volume 0 1 :=
      (((hc w).mul (hc v)).const_mul (2 * a * b)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (hwc.add hvc) hwvc, intervalIntegral.integral_add hwc hvc]
    simp only [intervalIntegral.integral_const_mul]
  have hsq : a ^ 2 / 4 ≤ ∫ t in (0 : ℝ)..1, u t ^ 2 := by
    have ha' := mul_le_mul_of_nonneg_left (integral_cos_sq_freq_ge hw) (sq_nonneg a)
    have hb' := mul_le_mul_of_nonneg_left (integral_cos_sq_freq_ge hv) (sq_nonneg b)
    have hc' := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (integral_cos_mul_le hw hv hd))
      (show 0 ≤ 2 * a * b by positivity)
    have hab := mul_le_mul_of_nonneg_left hba ha.le
    rw [heq]
    nlinarith [sq_nonneg b]
  change a / 8 ≤ ∫ t in (0 : ℝ)..1, |u t|
  apply le_of_mul_le_mul_left (a := 2 * a) _ (by positivity : 0 < 2 * a)
  convert hsq.trans hmono using 1
  ring

theorem nat_cpow_frequency_re {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ((p : ℂ) ^ (-((frequencyPoint t).val))).re =
      (p : ℝ) ^ (-(15 / 16 : ℝ)) * Real.cos (Real.log p * t) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), Complex.exp_re,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hp'.le]
  have hv := (frequencyPoint t).prop
  have hi : (frequencyPoint t).val.im = t := by
    simp [frequencyPoint, Complex.add_im, Complex.mul_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, hv, hi, zero_mul, sub_zero, add_zero, mul_neg, Real.cos_neg]
  rw [Real.rpow_def_of_pos hp']
  congr 2
  ring

theorem integral_pairDifference_ge {X : ℕ} (hX : 2 ≤ X) {j : ℕ}
    (hqX : Nat.nth Nat.Prime (2 * j + 1) ≤ X) :
    (X : ℝ) ^ (-(15 / 16 : ℝ)) / 8 ≤
      ∫ t in (0 : ℝ)..1, |(pairDifference j (frequencyPoint (16 * X * t)).val).re| := by
  let p := Nat.nth Nat.Prime (2 * j)
  let q := Nat.nth Nat.Prime (2 * j + 1)
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hp := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * j)).two_le
  have hq := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * j + 1)).two_le
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hpq' : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hpq
  have hqX' : (q : ℝ) ≤ (X : ℝ) := by exact_mod_cast hqX
  have hX' : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show 0 < (2 : ℝ) by norm_num)
    norm_num at hh ⊢
    exact hh
  have hwp : 8 ≤ (Real.log p * (16 * X : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (hlog2.trans
      (Real.log_le_log (by norm_num) hp2)) (show 0 ≤ (16 * X : ℝ) by positivity)
    linarith
  have hwq : 8 ≤ (Real.log q * (16 * X : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (hlog2.trans
      (Real.log_le_log (by norm_num) hq2)) (show 0 ≤ (16 * X : ℝ) by positivity)
    linarith
  have hgap : 16 ≤ Real.log q * (16 * X : ℝ) - Real.log p * (16 * X : ℝ) := by
    have hdiff : 1 / (X : ℝ) ≤ Real.log q - Real.log p := by
      rw [← Real.log_div hq0.ne' hp0.ne']
      calc
        _ ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq0 hqX'
        _ ≤ 1 - ((q : ℝ) / p)⁻¹ := by
          rw [inv_div, le_sub_iff_add_le, ← add_div, div_le_one hq0]
          linarith
        _ ≤ _ := Real.one_sub_inv_le_log_of_pos (div_pos hq0 hp0)
    have hmul := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ (16 * X : ℝ) by positivity)
    have hcon : 1 / (X : ℝ) * (16 * X) = 16 := by field_simp
    rw [hcon, sub_mul] at hmul
    exact hmul
  have hpowp : 0 < (p : ℝ) ^ (-(15 / 16 : ℝ)) := Real.rpow_pos_of_pos hp0 _
  have hpowq : 0 ≤ (q : ℝ) ^ (-(15 / 16 : ℝ)) := by positivity
  have hqp : (q : ℝ) ^ (-(15 / 16 : ℝ)) ≤ (p : ℝ) ^ (-(15 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hp0 (by linarith) (by norm_num)
  have hXp : (X : ℝ) ^ (-(15 / 16 : ℝ)) ≤ (p : ℝ) ^ (-(15 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hp0 (by linarith) (by norm_num)
  refine (div_le_div_of_nonneg_right hXp (by norm_num)).trans ?_
  have hh (c t : ℝ) : c * (16 * (X : ℝ) * t) = (c * (16 * (X : ℝ))) * t := by ring
  simp_rw [pairDifference, Complex.sub_re, nat_cpow_frequency_re (zero_lt_two.trans_le hp),
    nat_cpow_frequency_re (zero_lt_two.trans_le hq), hh]
  exact abs_cos_diff_integral_ge hwp hwq hgap hpowp hpowq hqp

theorem primeLineWeight_frequency_le {X : ℕ} (hX : 32 ≤ X) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    primeLineWeight (frequencyPoint (16 * X * t)).val ≤ 2 * Real.log X := by
  have hX' : (32 : ℝ) ≤ X := by exact_mod_cast hX
  have hn : ‖(frequencyPoint (16 * X * t)).val - (7 / 8 : ℂ)‖ ≤ 1 + 16 * (X : ℝ) := by
    have h₀ : ‖((15 / 16 : ℂ) - 7 / 8)‖ ≤ 1 := by
      rw [show (15 / 16 : ℂ) - 7 / 8 = ((1 / 16 : ℝ) : ℂ) by push_cast; norm_num,
        Complex.norm_real]
      norm_num
    have h₁ : ‖((16 * (X : ℝ) * t : ℝ) : ℂ) * Complex.I‖ ≤ 16 * (X : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) ht.1 : 0 ≤ 16 * (X : ℝ) * t)]
      exact mul_le_of_le_one_right (by positivity) ht.2
    change ‖(15 / 16 : ℂ) + ((16 * (X : ℝ) * t : ℝ) : ℂ) * Complex.I - 7 / 8‖ ≤ _
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add h₀ h₁)
  calc
    _ ≤ Real.log ((X : ℝ) ^ (2 : ℕ)) := by
      apply Real.log_le_log (by positivity)
      nlinarith [Real.exp_one_lt_three, mul_nonneg (show 0 ≤ (X : ℝ) - 32 by linarith)
        (show 0 ≤ (X : ℝ) by positivity)]
    _ = _ := by simp [Real.log_pow]

theorem large_prime_pair_count (B : ℝ) (hB : 0 < B) :
    ∃ X : ℕ, 32 ≤ X ∧ 2 * B * Real.log X <
      ((Nat.primeCounting X / 2 : ℕ) : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ)) / 8 := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hE₁ := Real.isLittleO_log_id_atTop.bound (show 0 < L / 16 by positivity)
  have hE₂ := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (1 / 16 : ℝ))).bound
    (show 0 < L / (256 * B) by positivity)
  have hTop : Tendsto (fun X : ℕ ↦ (X : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨X, hX, hlog', hpow'⟩ := (show ∀ᶠ X : ℕ in atTop, 32 ≤ X ∧
      ‖Real.log ((X : ℝ) + 1)‖ ≤ L / 16 * ‖(X : ℝ) + 1‖ ∧
      ‖Real.log (X : ℝ) ^ (2 : ℝ)‖ ≤ L / (256 * B) * ‖(X : ℝ) ^ (1 / 16 : ℝ)‖ by
    filter_upwards [eventually_ge_atTop 32, hTop.eventually hE₁,
      tendsto_natCast_atTop_atTop.eventually hE₂] with X hX ha hb
    exact ⟨hX, ha, hb⟩).exists
  refine ⟨X, hX, ?_⟩
  have hXr : (32 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hLog : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog : Real.log ((X : ℝ) + 1) ≤ L * X / 8 := by
    have hh := (Real.le_norm_self _).trans hlog'
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (X : ℝ) + 1)] at hh
    have XX : (X : ℝ) + 1 ≤ 2 * X := by linarith
    nlinarith [mul_le_mul_of_nonneg_left XX hL.le]
  have hlogX : Real.log X ≤ L * X / 8 :=
    (Real.log_le_log hX0 (le_add_of_nonneg_right zero_le_one)).trans hlog
  have hP := (div_le_iff₀ hLog).mp (Chebyshev.pi_ge X)
  have hP' : L * X / 2 ≤ (Nat.primeCounting X : ℝ) * Real.log X := by linarith
  have hP2 : 2 ≤ Nat.primeCounting X := by
    by_contra! h
    have h' : (Nat.primeCounting X : ℝ) ≤ 1 := by exact_mod_cast (show Nat.primeCounting X ≤ 1 by omega)
    have hh := mul_le_mul_of_nonneg_right h' hLog.le
    have hpos : 0 < L * (X : ℝ) := mul_pos hL hX0
    linarith
  let J := Nat.primeCounting X / 2
  have hJ : (Nat.primeCounting X : ℝ) ≤ 4 * (J : ℝ) := by
    exact_mod_cast (show Nat.primeCounting X ≤ 4 * J by dsimp [J]; omega)
  have hJ' : L * X / 8 ≤ (J : ℝ) * Real.log X := by
    have hh := mul_le_mul_of_nonneg_right hJ hLog.le
    linarith
  rw [Real.rpow_two] at hpow'
  simp only [norm_pow, Real.norm_of_nonneg hLog.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hpow'
  have hsc : 2 * B * Real.log (X : ℝ) ^ (2 : ℕ) ≤ L / 128 * (X : ℝ) ^ (1 / 16 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hpow' (show 0 ≤ 2 * B by positivity)
    field_simp at hh ⊢
    nlinarith
  have hpowX : (X : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ)) = (X : ℝ) ^ (1 / 16 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hX0]
    norm_num
  apply (mul_lt_mul_iff_right₀ hLog).mp
  calc
    _ = 2 * B * Real.log (X : ℝ) ^ (2 : ℕ) := by ring
    _ ≤ L / 128 * (X : ℝ) ^ (1 / 16 : ℝ) := hsc
    _ < L / 64 * (X : ℝ) ^ (1 / 16 : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hX0 _)
    _ = (L * X / 8) * (X : ℝ) ^ (-(15 / 16 : ℝ)) / 8 := by rw [← hpowX]; ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hJ' (Real.rpow_nonneg hX0.le (-(15 / 16 : ℝ)))
      dsimp [J] at hh
      linarith

theorem verticalMap_unbounded (B : ℝ) : ∃ s : VerticalLine, B < ‖verticalMap s‖ := by
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨X, hX, hbig⟩ := large_prime_pair_count M hM
  let J := Nat.primeCounting X / 2
  let u (j : ℕ) (t : ℝ) := (pairDifference j (frequencyPoint (16 * X * t)).val).re
  have hu (j : ℕ) : Continuous (u j) := by
    simp_rw [u, pairDifference, Complex.sub_re,
      nat_cpow_frequency_re ((Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * j)).pos),
      nat_cpow_frequency_re ((Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * j + 1)).pos)]
    fun_prop
  have hi (j : ℕ) (hj : j ∈ Finset.range J) :
      (X : ℝ) ^ (-(15 / 16 : ℝ)) / 8 ≤ (∫ t in (0 : ℝ)..1, |u j t|) := by
    apply integral_pairDifference_ge (by omega : 2 ≤ X)
    have h := Finset.mem_range.mp hj
    have h' : 2 * j + 1 < Nat.count Nat.Prime (X + 1) := by
      change 2 * j + 1 < Nat.primeCounting X
      dsimp [J] at h
      omega
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count h')
  have hI : (J : ℝ) * (X : ℝ) ^ (-(15 / 16 : ℝ)) / 8 ≤
      ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range J, |u j t| := by
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hu j).abs.intervalIntegrable 0 1)]
    calc
      _ = ∑ _j ∈ Finset.range J, (X : ℝ) ^ (-(15 / 16 : ℝ)) / 8 := by
        simp [mul_div_assoc]
      _ ≤ _ := Finset.sum_le_sum hi
  have ht : ∃ t ∈ Set.Icc (0 : ℝ) 1, 2 * M * Real.log X <
      ∑ j ∈ Finset.range J, |u j t| := by
    by_contra! h
    have hc : Continuous (fun t ↦ ∑ j ∈ Finset.range J, |u j t|) :=
      continuous_finsetSum _ (fun j _ ↦ (hu j).abs)
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hc.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) h
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hm
    exact (hbig.trans_le (hI.trans hm)).false
  obtain ⟨t, ht, htbig⟩ := ht
  let s := frequencyPoint (16 * X * t)
  let w (j : ℕ) : ℝ := if j < J then if 0 ≤ u j t then 1 else -1 else 0
  have hw (j : ℕ) : ‖w j‖ ≤ 1 := by
    dsimp only [w]
    split
    · split <;> simp
    · simp
  let v : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfDiscrete w 2 (fun i j ↦ by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hw i, hw j]))
  have hv : ‖v‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr hw
  have hv' (j : ℕ) (hj : J ≤ j) : v j = 0 := by
    change w j = 0
    simp [w, not_lt.mpr hj]
  have hvalue :
      (abelExtension (primePartial (pairedPrimeFunction v)) s.val).re =
        ∑ j ∈ Finset.range J, |u j t| := by
    rw [abelExtension_paired_finite v hv' (verticalLine_pos s)]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_congr rfl
    intro j hj
    change w j * u j t = |u j t|
    simp only [w, if_pos (Finset.mem_range.mp hj)]
    by_cases h : 0 ≤ u j t
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  have hweight : 0 < primeLineWeight s.val :=
    zero_lt_one.trans_le (one_le_primeLineWeight s.val)
  have htop : M < verticalMap s v := by
    rw [verticalMap_apply, hvalue, lt_div_iff₀ hweight]
    refine lt_of_le_of_lt ?_ htbig
    have h := mul_le_mul_of_nonneg_left (primeLineWeight_frequency_le hX ht) hM.le
    dsimp [s] at ⊢
    linarith
  refine ⟨s, (le_max_left _ _).trans_lt (htop.trans_le ?_)⟩
  calc
    _ ≤ ‖verticalMap s v‖ := Real.le_norm_self _
    _ ≤ ‖verticalMap s‖ * ‖v‖ := (verticalMap s).le_opNorm _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg (verticalMap s)) hv

end Worker3Mo155778

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155778.main) :=
  Worker3Mo155778.disproof_of_unbounded_verticalMap Worker3Mo155778.verticalMap_unbounded
