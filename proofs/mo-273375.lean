import OMAStatements.S_mo_273375

/-!
# Proof of MathOverflow 273375

For `x ∈ (0, 1]`, let `φ(x) = (π x / 2) / sin (π x / 2)`. By Jordan's inequality
(`(2 / π) u ≤ sin u ≤ u` on `[0, π / 2]`), we have `1 ≤ φ(x) ≤ π / 2` on `(0, 1]`.

1. For `n = 0`, `f 0 = 1` and the `j`-alternating binomial sums vanish for `k ≥ 1`, leaving `1`.
2. For `n ≥ 1`, putting `w = (2 / π)^(2n)`, `r₁(x) = φ(x)^(-2n)`, and `r₂(x) = w * φ(x)^(2n)`:
   both satisfy `w ≤ r(x) ≤ 1` on `(0, 1]` and are continuous and bounded on `(0, 1]`.
   Writing the `k`-th alternating sum as `c * ∫_0^1 (1 - r(x))^k dx ≥ 0`, its `N`-th partial
   sum satisfies `‖(∑ k < N, term k) - target‖ ≤ (1 - w)^N * C → 0` by `mul_geom_sum` and
   `intervalIntegral.norm_integral_le_of_norm_le_const`, concluding both `HasSum` assertions via
   `hasSum_iff_tendsto_nat_of_nonneg`.
-/

namespace OMA.S_mo_273375_proof

open Filter MeasureTheory Topology
open scoped BigOperators
open OMA.S_mo_273375

private noncomputable def phi (x : ℝ) : ℝ :=
  (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)

private lemma phi_zero : phi 0 = 0 := by
  simp [phi]

private lemma phi_bounds {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    1 ≤ phi x ∧ phi x ≤ Real.pi / 2 := by
  rcases hx with ⟨hx0, hx1⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu0 : 0 < Real.pi * x / 2 := by positivity
  have hupi : Real.pi * x / 2 ≤ Real.pi / 2 := by nlinarith
  have hjordan : (2 / Real.pi) * (Real.pi * x / 2) ≤ Real.sin (Real.pi * x / 2) :=
    Real.mul_le_sin hu0.le hupi
  have hx_le_sin : x ≤ Real.sin (Real.pi * x / 2) := by
    have hmul : (2 / Real.pi) * (Real.pi * x / 2) = x := by field_simp
    linarith
  have hsin_pos : 0 < Real.sin (Real.pi * x / 2) := lt_of_lt_of_le hx0 hx_le_sin
  have hsin_le : Real.sin (Real.pi * x / 2) ≤ Real.pi * x / 2 := Real.sin_le hu0.le
  constructor
  · rw [phi, one_le_div hsin_pos]
    exact hsin_le
  · rw [phi, div_le_iff₀ hsin_pos]
    have hdiv : (Real.pi * x / 2) = (Real.pi / 2) * x := by ring
    nlinarith

private lemma phi_continuousOn : ContinuousOn phi (Set.Ioc (0 : ℝ) 1) := by
  have hnum : ContinuousOn (fun x : ℝ => Real.pi * x / 2) (Set.Ioc 0 1) := by fun_prop
  have hden : ContinuousOn (fun x : ℝ => Real.sin (Real.pi * x / 2)) (Set.Ioc 0 1) := by fun_prop
  refine hnum.div hden fun x hx hzero => ?_
  have hb := (phi_bounds hx).1
  simp only [phi, hzero, div_zero] at hb
  norm_num at hb

private lemma phi_zpow_integrable (m : ℤ) :
    IntervalIntegrable (fun x => phi x ^ (2 * m)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont : ContinuousOn (fun x => phi x ^ (2 * m)) (Set.Ioc 0 1) :=
    phi_continuousOn.zpow₀ _ fun x hx => Or.inl (by linarith [(phi_bounds hx).1])
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hcont.aestronglyMeasurable measurableSet_Ioc)
    (max 1 ((Real.pi / 2) ^ (2 * m))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hb := phi_bounds hx
  have hpos : 0 < phi x := by linarith [hb.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg hpos.le _)]
  by_cases hm : 0 ≤ m
  · have h2m : 0 ≤ 2 * m := by omega
    exact le_trans (zpow_le_zpow_left₀ h2m hpos.le hb.2) (le_max_right _ _)
  · have hneg : 0 ≤ -(2 * m) := by omega
    have h1 : phi x ^ (2 * m) ≤ 1 := by
      rw [show 2 * m = -(-(2 * m)) by ring, zpow_neg]
      have hp := zpow_le_zpow_left₀ hneg (by norm_num : (0 : ℝ) ≤ 1) hb.1
      rw [one_zpow] at hp
      exact inv_le_one_of_one_le₀ hp
    exact le_trans h1 (le_max_left _ _)

private lemma f_eq_phi (m : ℤ) : f m = ∫ x in (0 : ℝ)..1, phi x ^ (2 * m) := rfl

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 1) :
    IntervalIntegrable (fun x => ∑ i ∈ s, g i x) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : IntervalIntegrable (g a) volume 0 1 := hg a (Finset.mem_insert_self a s)
    have hs_int : IntervalIntegrable (fun x => ∑ i ∈ s, g i x) volume 0 1 :=
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha_int.add hs_int

private lemma one_sub_pow_integrable {r : ℝ → ℝ}
    (hint : ∀ j : ℕ, IntervalIntegrable (fun x => r x ^ j) volume 0 1) (k : ℕ) :
    IntervalIntegrable (fun x => (1 - r x) ^ k) volume 0 1 := by
  have hbin : (fun x : ℝ => (1 - r x) ^ k) =
      fun x => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * r x ^ j := by
    ext x
    have h := add_pow (-r x) 1 k
    calc (1 - r x) ^ k
        = (-r x + 1) ^ k := by ring_nf
      _ = ∑ j ∈ Finset.range (k + 1), (-r x) ^ j * 1 ^ (k - j) * (k.choose j : ℝ) := h
      _ = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * r x ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
            ring
  rw [hbin]
  exact intervalIntegrable_finset_sum _ _ fun j _ => (hint j).const_mul _

private lemma hasSum_geom_of_bounds {r target : ℝ → ℝ} {c δ targetInt : ℝ}
    {term : ℕ → ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hr_int : ∀ k : ℕ, IntervalIntegrable (fun x => (1 - r x) ^ k) volume 0 1)
    (ht_int : IntervalIntegrable target volume 0 1)
    (hterm : ∀ k : ℕ, term k = c * ∫ x in (0 : ℝ)..1, (1 - r x) ^ k)
    (htarget : targetInt = ∫ x in (0 : ℝ)..1, target x)
    (hnonneg_icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - r x)
    (hbounds : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      δ ≤ r x ∧ r x ≤ 1 ∧ r x * target x = c ∧ 0 ≤ target x ∧ target x ≤ c / δ) :
    HasSum term targetInt := by
  have hnonneg : ∀ k : ℕ, 0 ≤ term k := by
    intro k
    rw [hterm k]
    refine mul_nonneg hc.le (intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_)
    exact pow_nonneg (hnonneg_icc x hx) k
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hbound : ∀ N : ℕ,
      ‖(∑ k ∈ Finset.range N, term k) - targetInt‖ ≤ (1 - δ) ^ N * (c / δ) := by
    intro N
    have hsum_int : ∑ k ∈ Finset.range N, term k =
        ∫ x in (0 : ℝ)..1, c * ∑ k ∈ Finset.range N, (1 - r x) ^ k := by
      calc ∑ k ∈ Finset.range N, term k
          = ∑ k ∈ Finset.range N, c * ∫ x in (0 : ℝ)..1, (1 - r x) ^ k :=
              Finset.sum_congr rfl fun k _ => hterm k
        _ = c * ∑ k ∈ Finset.range N, ∫ x in (0 : ℝ)..1, (1 - r x) ^ k := by
              rw [Finset.mul_sum]
        _ = c * ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range N, (1 - r x) ^ k := by
              rw [← intervalIntegral.integral_finsetSum (fun k _ => hr_int k)]
        _ = ∫ x in (0 : ℝ)..1, c * ∑ k ∈ Finset.range N, (1 - r x) ^ k := by
              rw [← intervalIntegral.integral_const_mul]
    have hsum_range_int : IntervalIntegrable
        (fun x => c * ∑ k ∈ Finset.range N, (1 - r x) ^ k) volume 0 1 :=
      (intervalIntegrable_finset_sum _ _ fun k _ => hr_int k).const_mul c
    rw [hsum_int, htarget, ← intervalIntegral.integral_sub hsum_range_int ht_int]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (1 - δ) ^ N * (c / δ))
      (f := fun x => c * ∑ k ∈ Finset.range N, (1 - r x) ^ k - target x) ?_
    · simpa using hnorm
    · intro x hx
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      obtain ⟨hδr, hr1, hmul, ht0, htc⟩ := hbounds x hx
      have hrpos : 0 < r x := lt_of_lt_of_le hδ0 hδr
      have hgeom : (∑ k ∈ Finset.range N, (1 - r x) ^ k) * r x = 1 - (1 - r x) ^ N := by
        have hg := mul_geom_sum (1 - r x) N
        have hsub : 1 - r x - 1 = -r x := by ring
        rw [hsub, neg_mul] at hg
        linarith
      have hdiff : c * (∑ k ∈ Finset.range N, (1 - r x) ^ k) - target x =
          -((1 - r x) ^ N * target x) := by
        have heq : c * (∑ k ∈ Finset.range N, (1 - r x) ^ k) * r x =
            (target x - (1 - r x) ^ N * target x) * r x := by
          calc c * (∑ k ∈ Finset.range N, (1 - r x) ^ k) * r x
              = c * ((∑ k ∈ Finset.range N, (1 - r x) ^ k) * r x) := by ring
            _ = c * (1 - (1 - r x) ^ N) := by rw [hgeom]
            _ = (r x * target x) * (1 - (1 - r x) ^ N) := by rw [hmul]
            _ = (target x - (1 - r x) ^ N * target x) * r x := by ring
        have hcancel := mul_right_cancel₀ hrpos.ne' heq
        linarith
      rw [hdiff, norm_neg, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr hr1) N) ht0)]
      have h1r_le : 1 - r x ≤ 1 - δ := by linarith
      exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hr1) h1r_le N) htc ht0 (by positivity)
  have hlim : Tendsto (fun N : ℕ => (1 - δ) ^ N * (c / δ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => (1 - δ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1) (by linarith)
    simpa using hpow.mul_const (c / δ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) hbound hlim

private lemma main_proof : type_of% @OMA.S_mo_273375.main := by
  intro n
  dsimp only
  by_cases hn : n = 0
  · subst hn
    have hf0 : f 0 = 1 := by
      rw [f_eq_phi]
      simp
    have hterm : (fun k : ℕ => ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (-(0 : ℤ) * j)) =
        fun k => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      simp only [neg_zero, zero_mul, hf0, mul_one]
      cases k with
      | zero => simp
      | succ m =>
        rw [if_neg (Nat.succ_ne_zero m)]
        have h := add_pow (-1 : ℝ) 1 (m + 1)
        simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, mul_one] at h
        simpa [mul_comm] using h.symm
    have hterm2 : (fun k : ℕ => (2 / Real.pi) ^ (2 * 0) * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((2 / Real.pi) ^ (2 * 0)) ^ j * f ((0 : ℤ) * j)) =
        fun k => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      simp only [mul_zero, pow_zero, one_pow, mul_one, one_mul, zero_mul, hf0]
      cases k with
      | zero => simp
      | succ m =>
        rw [if_neg (Nat.succ_ne_zero m)]
        have h := add_pow (-1 : ℝ) 1 (m + 1)
        simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, mul_one] at h
        simpa [mul_comm] using h.symm
    simp only [Nat.cast_zero, neg_zero, zero_mul, mul_zero, pow_zero, one_pow, one_mul, mul_one, hf0]
    have hterm' : (fun k : ℕ => ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ)) = fun k => if k = 0 then (1 : ℝ) else 0 := by
      simpa [hf0] using hterm
    rw [hterm']
    exact ⟨hasSum_single 0 (fun _ hk => if_neg hk), hasSum_single 0 (fun _ hk => if_neg hk)⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    set w : ℝ := (2 / Real.pi) ^ (2 * n)
    have hw_def : w = (2 / Real.pi) ^ (2 * n) := rfl
    have hpi : (2 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
    have h2pi_pos : 0 < 2 / Real.pi := by positivity
    have h2pi_lt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hpi
    have hw_pos : 0 < w := pow_pos h2pi_pos (2 * n)
    have hw_le1 : w ≤ 1 := pow_le_one₀ h2pi_pos.le h2pi_lt.le
    have hzn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
    have hr1_eq_zpow : ∀ j : ℕ, (fun x => (phi x ^ (-(2 * (n : ℤ)))) ^ j) =
        (fun x => phi x ^ (2 * (-(n : ℤ) * j))) := by
      intro j
      ext x
      rcases eq_or_ne (phi x) 0 with h0 | hne
      · cases j with
        | zero => simp
        | succ m =>
          have h1 : -(2 * (n : ℤ)) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr hn))
          have h2 : 2 * (-(n : ℤ) * (m + 1 : ℕ)) ≠ 0 :=
            mul_ne_zero (by norm_num) (mul_ne_zero (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn))
              (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero m)))
          rw [h0, zero_zpow _ h1, zero_pow (Nat.succ_ne_zero m), zero_zpow _ h2]
      · rw [← zpow_natCast, ← zpow_mul]
        congr 1
        ring
    have hr1_int : ∀ j : ℕ, IntervalIntegrable (fun x => (phi x ^ (-(2 * (n : ℤ)))) ^ j) volume 0 1 := by
      intro j
      rw [hr1_eq_zpow j]
      exact phi_zpow_integrable (-(n : ℤ) * j)
    have hterm1 : ∀ k : ℕ,
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (-(n : ℤ) * j)) =
          1 * ∫ x in (0 : ℝ)..1, (1 - phi x ^ (-(2 * (n : ℤ)))) ^ k := by
      intro k
      rw [one_mul]
      have hbin : (fun x : ℝ => (1 - phi x ^ (-(2 * (n : ℤ)))) ^ k) =
          fun x => ∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (k.choose j : ℝ) * (phi x ^ (-(2 * (n : ℤ)))) ^ j := by
        ext x
        have h := add_pow (-(phi x ^ (-(2 * (n : ℤ))))) 1 k
        calc (1 - phi x ^ (-(2 * (n : ℤ)))) ^ k
            = (-(phi x ^ (-(2 * (n : ℤ)))) + 1) ^ k := by ring_nf
          _ = ∑ j ∈ Finset.range (k + 1),
                (-(phi x ^ (-(2 * (n : ℤ))))) ^ j * 1 ^ (k - j) * (k.choose j : ℝ) := h
          _ = ∑ j ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ j * (k.choose j : ℝ) * (phi x ^ (-(2 * (n : ℤ)))) ^ j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
              ring
      rw [hbin, intervalIntegral.integral_finsetSum (fun j _ => (hr1_int j).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, f_eq_phi, ← hr1_eq_zpow j]
    have hpart1 : HasSum (fun k : ℕ => ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (-(n : ℤ) * j)) (f n) := by
      refine hasSum_geom_of_bounds (r := fun x => phi x ^ (-(2 * (n : ℤ))))
        (target := fun x => phi x ^ (2 * (n : ℤ))) (c := 1) (δ := w)
        (by norm_num) hw_pos hw_le1
        (fun k => one_sub_pow_integrable hr1_int k)
        (phi_zpow_integrable (n : ℤ))
        hterm1 (f_eq_phi (n : ℤ)) ?_ ?_
      · intro x hx
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [phi_zero, zero_zpow _ (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hzn_ne))]
          norm_num
        · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
          have hb := phi_bounds hxIoc
          have hle1 : phi x ^ (-(2 * (n : ℤ))) ≤ 1 := by
            rw [zpow_neg, inv_le_one_iff₀]
            right
            exact one_le_zpow₀ hb.1 (by positivity)
          linarith
      · intro x hx
        have hb := phi_bounds hx
        have hpos : 0 < phi x := by linarith [hb.1]
        have hinv_ge : w ≤ phi x ^ (-(2 * (n : ℤ))) := by
          rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) from by push_cast; ring,
            zpow_natCast, inv_eq_one_div, hw_def]
          have hpow : (2 / Real.pi) ^ (2 * n) = 1 / (Real.pi / 2) ^ (2 * n) := by
            rw [one_div, ← inv_pow, inv_div]
          rw [hpow]
          exact one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hb.2 _)
        have hle1 : phi x ^ (-(2 * (n : ℤ))) ≤ 1 := by
          rw [zpow_neg, inv_le_one_iff₀]
          right
          exact one_le_zpow₀ hb.1 (by positivity)
        have hmul : phi x ^ (-(2 * (n : ℤ))) * phi x ^ (2 * (n : ℤ)) = 1 := by
          rw [← zpow_add₀ hpos.ne']
          simp
        have ht0 : 0 ≤ phi x ^ (2 * (n : ℤ)) := zpow_nonneg hpos.le _
        have htc : phi x ^ (2 * (n : ℤ)) ≤ 1 / w := by
          have hpow : 1 / w = (Real.pi / 2) ^ (2 * n) := by
            rw [hw_def, one_div, ← inv_pow, inv_div]
          rw [hpow, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) from by push_cast; ring, zpow_natCast]
          exact pow_le_pow_left₀ hpos.le hb.2 _
        exact ⟨hinv_ge, hle1, hmul, ht0, htc⟩
    have hr2_eq_zpow : ∀ j : ℕ, (fun x => (w * phi x ^ (2 * (n : ℤ))) ^ j) =
        fun x => w ^ j * phi x ^ (2 * ((n : ℤ) * j)) := by
      intro j
      ext x
      rw [mul_pow]
      congr 1
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    have hr2_int : ∀ j : ℕ,
        IntervalIntegrable (fun x => (w * phi x ^ (2 * (n : ℤ))) ^ j) volume 0 1 := by
      intro j
      rw [hr2_eq_zpow j]
      exact (phi_zpow_integrable ((n : ℤ) * j)).const_mul _
    have hterm2 : ∀ k : ℕ,
        (w * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * f ((n : ℤ) * j)) =
          w * ∫ x in (0 : ℝ)..1, (1 - w * phi x ^ (2 * (n : ℤ))) ^ k := by
      intro k
      congr 1
      have hbin : (fun x : ℝ => (1 - w * phi x ^ (2 * (n : ℤ))) ^ k) =
          fun x => ∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (k.choose j : ℝ) * (w * phi x ^ (2 * (n : ℤ))) ^ j := by
        ext x
        have h := add_pow (-(w * phi x ^ (2 * (n : ℤ)))) 1 k
        calc (1 - w * phi x ^ (2 * (n : ℤ))) ^ k
            = (-(w * phi x ^ (2 * (n : ℤ))) + 1) ^ k := by ring_nf
          _ = ∑ j ∈ Finset.range (k + 1),
                (-(w * phi x ^ (2 * (n : ℤ)))) ^ j * 1 ^ (k - j) * (k.choose j : ℝ) := h
          _ = ∑ j ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ j * (k.choose j : ℝ) * (w * phi x ^ (2 * (n : ℤ))) ^ j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
              ring
      rw [hbin, intervalIntegral.integral_finsetSum (fun j _ => (hr2_int j).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∀ x, (-1 : ℝ) ^ j * (k.choose j : ℝ) * (w * phi x ^ (2 * (n : ℤ))) ^ j =
          ((-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j) * phi x ^ (2 * ((n : ℤ) * j)) := by
        intro x
        rw [show (w * phi x ^ (2 * (n : ℤ))) ^ j = w ^ j * phi x ^ (2 * ((n : ℤ) * j)) from
          congrFun (hr2_eq_zpow j) x]
        ring
      simp_rw [hconst, intervalIntegral.integral_const_mul, f_eq_phi]
    have hpart2 : HasSum (fun k : ℕ => w * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * w ^ j * f ((n : ℤ) * j)) (f (-(n : ℤ))) := by
      refine hasSum_geom_of_bounds (r := fun x => w * phi x ^ (2 * (n : ℤ)))
        (target := fun x => phi x ^ (2 * (-(n : ℤ)))) (c := w) (δ := w)
        hw_pos hw_pos hw_le1
        (fun k => one_sub_pow_integrable hr2_int k)
        (phi_zpow_integrable (-(n : ℤ)))
        hterm2 (f_eq_phi (-(n : ℤ))) ?_ ?_
      · intro x hx
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [phi_zero, zero_zpow _ (mul_ne_zero (by norm_num) hzn_ne)]
          norm_num
        · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
          have hb := phi_bounds hxIoc
          have hpos : 0 < phi x := by linarith [hb.1]
          have hle : w * phi x ^ (2 * (n : ℤ)) ≤ 1 := by
            rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) from by push_cast; ring,
              zpow_natCast, hw_def, ← mul_pow]
            refine pow_le_one₀ (by positivity) ?_
            calc (2 / Real.pi) * phi x ≤ (2 / Real.pi) * (Real.pi / 2) :=
                  mul_le_mul_of_nonneg_left hb.2 h2pi_pos.le
              _ = 1 := by field_simp
          linarith
      · intro x hx
        have hb := phi_bounds hx
        have hpos : 0 < phi x := by linarith [hb.1]
        have h1_le : 1 ≤ phi x ^ (2 * (n : ℤ)) := one_le_zpow₀ hb.1 (by positivity)
        have hge : w ≤ w * phi x ^ (2 * (n : ℤ)) := le_mul_of_one_le_right hw_pos.le h1_le
        have hle : w * phi x ^ (2 * (n : ℤ)) ≤ 1 := by
          rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) from by push_cast; ring,
            zpow_natCast, hw_def, ← mul_pow]
          refine pow_le_one₀ (by positivity) ?_
          calc (2 / Real.pi) * phi x ≤ (2 / Real.pi) * (Real.pi / 2) :=
                mul_le_mul_of_nonneg_left hb.2 h2pi_pos.le
            _ = 1 := by field_simp
        have hmul : (w * phi x ^ (2 * (n : ℤ))) * phi x ^ (2 * (-(n : ℤ))) = w := by
          rw [mul_assoc, ← zpow_add₀ hpos.ne']
          simp
        have ht0 : 0 ≤ phi x ^ (2 * (-(n : ℤ))) := zpow_nonneg hpos.le _
        have htc : phi x ^ (2 * (-(n : ℤ))) ≤ w / w := by
          rw [div_self hw_pos.ne', show 2 * (-(n : ℤ)) = -(2 * (n : ℤ)) by ring, zpow_neg,
            inv_le_one_iff₀]
          right
          exact h1_le
        exact ⟨hge, hle, hmul, ht0, htc⟩
    exact ⟨hpart1, hpart2⟩

end OMA.S_mo_273375_proof

open OMA.S_mo_273375_proof in
theorem OMA.solution : type_of% @OMA.S_mo_273375.main := main_proof
