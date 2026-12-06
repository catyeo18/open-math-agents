import OMAStatements.S_mo_445573
import Mathlib

open Filter Topology

namespace R445573

open OMA.S_mo_445573

lemma ab_pos (n : ℕ) (hn : 0 < n) : 1 ≤ abundancy n := by
  unfold abundancy
  have h1 : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  have := Finset.single_le_sum (f := fun d : ℕ => ((d : ℝ))⁻¹)
    (fun d _ => inv_nonneg.mpr (Nat.cast_nonneg d)) h1
  simpa using this

lemma ab_one : abundancy 1 = 1 := by
  simp [abundancy]

lemma ab_lt (m n : ℕ) (hm : 0 < m) (hn : 1 < n) : abundancy m < abundancy (m * n) := by
  unfold abundancy
  have hsub : m.divisors ⊆ (m * n).divisors :=
    Nat.divisors_subset_of_dvd (by positivity) (dvd_mul_right m n)
  have hmem : m * n ∈ (m * n).divisors := Nat.mem_divisors_self _ (by positivity)
  have hnot : m * n ∉ m.divisors := by
    intro h
    have := Nat.divisor_le h
    have : m * 1 < m * n := Nat.mul_lt_mul_of_pos_left hn hm
    omega
  have := Finset.sum_lt_sum_of_subset (f := fun d : ℕ => ((d : ℝ))⁻¹) hsub hmem hnot
    (by have : (0:ℝ) < (m * n : ℕ) := by positivity
        exact inv_pos.mpr this)
    (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d))
  simpa using this

lemma ab_mul_le (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    abundancy (m * n) ≤ abundancy m * abundancy n := by
  classical
  unfold abundancy
  have hsub : (m * n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨k1, k2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd.1
    refine Finset.mem_image.mpr ⟨(k1, k2), ?_, rfl⟩
    simp [Nat.mem_divisors, h1, h2, hm.ne', hn.ne']
  calc ∑ d ∈ (m * n).divisors, ((d : ℝ))⁻¹
      ≤ ∑ d ∈ (m.divisors ×ˢ n.divisors).image (fun p : ℕ × ℕ => p.1 * p.2), ((d : ℕ) : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d))
    _ ≤ ∑ p ∈ m.divisors ×ˢ n.divisors, (((p.1 * p.2 : ℕ) : ℝ))⁻¹ :=
        Finset.sum_image_le_of_nonneg (fun d _ => inv_nonneg.mpr (Nat.cast_nonneg d))
    _ = (∑ d ∈ m.divisors, ((d : ℝ))⁻¹) * ∑ d ∈ n.divisors, ((d : ℝ))⁻¹ := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast
        rw [mul_inv]

lemma split (x y : ℝ) (hxy : x ≤ y) (N : ℕ) :
    countAt y N = countAt x N +
      (((Finset.Icc 1 N).filter (fun n => x < abundancy n ∧ abundancy n ≤ y)).card : ℝ) := by
  classical
  unfold countAt
  simp only [Finset.natCast_card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : abundancy n ≤ x
  · have h2 : abundancy n ≤ y := h1.trans hxy
    simp [h1, h2, not_lt.mpr h1]
  · by_cases h2 : abundancy n ≤ y
    · simp [h1, h2, lt_of_not_ge h1]
    · simp [h1, h2]

lemma count_ineq (m : ℕ) (hm : 0 < m) (h : ℝ) (hh : 0 < h) (N : ℕ) :
    countAt (1 + h / abundancy m) (N / m) - countAt 1 (N / m) ≤
      countAt (abundancy m + h) N - countAt (abundancy m) N := by
  classical
  have hA := ab_pos m hm
  have hApos : 0 < abundancy m := by linarith
  rw [split 1 (1 + h / abundancy m) (by have := div_pos hh hApos; linarith),
    split (abundancy m) (abundancy m + h) (by linarith)]
  simp only [add_sub_cancel_left, Nat.cast_le]
  apply Finset.card_le_card_of_injOn (fun n => m * n)
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
    have hn1 : 1 < n := by
      rcases Nat.lt_or_ge 1 n with h | h
      · exact h
      · have : n = 1 := by omega
        subst this; rw [ab_one] at h3; exact absurd h3 (lt_irrefl _)
    refine ⟨⟨Nat.mul_pos hm (by omega), ?_⟩, ab_lt m n hm hn1, ?_⟩
    · calc m * n ≤ m * (N / m) := Nat.mul_le_mul_left m h2
        _ ≤ N := Nat.mul_div_le N m
    · calc abundancy (m * n) ≤ abundancy m * abundancy n := ab_mul_le m n hm (by omega)
        _ ≤ abundancy m * (1 + h / abundancy m) :=
          mul_le_mul_of_nonneg_left h4 hApos.le
        _ = abundancy m + h := by field_simp
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hm hab

end R445573

open R445573 OMA.S_mo_445573 in
theorem OMA.solution : type_of% @OMA.S_mo_445573.main := by
  intro F hF m hm h hh _
  set x' := 1 + h / abundancy m
  -- ratio (N / m) / N tends to 1 / m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hratio : Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / m)) := by
    have hlow : Tendsto (fun N : ℕ => 1 / (m : ℝ) - 1 / N) atTop (𝓝 (1 / m)) := by
      have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (tendsto_const_nhds (x := 1 / (m : ℝ))).sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_sub_div _ _ hmR.ne' hNR.ne', div_le_div_iff₀ (by positivity) hNR]
      have h1 : (N : ℝ) < ((N / m : ℕ) : ℝ) * m + m := by
        have := Nat.lt_div_mul_add (a := N) hm
        exact_mod_cast this
      nlinarith
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_div_iff₀ hNR hmR]
      have : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
      rw [le_div_iff₀ hmR] at this
      linarith
  have hdivtop : Tendsto (fun N : ℕ => N / m) atTop atTop := Nat.tendsto_div_const_atTop hm.ne'
  have hlim1 : Tendsto (fun N : ℕ =>
      (countAt x' (N / m) - countAt 1 (N / m)) / N) atTop (𝓝 ((F x' - F 1) * (1 / m))) := by
    have hA : Tendsto (fun M : ℕ => (countAt x' M - countAt 1 M) / M) atTop
        (𝓝 (F x' - F 1)) := by
      have := (hF x').sub (hF 1)
      refine this.congr fun M => ?_
      ring
    have := (hA.comp hdivtop).mul hratio
    refine this.congr' ?_
    filter_upwards [hdivtop.eventually (eventually_gt_atTop 0)] with N hN
    simp only [Function.comp_apply]
    have : ((N / m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  have hlim2 : Tendsto (fun N : ℕ =>
      (countAt (abundancy m + h) N - countAt (abundancy m) N) / N) atTop
      (𝓝 (F (abundancy m + h) - F (abundancy m))) := by
    have := (hF (abundancy m + h)).sub (hF (abundancy m))
    refine this.congr fun M => ?_
    ring
  have := le_of_tendsto_of_tendsto' hlim1 hlim2 (fun N =>
    div_le_div_of_nonneg_right (count_ineq m hm h hh N) (Nat.cast_nonneg N))
  simpa [div_eq_mul_one_div (F x' - F 1)] using this
