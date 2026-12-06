import OMAStatements.S_mo_252660
import Mathlib

namespace OMA.P_mo_252660

open MeasureTheory Metric
open scoped ENNReal

lemma tsum_le_card {α : Type*} (g : α → ℝ≥0∞) (c : ℝ≥0∞) (N : ℕ) (hg : ∀ a, g a ≤ c)
    (hcard : ∀ s : Finset α, s.card ≤ N) : ∑' a, g a ≤ N * c := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ a ∈ s, g a ≤ ∑ _a ∈ s, c := Finset.sum_le_sum fun a _ => hg a
    _ = s.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * c := by gcongr; exact_mod_cast hcard s

lemma packing {n : ℕ} (d : ℝ) (hd : 0 < d) (R : ℝ) (hR : 0 < R)
    (T : Finset (EuclideanSpace ℝ (Fin n)))
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d ≤ dist x y) (hin : ∀ x ∈ T, ‖x‖ < R) :
    (T.card : ℝ) * (d / 2) ^ n ≤ (R + d / 2) ^ n := by
  have hd2 : 0 < d / 2 := by linarith
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint (fun x => ball x (d / 2)) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hsub : (⋃ x ∈ T, ball x (d / 2)) ⊆ ball 0 (R + d / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [mem_ball] at hz ⊢
    have := hin x hx
    rw [dist_zero_right]
    have h3 := dist_triangle z x 0
    rw [dist_zero_right, dist_zero_right] at h3
    linarith
  have hmeas := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hsub
  rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)] at hmeas
  simp only [Measure.addHaar_ball_of_pos volume _ hd2,
    Measure.addHaar_ball_of_pos volume _ (by linarith : (0 : ℝ) < R + d / 2),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul] at hmeas
  have hV : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := measure_ball_pos _ _ one_pos
  have hVt : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hmeas
  have h2 : ↑T.card * ENNReal.ofReal ((d / 2) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ ≤
      ENNReal.ofReal ((R + d / 2) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by gcongr
  simp only [mul_assoc, ENNReal.mul_inv_cancel hV.ne' hVt, mul_one] at h2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

end OMA.P_mo_252660

open MeasureTheory Metric OMA.P_mo_252660 in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_252660.main := by
  intro n d hd f hf hm S h0 hsep
  let κ : S → ℕ := fun x => ⌊‖(x : EuclideanSpace ℝ (Fin n))‖ / d⌋₊
  let g : S → ℝ≥0∞ := fun x => ENNReal.ofReal (f ‖(x : EuclideanSpace ℝ (Fin n))‖)
  have hsplit : ∑' x : S, g x = ∑' k : ℕ, ∑' x : {x : S // κ x = k}, g x := by
    rw [← (Equiv.sigmaFiberEquiv κ).tsum_eq, ENNReal.tsum_sigma']
    rfl
  show ∑' x : S, g x ≤ _
  rw [hsplit]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have hlt : ∀ x : {x : S // κ x = k}, ‖((x : S) : EuclideanSpace ℝ (Fin n))‖ < (k + 1) * d := by
    intro x
    have h1 := Nat.lt_floor_add_one (‖((x : S) : EuclideanSpace ℝ (Fin n))‖ / d)
    rw [show ⌊‖((x : S) : EuclideanSpace ℝ (Fin n))‖ / d⌋₊ = k from x.2] at h1
    rwa [div_lt_iff₀ hd] at h1
  have hge : ∀ x : {x : S // κ x = k}, (k : ℝ) * d ≤ ‖((x : S) : EuclideanSpace ℝ (Fin n))‖ := by
    intro x
    have h1 := Nat.floor_le (div_nonneg (norm_nonneg ((x : S) : EuclideanSpace ℝ (Fin n))) hd.le)
    rw [show ⌊‖((x : S) : EuclideanSpace ℝ (Fin n))‖ / d⌋₊ = k from x.2] at h1
    rwa [le_div_iff₀ hd] at h1
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have hzero : ∀ x : {x : S // κ x = 0}, ((x : S) : EuclideanSpace ℝ (Fin n)) = 0 := by
      intro x
      by_contra hne
      have hx := hlt x
      simp only [CharP.cast_eq_zero, zero_add, one_mul] at hx
      have : (x : S) ≠ ⟨0, h0⟩ := fun h => hne (by rw [h])
      have hd' : d ≤ dist ((x : S) : EuclideanSpace ℝ (Fin n)) 0 :=
        hsep (x : S).2 h0 (fun h => this (Subtype.ext h))
      rw [dist_zero_right] at hd'
      linarith
    have := tsum_le_card (fun x : {x : S // κ x = 0} => g x) (ENNReal.ofReal (f 0)) 1
      (fun x => by simp only [g, hzero x, norm_zero, le_refl])
      (fun s => Finset.card_le_one.2 fun a _ b _ =>
        Subtype.ext (Subtype.ext ((hzero a).trans (hzero b).symm)))
    simpa using this
  · rw [if_neg hk]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have hbound := tsum_le_card (fun x : {x : S // κ x = k} => g x)
      (ENNReal.ofReal (f (k * d))) ((2 * k + 3) ^ n)
      (fun x => by
        apply ENNReal.ofReal_le_ofReal
        apply hm
        · show d ≤ (k : ℝ) * d
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith
        · show d ≤ ‖((x : S) : EuclideanSpace ℝ (Fin n))‖
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith [hge x]
        · exact hge x)
      (fun s => by
        have hT := packing d hd ((k + 1) * d) (by positivity)
          (s.image fun x : {x : S // κ x = k} => ((x.1 : S) : EuclideanSpace ℝ (Fin n)))
          (by
            intro x hx y hy hxy
            simp only [Finset.mem_image] at hx hy
            obtain ⟨a, _, rfl⟩ := hx
            obtain ⟨b, _, rfl⟩ := hy
            exact hsep a.1.2 b.1.2 (fun h => hxy (by rw [h])))
          (by
            intro x hx
            simp only [Finset.mem_image] at hx
            obtain ⟨a, _, rfl⟩ := hx
            exact hlt a)
        rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Subtype.ext h))] at hT
        have e : ((k : ℝ) + 1) * d + d / 2 = (2 * k + 3) * (d / 2) := by ring
        rw [e, mul_pow] at hT
        have hpos : 0 < (d / 2) ^ n := by positivity
        have : (s.card : ℝ) ≤ (2 * k + 3) ^ n := le_of_mul_le_mul_right hT hpos
        exact_mod_cast this)
    refine hbound.trans (le_of_eq ?_)
    push_cast
    ring
