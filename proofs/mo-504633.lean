import OMAStatements.S_mo_504633
import Mathlib

/-!
# Proof of OMA.S_mo_504633.main

Proves both volume-growth bounds for the `r`-neighborhood `K + closedBall 0 r`
of a compact convex body `K ⊆ ℝⁿ` satisfying `closedBall c ρ ⊆ K ⊆ closedBall d R`:
* **Lower bound:** translating `K` by `-d` embeds `K'' := (-d) +ᵥ K` into
  `closedBall 0 R`, so `(r / R) • K'' ⊆ closedBall 0 r`. By convexity-free
  containment `(1 + r / R) • K'' ⊆ K'' + (r / R) • K'' ⊆ K'' + closedBall 0 r`,
  homogeneity and translation invariance of Lebesgue measure yield
  `((1 + r / R)^n - 1) * V ≤ W - V`.
* **Upper bound:** translating `K` by `-c` puts `closedBall 0 ρ` inside
  `K' := (-c) +ᵥ K`, so `closedBall 0 r ⊆ (r / ρ) • K'`. By convexity of `K'`,
  `K' + closedBall 0 r ⊆ K' + (r / ρ) • K' ⊆ (1 + r / ρ) • K'`, yielding
  `W - V ≤ ((1 + r / ρ)^n - 1) * V`.
-/

namespace OMA.Proof_mo_504633

open MeasureTheory Metric
open scoped Pointwise

private lemma volume_vadd_add_ball {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    volume ((v +ᵥ K) + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) =
      volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
  have heq : (v +ᵥ K) + closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
      v +ᵥ (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
    ext z
    constructor
    · rintro ⟨x, hx, b, hb, rfl⟩
      rcases hx with ⟨k, hk, rfl⟩
      refine ⟨k + b, ⟨k, hk, b, hb, rfl⟩, ?_⟩
      simp [vadd_eq_add, add_assoc]
    · rintro ⟨z', ⟨k, hk, b, hb, rfl⟩, rfl⟩
      refine ⟨v +ᵥ k, ⟨k, hk, rfl⟩, b, hb, ?_⟩
      simp [vadd_eq_add, add_assoc]
  rw [heq, measure_vadd]

private lemma volume_smul_euclidean {n : ℕ} {t : ℝ} (ht : 0 < t)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    (volume (t • S)).toReal = t ^ n * (volume S).toReal := by
  rw [Measure.addHaar_smul volume t S, finrank_euclideanSpace_fin, abs_of_pos (pow_pos ht n)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le n)]

end OMA.Proof_mo_504633

section Solution

open MeasureTheory Metric
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK_comp hK_conv c d r ρ R hr hρ hR h_in h_out V W
  have hK_lt : volume K < ⊤ := hK_comp.measure_lt_top
  have hKW_comp : IsCompact (K + closedBall 0 r) := hK_comp.add (isCompact_closedBall 0 r)
  have hKW_lt : volume (K + closedBall 0 r) < ⊤ := hKW_comp.measure_lt_top
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hK0 : K + closedBall (0 : EuclideanSpace ℝ (Fin n)) 0 = K := by
      ext z
      simp
    have hW_eq : W = V := by
      simp only [W, V, hK0]
    simp [hW_eq]
  · constructor
    · let K'' : Set (EuclideanSpace ℝ (Fin n)) := (-d) +ᵥ K
      have hK''_sub : K'' ⊆ closedBall 0 R := by
        rintro x ⟨k, hk, rfl⟩
        have hkR : dist k d ≤ R := h_out hk
        simpa [vadd_eq_add, Metric.mem_closedBall, dist_zero_right, dist_eq_norm,
          neg_add_eq_sub] using hkR
      have hsmul_sub : (r / R) • K'' ⊆ closedBall 0 r := by
        rintro y ⟨x, hx, rfl⟩
        have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hK''_sub hx
        have hrR : 0 ≤ r / R := div_nonneg hr hR.le
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hrR]
        exact (mul_le_mul_of_nonneg_left hxR hrR).trans_eq (div_mul_cancel₀ r hR.ne')
      have hinc_low : (1 + r / R) • K'' ⊆ K'' + closedBall 0 r := by
        rintro z ⟨x, hx, rfl⟩
        refine ⟨x, hx, (r / R) • x, hsmul_sub ⟨x, hx, rfl⟩, ?_⟩
        dsimp only
        rw [add_smul, one_smul]
      have hmeas_low : volume ((1 + r / R) • K'') ≤ volume (K + closedBall 0 r) := by
        rw [← OMA.Proof_mo_504633.volume_vadd_add_ball (-d) K r]
        exact measure_mono hinc_low
      have h1R : 0 < 1 + r / R := by positivity
      have hV_eq : (volume K'').toReal = V := by
        simp [K'', V, measure_vadd]
      have hW_ge : (1 + r / R) ^ n * V ≤ W := by
        have htr := ENNReal.toReal_mono hKW_lt.ne hmeas_low
        rw [OMA.Proof_mo_504633.volume_smul_euclidean h1R K'', hV_eq] at htr
        exact htr
      linarith
    · let K' : Set (EuclideanSpace ℝ (Fin n)) := (-c) +ᵥ K
      have hK'_sup : closedBall 0 ρ ⊆ K' := by
        intro x hx
        have hcx : c + x ∈ closedBall c ρ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        refine ⟨c + x, h_in hcx, ?_⟩
        simp [vadd_eq_add]
      have hball_sub : closedBall 0 r ⊆ (r / ρ) • K' := by
        intro y hy
        refine ⟨(ρ / r) • y, hK'_sup ?_, ?_⟩
        · have hyr : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
          have hρr : 0 ≤ ρ / r := div_nonneg hρ.le hr
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρr]
          exact (mul_le_mul_of_nonneg_left hyr hρr).trans_eq (div_mul_cancel₀ ρ hr_pos.ne')
        · dsimp only
          rw [smul_smul, show (r / ρ) * (ρ / r) = 1 by field_simp [hr_pos.ne', hρ.ne'], one_smul]
      have h1ρ : 0 < 1 + r / ρ := by positivity
      have hK'_conv : Convex ℝ K' := hK_conv.vadd (-c)
      have hinc_high : K' + closedBall 0 r ⊆ (1 + r / ρ) • K' := by
        rintro z ⟨k₁, hk₁, b, hb, rfl⟩
        rcases hball_sub hb with ⟨k₂, hk₂, rfl⟩
        let a₁ : ℝ := 1 / (1 + r / ρ)
        let a₂ : ℝ := (r / ρ) / (1 + r / ρ)
        have ha₁ : 0 ≤ a₁ := by positivity
        have ha₂ : 0 ≤ a₂ := by positivity
        have ha_sum : a₁ + a₂ = 1 := by
          simp only [a₁, a₂]
          field_simp [h1ρ.ne']
        refine ⟨a₁ • k₁ + a₂ • k₂, hK'_conv hk₁ hk₂ ha₁ ha₂ ha_sum, ?_⟩
        dsimp only
        rw [smul_add, smul_smul, smul_smul]
        simp only [a₁, a₂, mul_div_cancel₀ _ h1ρ.ne', one_smul]
      have hmeas_high : volume (K + closedBall 0 r) ≤ volume ((1 + r / ρ) • K') := by
        rw [← OMA.Proof_mo_504633.volume_vadd_add_ball (-c) K r]
        exact measure_mono hinc_high
      have hV_eq : (volume K').toReal = V := by
        simp [K', V, measure_vadd]
      have hscaled_lt : volume ((1 + r / ρ) • K') ≠ ⊤ := by
        rw [Measure.addHaar_smul volume (1 + r / ρ) K']
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simpa [K', measure_vadd] using hK_lt.ne)
      have hW_le : W ≤ (1 + r / ρ) ^ n * V := by
        have htr := ENNReal.toReal_mono hscaled_lt hmeas_high
        rw [OMA.Proof_mo_504633.volume_smul_euclidean h1ρ K', hV_eq] at htr
        exact htr
      linarith

end Solution
