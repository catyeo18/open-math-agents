import OMAStatements.S_arxiv_2008_01654
import Mathlib

open MeasureTheory Set Real

lemma halfSpikeIntegral_nonpos {d : ℝ} (hd : d ≤ 0) :
    OMA.S_arxiv_2008_01654.halfSpikeIntegral d = 0 := by
  unfold OMA.S_arxiv_2008_01654.halfSpikeIntegral
  have h_empty : Ioo (0 : ℝ) d = ∅ := Ioo_eq_empty (not_lt.mpr hd)
  simp [h_empty]

lemma halfSpikeIntegral_pos {d : ℝ} (hd : 0 < d) :
    OMA.S_arxiv_2008_01654.halfSpikeIntegral d = Real.sqrt Real.pi := by
  unfold OMA.S_arxiv_2008_01654.halfSpikeIntegral
  let s : Set ℝ := Ioo 0 (Real.pi / 2)
  let φ : ℝ → ℝ := fun θ => d * (Real.sin θ) ^ 2
  let φ' : ℝ → ℝ := fun θ => 2 * d * Real.sin θ * Real.cos θ
  have hs : MeasurableSet s := measurableSet_Ioo
  have hderiv : ∀ θ ∈ s, HasDerivWithinAt φ (φ' θ) s θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin θ ^ 1 * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    have h2 : HasDerivAt φ (d * (2 * Real.sin θ ^ 1 * Real.cos θ)) θ := h1.const_mul d
    have h3 : d * (2 * Real.sin θ ^ 1 * Real.cos θ) = φ' θ := by
      simp only [φ', pow_one]
      ring
    rw [h3] at h2
    exact h2.hasDerivWithinAt
  have hinj : InjOn φ s := by
    intro a ha b hb hab
    have ha_mem : a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ha.1, Real.pi_pos], ha.2.le⟩
    have hb_mem : b ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hb.1, Real.pi_pos], hb.2.le⟩
    have hsin_sq : Real.sin a ^ 2 = Real.sin b ^ 2 := mul_left_cancel₀ hd.ne' hab
    have hsin_a : 0 ≤ Real.sin a := Real.sin_nonneg_of_mem_Icc ⟨ha.1.le, ha.2.le.trans (by linarith [Real.pi_pos])⟩
    have hsin_b : 0 ≤ Real.sin b := Real.sin_nonneg_of_mem_Icc ⟨hb.1.le, hb.2.le.trans (by linarith [Real.pi_pos])⟩
    have hsin_eq : Real.sin a = Real.sin b := by
      nlinarith [sq_nonneg (Real.sin a - Real.sin b)]
    exact Real.injOn_sin ha_mem hb_mem hsin_eq
  have himg : φ '' s = Ioo 0 d := by
    ext u
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsin_lt : Real.sin θ < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcos_pos]
      have hsin_sq_lt : Real.sin θ ^ 2 < 1 := by nlinarith
      refine ⟨mul_pos hd (sq_pos_of_pos hsin_pos), ?_⟩
      change d * Real.sin θ ^ 2 < d
      nlinarith
    · intro hu
      let y := Real.sqrt (u / d)
      have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
      have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hu.1 hd)
      have hy_sq : y ^ 2 = u / d := Real.sq_sqrt (div_nonneg hu.1.le hd.le)
      have hy_lt1 : y < 1 := by
        have : y ^ 2 < 1 := by rw [hy_sq, div_lt_one hd]; exact hu.2
        nlinarith
      refine ⟨Real.arcsin y, ⟨Real.arcsin_pos.mpr hy_pos, Real.arcsin_lt_pi_div_two.mpr hy_lt1⟩, ?_⟩
      simp only [φ, Real.sin_arcsin (by linarith : -1 ≤ y) hy_lt1.le, hy_sq]
      field_simp [hd.ne']
  have hsub := integral_image_eq_integral_abs_deriv_smul hs hderiv hinj (fun u => u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ))
  rw [himg] at hsub
  have hint : ∫ u in Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) = Real.pi := by
    rw [hsub]
    have hcongr : Set.EqOn (fun θ => |φ' θ| • ((φ θ) ^ (-(1 / 2) : ℝ) * (d - φ θ) ^ (-(1 / 2) : ℝ))) (fun _ => (2 : ℝ)) s := by
      intro θ hθ
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hφ'_pos : 0 < φ' θ := by positivity
      have h1 : φ θ = (Real.sqrt d * Real.sin θ) ^ 2 := by
        simp only [φ, mul_pow, Real.sq_sqrt hd.le]
      have h2 : d - φ θ = (Real.sqrt d * Real.cos θ) ^ 2 := by
        simp only [φ]
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith [Real.sq_sqrt hd.le]
      have ha : 0 < Real.sqrt d * Real.sin θ := mul_pos (Real.sqrt_pos.mpr hd) hsin_pos
      have hb : 0 < Real.sqrt d * Real.cos θ := mul_pos (Real.sqrt_pos.mpr hd) hcos_pos
      have hr1 : ((Real.sqrt d * Real.sin θ) ^ 2) ^ (-(1 / 2) : ℝ) = (Real.sqrt d * Real.sin θ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha)]
        norm_num [Real.rpow_neg_one]
      have hr2 : ((Real.sqrt d * Real.cos θ) ^ 2) ^ (-(1 / 2) : ℝ) = (Real.sqrt d * Real.cos θ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]
        norm_num [Real.rpow_neg_one]
      simp only [smul_eq_mul, abs_of_pos hφ'_pos]
      rw [h2, h1, hr1, hr2]
      simp only [φ']
      have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
      field_simp [ha.ne', hb.ne', hsin_pos.ne', hcos_pos.ne', (Real.sqrt_pos.mpr hd).ne']
      nlinarith [hsd]
    rw [setIntegral_congr_fun hs hcongr]
    simp only [setIntegral_const, smul_eq_mul, Measure.real_def, s, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi / 2)]
    ring
  rw [hint, Real.Gamma_one_half_eq]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [hpi.ne']
  exact (Real.sq_sqrt Real.pi_pos.le).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  constructor
  · split_ifs with h
    · exact halfSpikeIntegral_pos (sub_pos.mpr h)
    · exact halfSpikeIntegral_nonpos (sub_nonpos.mpr (not_lt.mp h))
  · split_ifs with h
    · exact halfSpikeIntegral_pos (sub_pos.mpr h)
    · exact halfSpikeIntegral_nonpos (sub_nonpos.mpr (not_lt.mp h))
