import OMAReductions.R_mo_322491_R1_H1_R1

namespace OMA.F1M322491

/-- Telescoping with `q n = p n ^ (-(1 - θ))`: each squared relative gap is at most a fixed
multiple of `q n - q (n+1)`, by `exp t ≥ 1 + t` and `log r ≥ 1 - 1/r`. -/
theorem H2_holds : OMA.R_mo_322491_R1_H1_R1.H2 := by
  intro p hp1 hmono θ C hθ hC hgap
  set s : ℝ := 1 - θ with hs
  have hs0 : 0 < s := by linarith
  have hpos : ∀ n, 0 < p n := fun n => lt_of_lt_of_le one_pos (hp1 n)
  set q : ℕ → ℝ := fun n => (p n) ^ (-s) with hq
  have hq0 : ∀ n, 0 < q n := fun n => Real.rpow_pos_of_pos (hpos n) _
  have hq1 : ∀ n, q n ≤ 1 := fun n =>
    Real.rpow_le_one_of_one_le_of_nonpos (hp1 n) (by linarith)
  have hrel : ∀ n, (p (n + 1) - p n) / p n ≤ C * q n := by
    intro n
    rw [div_le_iff₀ (hpos n)]
    have e : (p n) ^ θ = q n * p n := by
      simp only [hq]
      rw [← Real.rpow_add_one (hpos n).ne']
      congr 1
      rw [hs]; ring
    calc p (n + 1) - p n ≤ C * p n ^ θ := hgap n
      _ = C * q n * p n := by rw [e]; ring
  have hD0 : ∀ n, 0 ≤ (p (n + 1) - p n) / p n := fun n =>
    div_nonneg (by linarith [hmono (Nat.le_succ n)]) (hpos n).le
  have key : ∀ n, ((p (n + 1) - p n) / p n) ^ 2 ≤
      C * (1 + C) * (1 + C) ^ s / s * (q n - q (n + 1)) := by
    intro n
    set x := (p (n + 1) - p n) / p n with hx
    have hx0 : 0 ≤ x := hD0 n
    have hxC : x ≤ C * q n := hrel n
    have hxC' : x ≤ C := le_trans hxC (by nlinarith [hq1 n, hq0 n])
    set r := p (n + 1) / p n with hr
    have hr1 : r = 1 + x := by
      rw [hr, hx]
      field_simp [(hpos n).ne']
      ring
    have hrpos : 0 < r := by rw [hr1]; linarith
    have hpn1 : p (n + 1) = p n * r := by
      rw [hr]
      field_simp [(hpos n).ne']
    set A := r ^ s with hA
    have hApos : 0 < A := Real.rpow_pos_of_pos hrpos s
    have hqn1 : q (n + 1) = q n / A := by
      simp only [hq]
      rw [hpn1, Real.mul_rpow (hpos n).le hrpos.le, Real.rpow_neg hrpos.le, hA]
      field_simp
    have hlog : x / (1 + C) ≤ Real.log r := by
      have h1 : 1 - r⁻¹ ≤ Real.log r := Real.one_sub_inv_le_log_of_pos hrpos
      have h2 : x / (1 + C) ≤ 1 - r⁻¹ := by
        have e : 1 - r⁻¹ = x / (1 + x) := by
          rw [hr1]
          field_simp
          ring
        rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      linarith
    have hAlow : 1 + s * (x / (1 + C)) ≤ A := by
      rw [hA, Real.rpow_def_of_pos hrpos]
      have h := Real.add_one_le_exp (Real.log r * s)
      have h2 : s * (x / (1 + C)) ≤ Real.log r * s := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hlog hs0.le
      linarith
    set B := (1 + C) ^ s with hB
    have hBpos : 0 < B := Real.rpow_pos_of_pos (by linarith) s
    have hAup : A ≤ B := by
      rw [hA, hB]
      exact Real.rpow_le_rpow hrpos.le (by rw [hr1]; linarith) hs0.le
    have hdiff : q n - q (n + 1) = q n * ((A - 1) / A) := by
      rw [hqn1]
      field_simp
    rw [hdiff]
    have hy0 : 0 ≤ s * (x / (1 + C)) := mul_nonneg hs0.le (div_nonneg hx0 (by linarith))
    have h1 : s * (x / (1 + C)) / B ≤ (A - 1) / A := by
      rw [div_le_div_iff₀ hBpos hApos]
      have i1 : s * (x / (1 + C)) * A ≤ s * (x / (1 + C)) * B :=
        mul_le_mul_of_nonneg_left hAup hy0
      have i2 : s * (x / (1 + C)) * B ≤ (A - 1) * B :=
        mul_le_mul_of_nonneg_right (by linarith) hBpos.le
      linarith
    have hK : 0 ≤ C * (1 + C) * B / s := by positivity
    calc x ^ 2 = x * x := sq x
      _ ≤ x * (C * q n) := mul_le_mul_of_nonneg_left hxC hx0
      _ = C * (1 + C) * B / s * (q n * (s * (x / (1 + C)) / B)) := by
        field_simp
      _ ≤ C * (1 + C) * B / s * (q n * ((A - 1) / A)) := by
        gcongr
        exact (hq0 n).le
  have hK : 0 ≤ C * (1 + C) * (1 + C) ^ s / s := by
    have : 0 < (1 + C) ^ s := Real.rpow_pos_of_pos (by linarith) s
    positivity
  apply summable_of_sum_range_le (c := C * (1 + C) * (1 + C) ^ s / s) (fun n => sq_nonneg _)
  intro N
  calc ∑ i ∈ Finset.range N, ((p (i + 1) - p i) / p i) ^ 2
      ≤ ∑ i ∈ Finset.range N, C * (1 + C) * (1 + C) ^ s / s * (q i - q (i + 1)) :=
        Finset.sum_le_sum (fun i _ => key i)
    _ = C * (1 + C) * (1 + C) ^ s / s * (q 0 - q N) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ C * (1 + C) * (1 + C) ^ s / s := by
        have h1 := hq0 N
        have h2 := hq1 0
        nlinarith

end OMA.F1M322491

theorem OMA.solution : OMA.R_mo_322491_R1_H1_R1.H2 := OMA.F1M322491.H2_holds
