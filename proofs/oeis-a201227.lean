import OMAStatements.S_oeis_a201227
import Mathlib

namespace OMA.P_oeis_a201227

open OMA.S_oeis_a201227 Filter Topology

theorem rec3 (k : ℕ) : a (k + 4) = 19 * a (k + 3) - 19 * a (k + 2) + a (k + 1) := rfl

theorem rec2 : ∀ k, a (k + 3) = 18 * a (k + 2) - a (k + 1) + 594000 := by
  intro k
  induction k with
  | zero => norm_num [a]
  | succ k ih =>
    have h := rec3 k
    show a (k + 4) = 18 * a (k + 3) - a (k + 2) + 594000
    linarith

noncomputable def r : ℝ := 9 + 4 * Real.sqrt 5
noncomputable def s : ℝ := 9 - 4 * Real.sqrt 5
noncomputable def A' : ℝ := ((4603500 : ℝ) - s * 256500) / (r - s)
noncomputable def B' : ℝ := (r * 256500 - (4603500 : ℝ)) / (r - s)

theorem sq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem s5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 := by
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq5]

theorem r_sq : r ^ 2 = 18 * r - 1 := by unfold r; nlinarith [sq5]
theorem s_sq : s ^ 2 = 18 * s - 1 := by unfold s; nlinarith [sq5]
theorem rs_ne : r - s ≠ 0 := by
  unfold r s; have := s5_bounds; intro h; linarith

theorem closed : ∀ k : ℕ, ((a (k + 1) : ℝ) + 37125 = A' * r ^ k + B' * s ^ k) ∧
    ((a (k + 2) : ℝ) + 37125 = A' * r ^ (k + 1) + B' * s ^ (k + 1)) := by
  intro k
  induction k with
  | zero =>
    have hne := rs_ne
    constructor
    · have : (a 1 : ℝ) = 219375 := by norm_num [a]
      rw [this]; unfold A' B'; field_simp; ring
    · have : (a 2 : ℝ) = 4566375 := by norm_num [a]
      rw [this]; unfold A' B'; field_simp; ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := rec2 k
    have hR : ((a (k + 3) : ℤ) : ℝ) = 18 * (a (k + 2) : ℝ) - (a (k + 1) : ℝ) + 594000 := by
      rw [h]; push_cast; ring
    show (a (k + 3) : ℝ) + 37125 = A' * r ^ (k + 2) + B' * s ^ (k + 2)
    rw [hR]
    have e1 : r ^ (k + 2) = 18 * r ^ (k + 1) - r ^ k := by
      have := r_sq; rw [pow_succ, pow_succ, mul_assoc, ← sq, this]; ring
    have e2 : s ^ (k + 2) = 18 * s ^ (k + 1) - s ^ k := by
      have := s_sq; rw [pow_succ, pow_succ, mul_assoc, ← sq, this]; ring
    rw [e1, e2]
    linarith [ih.1, ih.2]

end OMA.P_oeis_a201227

open OMA.S_oeis_a201227 OMA.P_oeis_a201227 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a201227.main := by
  have hb := s5_bounds
  have hr1 : 1 < r := by unfold r; linarith
  have hs0 : 0 < s := by unfold s; linarith
  have hs1 : s < 1 := by unfold s; linarith
  have hrs : 0 < r - s := by linarith
  have hA : 0 < A' := by
    unfold A'
    apply div_pos _ hrs
    nlinarith
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hq0 : 0 ≤ s / r := by positivity
  have hq1 : s / r < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hi0 : 0 ≤ 1 / r := by positivity
  have hi1 : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
  have t1 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one hi0 hi1
  have hN : Tendsto (fun k : ℕ => A' * r + B' * s * (s / r) ^ k - 37125 * (1 / r) ^ k)
      atTop (𝓝 (A' * r)) := by
    have := ((t1.const_mul (B' * s)).sub (t2.const_mul 37125)).const_add (A' * r)
    simpa [add_sub_assoc] using this
  have hD : Tendsto (fun k : ℕ => A' + B' * (s / r) ^ k - 37125 * (1 / r) ^ k)
      atTop (𝓝 A') := by
    have := ((t1.const_mul B').sub (t2.const_mul 37125)).const_add A'
    simpa [add_sub_assoc] using this
  have hlim := hN.div hD hA.ne'
  have hval : A' * r / A' = 9 + 4 * Real.sqrt 5 := by
    rw [mul_div_cancel_left₀ _ hA.ne']; rfl
  rw [hval] at hlim
  refine hlim.congr fun k => ?_
  have hrk : 0 < r ^ k := pow_pos (by linarith) k
  have c1 := (closed k).1
  have c2 := (closed k).2
  have ea : (a (k + 1 + 1) : ℝ) = A' * r ^ (k + 1) + B' * s ^ (k + 1) - 37125 := by
    linarith
  have eb : (a (k + 1) : ℝ) = A' * r ^ k + B' * s ^ k - 37125 := by linarith
  rw [ea, eb]
  have hrk' : r ^ k ≠ 0 := hrk.ne'
  have hr0 : r ≠ 0 := by linarith
  simp only [Pi.div_apply]
  rw [div_pow, div_pow, one_pow]
  field_simp
  ring
