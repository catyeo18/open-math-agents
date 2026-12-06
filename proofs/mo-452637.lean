import OMAStatements.S_mo_452637
import Mathlib

open Filter Topology Finset Real

namespace OMA.P_mo_452637

/-- Rising factorial `(s)_n` as a real number. -/
noncomputable def P (s : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval s

lemma P_zero (s : ℝ) : P s 0 = 1 := by simp [P]

lemma P_succ (s : ℝ) (n : ℕ) : P s (n + 1) = P s n * (s + n) := by
  simp [P, ascPochhammer_succ_eval]

lemma P_add (s : ℝ) (m n : ℕ) : P s (m + n) = P s m * P (s + m) n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [← add_assoc, P_succ, ih, P_succ]
    push_cast
    ring

lemma P_succ_left (s : ℝ) (n : ℕ) : P s (n + 1) = s * P (s + 1) n := by
  rw [add_comm n 1, P_add, P_succ, P_zero]
  push_cast
  ring

lemma P_ne_zero {s : ℝ} (hs : ∀ k : ℕ, s ≠ -k) (n : ℕ) : P s n ≠ 0 := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ]
    refine mul_ne_zero ih ?_
    intro h
    exact hs n (by linarith)

lemma P_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < P s n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity

lemma P_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (n : ℕ) : P s n ≤ P t n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ, P_succ]
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_le_mul ih (by linarith) (by linarith) ((P_pos (by linarith) n).le)

lemma P_ge {s : ℝ} (hs : 1 ≤ s) (n : ℕ) (hn : 1 ≤ n) : s ≤ P s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [P_succ, P_zero]
    · rw [P_succ]
      have h1 := ih hpos
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith

lemma P_neg_nat {k n : ℕ} (h : k < n) : P (-(k : ℝ)) n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show k + r + 1 = (k + 1) + r by ring, P_add, P_succ]
  simp

/-- The hypergeometric coefficient `(a)_n (b)_n / ((c)_n n!)`. -/
noncomputable def T (a b c : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ))⁻¹ * P a n * P b n * (P c n)⁻¹

lemma T_zero (a b c : ℝ) : T a b c 0 = 1 := by simp [T, P_zero]

lemma T_succ (a b c : ℝ) (n : ℕ) :
    T a b c (n + 1) = T a b c n * ((a + n) * (b + n) / ((c + n) * (n + 1))) := by
  simp only [T, P_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv, div_eq_mul_inv]
  push_cast
  ring

lemma hyp_eq (a b c x : ℝ) : ordinaryHypergeometric a b c x = ∑' n, T a b c n * x ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  rfl

lemma one_le_radius {a b c : ℝ} (hc : ∀ k : ℕ, c ≠ -k) :
    (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
  by_cases ha : ∃ k : ℕ, a = -k
  · obtain ⟨k, rfl⟩ := ha
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  by_cases hb : ∃ k : ℕ, b = -k
  · obtain ⟨k, rfl⟩ := hb
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact le_top
  push Not at ha hb
  rw [ordinaryHypergeometricSeries_radius_eq_one]
  intro kn
  refine ⟨fun h => ha kn (by linarith), fun h => hb kn (by linarith), fun h => hc kn (by linarith)⟩

lemma summable_T {a b c x : ℝ} (hc : ∀ k : ℕ, c ≠ -k) (hx : |x| < 1) :
    Summable (fun n => |T a b c n * x ^ n|) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    refine lt_of_lt_of_le ?_ (one_le_radius hc)
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hx
  have := (ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply hmem
  refine this.congr fun n => ?_
  rw [ordinaryHypergeometricSeries_apply_eq, Real.norm_eq_abs, smul_eq_mul]
  rfl

section Gauss1

variable {α β γ : ℝ}

lemma ratio_bound (hs : α + β < γ) : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    0 < α + n ∧ 0 < β + n ∧ 0 < γ + n ∧
    (α + n) * (β + n) ≤ (γ + n) * (n - (γ - α - β) / 2) := by
  set δ := (γ - α - β) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have h0 := div_nonneg (abs_nonneg (α * β + γ * δ)) hδpos.le
  obtain ⟨N, hN⟩ := exists_nat_gt (|α| + |β| + |γ| + |α * β + γ * δ| / δ + 1)
  have hA := abs_nonneg α
  have hB := abs_nonneg β
  have hG := abs_nonneg γ
  refine ⟨N, ?_, fun n hn => ?_⟩
  · have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : |α * β + γ * δ| / δ < n := by linarith
  refine ⟨by linarith [neg_abs_le α], by linarith [neg_abs_le β], by linarith [neg_abs_le γ], ?_⟩
  have h2 : α * β + γ * δ ≤ δ * n := by
    have := le_abs_self (α * β + γ * δ)
    rw [div_lt_iff₀ hδpos] at h1
    linarith
  have e : (α + n) * (β + n) - (γ + n) * (n - δ) = α * β + γ * δ - δ * n := by
    rw [hδ]; ring
  linarith

lemma T_decay (hs : α + β < γ) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |T α β γ n| ≤ C * ((n : ℝ) ^ (1 + (γ - α - β) / 2))⁻¹ := by
  set p := 1 + (γ - α - β) / 2 with hp
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  obtain ⟨N, hN1, hN⟩ := ratio_bound hs
  set g : ℕ → ℝ := fun n => |T α β γ n| * (n : ℝ) ^ p with hg
  have hstep : ∀ n : ℕ, N ≤ n → g (n + 1) ≤ g n := by
    intro n hn
    obtain ⟨ha, hb, hc, hineq⟩ := hN n hn
    have hn0 : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hr0 : 0 ≤ (α + n) * (β + n) / ((γ + n) * (n + 1)) := by positivity
    have hr1 : (α + n) * (β + n) / ((γ + n) * (n + 1)) ≤ ((n : ℝ) / (n + 1)) ^ p := by
      have hb1 := one_add_mul_self_le_rpow_one_add (s := -1 / ((n : ℝ) + 1))
        (by rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]; linarith) hp1
      have e1 : (1 : ℝ) + -1 / (n + 1) = n / (n + 1) := by field_simp; ring
      rw [e1] at hb1
      refine le_trans ?_ hb1
      rw [div_le_iff₀ (by positivity)]
      have : 1 + p * (-1 / ((n : ℝ) + 1)) = (n - (γ - α - β) / 2) / (n + 1) := by
        rw [hp]; field_simp; ring
      rw [this]
      have : (n - (γ - α - β) / 2) / ((n : ℝ) + 1) * ((γ + n) * (n + 1)) =
          (γ + n) * (n - (γ - α - β) / 2) := by field_simp
      linarith
    simp only [hg]
    rw [T_succ, abs_mul, abs_of_nonneg hr0]
    push_cast
    have hpow : ((n : ℝ) / (n + 1)) ^ p * ((n : ℝ) + 1) ^ p = (n : ℝ) ^ p := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    calc |T α β γ n| * ((α + n) * (β + n) / ((γ + n) * (n + 1))) * ((n : ℝ) + 1) ^ p
        ≤ |T α β γ n| * ((n : ℝ) / (n + 1)) ^ p * ((n : ℝ) + 1) ^ p := by
          gcongr
      _ = |T α β γ n| * (n : ℝ) ^ p := by rw [mul_assoc, hpow]
  have hmono : ∀ n : ℕ, N ≤ n → g n ≤ g N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hstep n hn).trans ih
  set C := ∑ m ∈ range (N + 1), g m
  have hg0 : ∀ m, 0 ≤ g m := fun m => by simp only [hg]; positivity
  have hle : ∀ n, g n ≤ C := by
    intro n
    rcases le_or_gt n N with h | h
    · exact single_le_sum (fun m _ => hg0 m) (mem_range.mpr (Nat.lt_succ_of_le h))
    · exact (hmono n h.le).trans
        (single_le_sum (fun m _ => hg0 m) (mem_range.mpr (Nat.lt_succ_self N)))
  refine ⟨C, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn0 p
  have := hle n
  simp only [hg] at this
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  exact this

lemma summable_T1 (hs : α + β < γ) : Summable (T α β γ) := by
  obtain ⟨C, hC⟩ := T_decay hs
  have hp : 1 < 1 + (γ - α - β) / 2 := by linarith
  have hsum : Summable (fun n : ℕ => C * ((n : ℝ) ^ (1 + (γ - α - β) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact hC n hn

lemma tendsto_nT (hs : α + β < γ) :
    Tendsto (fun N : ℕ => (N : ℝ) * T α β γ N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := T_decay hs
  set δ := (γ - α - β) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-δ)) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop hδpos).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hN0]
  have h := hC N hN
  have e : (N : ℝ) * ((N : ℝ) ^ (1 + δ))⁻¹ = (N : ℝ) ^ (-δ) := by
    rw [Real.rpow_add hN0, Real.rpow_one, Real.rpow_neg hN0.le]
    field_simp
  calc (N : ℝ) * |T α β γ N| ≤ N * (C * ((N : ℝ) ^ (1 + δ))⁻¹) :=
        mul_le_mul_of_nonneg_left h hN0.le
    _ = C * (N : ℝ) ^ (-δ) := by rw [← e]; ring

lemma T_shift (hγ : γ ≠ 0) (n : ℕ) : T α β (γ + 1) n = T α β γ n * (γ / (γ + n)) := by
  have h := P_succ_left γ n
  rw [P_succ] at h
  have e : P (γ + 1) n = P γ n * (γ + n) / γ := by
    rw [eq_div_iff hγ]; linarith
  simp only [T, e, div_eq_mul_inv, mul_inv, inv_inv]
  ring

lemma contig_partial (hγ : ∀ k : ℕ, γ ≠ -k) (N : ℕ) :
    ∑ n ∈ range N, (γ * (γ - α - β) * T α β γ n - (γ - α) * (γ - β) * T α β (γ + 1) n) =
      -(γ * N * T α β γ N) := by
  have hγ0 : γ ≠ 0 := by simpa using hγ 0
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, T_shift hγ0, T_succ]
    have h1 : γ + N ≠ 0 := fun h => hγ N (by linarith)
    have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma gauss_contig (hγ : ∀ k : ℕ, γ ≠ -k) (hs : α + β < γ) :
    γ * (γ - α - β) * ∑' n, T α β γ n = (γ - α) * (γ - β) * ∑' n, T α β (γ + 1) n := by
  have hS1 : Summable (T α β γ) := summable_T1 hs
  have hS2 : Summable (T α β (γ + 1)) := summable_T1 (by linarith)
  have hs3 : Summable (fun n => γ * (γ - α - β) * T α β γ n -
      (γ - α) * (γ - β) * T α β (γ + 1) n) :=
    (hS1.mul_left _).sub (hS2.mul_left _)
  have hsum : HasSum (fun n => γ * (γ - α - β) * T α β γ n -
      (γ - α) * (γ - β) * T α β (γ + 1) n) 0 := by
    rw [hs3.hasSum_iff_tendsto_nat]
    simp_rw [contig_partial (α := α) (β := β) hγ]
    have := ((tendsto_nT (α := α) (β := β) (γ := γ) hs).const_mul γ).neg
    simpa [mul_assoc] using this
  have h0 := hsum.tsum_eq
  rw [(hS1.mul_left _).tsum_sub (hS2.mul_left _), tsum_mul_left, tsum_mul_left] at h0
  linarith

lemma gauss_iter (hγ : ∀ k : ℕ, γ ≠ -k) (hs : α + β < γ) (m : ℕ) :
    (∑' n, T α β γ n) * (P γ m * P (γ - α - β) m) =
      P (γ - α) m * P (γ - β) m * ∑' n, T α β (γ + m) n := by
  induction m with
  | zero => simp [P_zero]
  | succ m ih =>
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hγm : ∀ k : ℕ, γ + m ≠ -k := fun k h => hγ (k + m) (by push_cast; linarith)
    have hc := gauss_contig (α := α) (β := β) hγm (by linarith)
    rw [P_succ, P_succ, P_succ, P_succ]
    have e : γ + ((m + 1 : ℕ) : ℝ) = γ + m + 1 := by push_cast; ring
    rw [e]
    calc (∑' n, T α β γ n) * (P γ m * (γ + m) * (P (γ - α - β) m * (γ - α - β + m)))
        = (γ + m) * (γ - α - β + m) * ((∑' n, T α β γ n) * (P γ m * P (γ - α - β) m)) := by
          ring
      _ = (γ + m) * (γ - α - β + m) * (P (γ - α) m * P (γ - β) m *
            ∑' n, T α β (γ + m) n) := by
          rw [ih]
      _ = P (γ - α) m * P (γ - β) m * ((γ + m) * (γ + m - α - β) *
            ∑' n, T α β (γ + m) n) := by
          ring
      _ = _ := by rw [hc]; ring

lemma tendsto_shift_one (hs : α + β < γ) :
    Tendsto (fun m : ℕ => ∑' n, T α β (γ + m) n) atTop (𝓝 1) := by
  obtain ⟨m0, hm0⟩ := exists_nat_ge (1 - γ)
  have hpos : ∀ m : ℕ, m0 ≤ m → 1 ≤ γ + m := by
    intro m hm
    have : (m0 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set g : ℕ → ℝ := fun n => if n = 0 then 1 else 0 with hg
  have hgs : ∑' n, g n = 1 := by
    rw [tsum_eq_single 0]
    · simp [hg]
    · intro b hb
      simp [hg, hb]
  rw [← hgs]
  have hm0' : 0 ≤ (m0 : ℝ) := Nat.cast_nonneg m0
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => |T α β (γ + m0) n|) ?_ ?_ ?_
  · exact (summable_T1 (by linarith)).abs
  · intro n
    rcases n with _ | n
    · simp [T_zero, hg]
    · have hinv : Tendsto (fun m : ℕ => (P (γ + m) (n + 1))⁻¹) atTop (𝓝 0) := by
        have hl : Tendsto (fun m : ℕ => (γ + m)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_left _ γ tendsto_natCast_atTop_atTop)
        refine squeeze_zero' ?_ ?_ hl
        · filter_upwards [eventually_ge_atTop m0] with m hm
          exact inv_nonneg.mpr (P_pos (by linarith [hpos m hm]) _).le
        · filter_upwards [eventually_ge_atTop m0] with m hm
          have h1 := hpos m hm
          exact inv_anti₀ (by linarith) (P_ge h1 (n + 1) (by omega))
      have : Tendsto (fun m : ℕ => ((((n + 1).factorial : ℝ))⁻¹ * P α (n + 1) * P β (n + 1)) *
          (P (γ + m) (n + 1))⁻¹) atTop
          (𝓝 (((((n + 1).factorial : ℝ))⁻¹ * P α (n + 1) * P β (n + 1)) * 0)) :=
        hinv.const_mul _
      rw [mul_zero] at this
      simpa [T, hg] using this
  · filter_upwards [eventually_ge_atTop m0] with m hm n
    have h1 := hpos m hm
    have h2 := hpos m0 le_rfl
    rw [Real.norm_eq_abs]
    simp only [T, abs_mul, abs_inv]
    have hP0 : 0 < P (γ + m0) n := P_pos (by linarith) n
    have hP1 : P (γ + m0) n ≤ P (γ + m) n := by
      have : (m0 : ℝ) ≤ m := by exact_mod_cast hm
      exact P_mono (by linarith) (by linarith) n
    rw [abs_of_pos hP0, abs_of_pos (lt_of_lt_of_le hP0 hP1)]
    gcongr

lemma prod_range_eq_P (s : ℝ) (n : ℕ) : ∏ j ∈ range n, (s + j) = P s n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih => rw [prod_range_succ, ih, P_succ]

lemma GammaSeq_eq {s : ℝ} {m : ℕ} :
    Real.GammaSeq s m = (m : ℝ) ^ s * m.factorial / P s (m + 1) := by
  unfold Real.GammaSeq
  rw [prod_range_eq_P]

lemma alg4 {KA KB KC KD PA PB PC PD : ℝ} (hK : KA * KB = KC * KD) (hKA : KA ≠ 0) (hKB : KB ≠ 0)
    (hPA : PA ≠ 0) (hPB : PB ≠ 0) (hPC : PC ≠ 0) (hPD : PD ≠ 0) :
    KC / PC * (KD / PD) / (KA / PA * (KB / PB)) = PA * PB / (PC * PD) := by
  rw [div_mul_div_comm, div_mul_div_comm, ← hK]
  field_simp

lemma ratio_tendsto {A B C D : ℝ} (hABCD : A + B = C + D) (hC : ∀ k : ℕ, C ≠ -k)
    (hD : ∀ k : ℕ, D ≠ -k) :
    Tendsto (fun m : ℕ => P A m * P B m / (P C m * P D m)) atTop
      (𝓝 (Real.Gamma C * Real.Gamma D / (Real.Gamma A * Real.Gamma B))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  by_cases hA : ∃ k : ℕ, A = -k
  · obtain ⟨k, rfl⟩ := hA
    rw [Real.Gamma_neg_nat_eq_zero, zero_mul, div_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with m hm
    rw [P_neg_nat (by omega)]
    simp
  by_cases hB : ∃ k : ℕ, B = -k
  · obtain ⟨k, rfl⟩ := hB
    rw [Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with m hm
    rw [P_neg_nat (k := k) (by omega)]
    simp
  push Not at hA hB
  have hlim := ((Real.GammaSeq_tendsto_Gamma C).mul (Real.GammaSeq_tendsto_Gamma D)).div
    ((Real.GammaSeq_tendsto_Gamma A).mul (Real.GammaSeq_tendsto_Gamma B))
    (mul_ne_zero (Real.Gamma_ne_zero hA) (Real.Gamma_ne_zero hB))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : ∀ s : ℝ, (m : ℝ) ^ s * m.factorial ≠ 0 := fun s =>
    mul_ne_zero (Real.rpow_pos_of_pos hm' s).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have e : (m : ℝ) ^ A * (m : ℝ) ^ B = (m : ℝ) ^ C * (m : ℝ) ^ D := by
    rw [← Real.rpow_add hm', ← Real.rpow_add hm', hABCD]
  have hPA := P_ne_zero hA (m + 1)
  have hPB := P_ne_zero hB (m + 1)
  have hPC := P_ne_zero hC (m + 1)
  have hPD := P_ne_zero hD (m + 1)
  simp only [Pi.div_apply, GammaSeq_eq]
  have hKK : (m : ℝ) ^ A * m.factorial * ((m : ℝ) ^ B * m.factorial) =
      (m : ℝ) ^ C * m.factorial * ((m : ℝ) ^ D * m.factorial) := by
    linear_combination ((m.factorial : ℝ)) ^ 2 * e
  exact alg4 hKK (hK A) (hK B) hPA hPB hPC hPD

theorem gauss_one (hγ : ∀ k : ℕ, γ ≠ -k) (hs : α + β < γ) :
    HasSum (T α β γ) (Real.Gamma γ * Real.Gamma (γ - α - β) /
      (Real.Gamma (γ - α) * Real.Gamma (γ - β))) := by
  have hS := summable_T1 (α := α) (β := β) (γ := γ) hs
  have hD : ∀ k : ℕ, γ - α - β ≠ -k := fun k h => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h1 := (ratio_tendsto (A := γ - α) (B := γ - β) (by ring) hγ hD).mul
    (tendsto_shift_one (α := α) (β := β) (γ := γ) hs)
  have h2 : ∀ m : ℕ, P (γ - α) m * P (γ - β) m / (P γ m * P (γ - α - β) m) *
      ∑' n, T α β (γ + m) n = ∑' n, T α β γ n := by
    intro m
    have := gauss_iter hγ hs m
    have hne : P γ m * P (γ - α - β) m ≠ 0 := mul_ne_zero (P_ne_zero hγ m) (P_ne_zero hD m)
    rw [div_mul_eq_mul_div, div_eq_iff hne]
    linarith
  simp_rw [h2, mul_one] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  rw [← this]
  exact hS.hasSum

end Gauss1
section Kummer

variable {α β : ℝ}

lemma T_succ_mul (a b c : ℝ) (n : ℕ) (hc : c + n ≠ 0) :
    ((n : ℝ) + 1) * (c + n) * T a b c (n + 1) = T a b c n * ((a + n) * (b + n)) := by
  rw [T_succ]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Terms of the coefficient of `z^n` in `F(α/2, β/2; γ; 4z(1-z))`. -/
noncomputable def KF (α β : ℝ) (n m : ℕ) : ℝ :=
  if m ≤ n then (-1 : ℝ) ^ (n - m) * (Nat.choose m (n - m) : ℝ) * 4 ^ m *
    T (α / 2) (β / 2) ((α + β + 1) / 2) m else 0

/-- The telescoping certificate. -/
noncomputable def KG (α β : ℝ) (n m : ℕ) : ℝ :=
  if m ≤ n + 1 then (-1 : ℝ) ^ (n + 1 - m) * (m : ℝ) * (Nat.choose (m - 1) (n + 1 - m) : ℝ) *
    4 ^ m * T (α / 2) (β / 2) ((α + β + 1) / 2) m * ((α + β + 2 * m - 1) / 2) else 0

lemma choose_rel1 (m k : ℕ) :
    (Nat.choose m (k + 1) : ℝ) * (k + 1) = Nat.choose m k * ((m : ℝ) - k) := by
  rcases le_or_gt k m with h | h
  · have h1 := Nat.choose_succ_right_eq m k
    have h2 : ((Nat.choose m (k + 1) * (k + 1) : ℕ) : ℝ) = ((Nat.choose m k * (m - k) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub h] at h2
    linarith
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma choose_rel2 (m k : ℕ) :
    (m : ℝ) * (Nat.choose (m - 1) (k + 1) : ℝ) = Nat.choose m (k + 1) * ((m : ℝ) - k - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 := Nat.choose_mul_succ_eq m' (k + 1)
  rcases le_or_gt (k + 1) (m' + 1) with h | h
  · have h2 : ((Nat.choose m' (k + 1) * (m' + 1) : ℕ) : ℝ) =
        ((Nat.choose (m' + 1) (k + 1) * (m' + 1 - (k + 1)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2 ⊢
    rw [Nat.cast_sub (by omega : k ≤ m')] at h2
    linear_combination h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma kummer_term (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) (m k : ℕ) :
    (α + ((m + k : ℕ) : ℝ)) * (β + ((m + k : ℕ) : ℝ)) * KF α β (m + k) m +
      (-((α + β + 1) / 2 + ((m + k : ℕ) : ℝ)) * (((m + k : ℕ) : ℝ) + 1)) * KF α β (m + k + 1) m =
      KG α β (m + k) (m + 1) - KG α β (m + k) m := by
  simp only [KF, KG, if_pos (show m ≤ m + k by omega), if_pos (show m ≤ m + k + 1 by omega),
    if_pos (show m + 1 ≤ m + k + 1 by omega)]
  rw [show m + k - m = k by omega, show m + k + 1 - m = k + 1 by omega,
    show m + k + 1 - (m + 1) = k by omega, show m + 1 - 1 = m by omega]
  have hY := choose_rel1 m k
  have hZ := choose_rel2 m k
  have hc : (α + β + 1) / 2 + (m : ℝ) ≠ 0 := fun h => hγ m (by linarith)
  have hT := T_succ_mul (α / 2) (β / 2) ((α + β + 1) / 2) m hc
  rw [pow_succ (-1 : ℝ) k, pow_succ (4 : ℝ) m]
  push_cast
  linear_combination
    (T (α / 2) (β / 2) ((α + β + 1) / 2) m * 4 ^ m * (-1 : ℝ) ^ k *
      (α + β + k + 3 * m)) * hY +
    (-(T (α / 2) (β / 2) ((α + β + 1) / 2) m * 4 ^ m * (-1 : ℝ) ^ k *
      (α + β + 2 * m - 1) / 2)) * hZ +
    (-4 * 4 ^ m * (Nat.choose m k : ℝ) * (-1 : ℝ) ^ k) * hT

lemma kummer_edge (n : ℕ) :
    (α + n) * (β + n) * KF α β n (n + 1) +
      (-((α + β + 1) / 2 + n) * ((n : ℝ) + 1)) * KF α β (n + 1) (n + 1) =
      KG α β n (n + 2) - KG α β n (n + 1) := by
  simp only [KF, KG, if_neg (show ¬ (n + 1 ≤ n) by omega), if_pos (show n + 1 ≤ n + 1 by omega),
    if_neg (show ¬ (n + 2 ≤ n + 1) by omega)]
  rw [show n + 1 - (n + 1) = 0 by omega, show n + 1 - 1 = n by omega]
  simp
  ring

lemma kummer_rec (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) (n : ℕ) :
    (α + n) * (β + n) * ∑ m ∈ range (n + 1), KF α β n m +
      (-((α + β + 1) / 2 + n) * ((n : ℝ) + 1)) * ∑ m ∈ range (n + 2), KF α β (n + 1) m = 0 := by
  have hsplit : ∑ m ∈ range (n + 1), KF α β n m = ∑ m ∈ range (n + 2), KF α β n m := by
    rw [sum_range_succ _ (n + 1)]
    simp [KF]
  rw [hsplit, mul_sum, mul_sum, ← sum_add_distrib]
  have hterm : ∀ m ∈ range (n + 2), (α + n) * (β + n) * KF α β n m +
      (-((α + β + 1) / 2 + n) * ((n : ℝ) + 1)) * KF α β (n + 1) m =
      KG α β n (m + 1) - KG α β n m := by
    intro m hm
    rw [mem_range] at hm
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp h)
      have := kummer_term (α := α) (β := β) hγ m k
      push_cast at this ⊢
      linarith
    · have hm' : m = n + 1 := by omega
      subst hm'
      exact kummer_edge n
  rw [sum_congr rfl hterm, sum_range_sub]
  simp [KG]

theorem kummer_coeff (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) (n : ℕ) :
    ∑ m ∈ range (n + 1), KF α β n m = T α β ((α + β + 1) / 2) n := by
  induction n with
  | zero => simp [KF, T_zero]
  | succ n ih =>
    have hrec := kummer_rec (α := α) (β := β) hγ n
    rw [ih] at hrec
    have hc : (α + β + 1) / 2 + (n : ℝ) ≠ 0 := fun h => hγ n (by linarith)
    have hT := T_succ_mul α β ((α + β + 1) / 2) n hc
    have hne : ((α + β + 1) / 2 + (n : ℝ)) * ((n : ℝ) + 1) ≠ 0 := mul_ne_zero hc (by positivity)
    apply mul_left_cancel₀ hne
    linear_combination -hrec - hT

end Kummer
section KummerSeries

variable {α β : ℝ}

lemma hasSum_antidiag {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    HasSum (fun n => ∑ ij ∈ antidiagonal n, f ij) (∑' p, f p) := by
  have h1 : HasSum (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) (∑' p, f p) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff.mpr hf.hasSum
  refine h1.sigma fun n => ?_
  have h2 := hasSum_fintype (fun c : antidiagonal n => f c.1)
  rw [Finset.sum_coe_sort (antidiagonal n) f] at h2
  exact h2

lemma F_analyticAt {a b c x : ℝ} (hc : ∀ k : ℕ, c ≠ -k) (hx : |x| < 1) :
    AnalyticAt ℝ (ordinaryHypergeometric a b c) x := by
  have hr : (0 : ENNReal) < (ordinaryHypergeometricSeries ℝ a b c).radius :=
    lt_of_lt_of_le zero_lt_one (one_le_radius hc)
  have hps := (ordinaryHypergeometricSeries ℝ a b c).hasFPowerSeriesOnBall hr
  have hmem : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    refine lt_of_lt_of_le ?_ (one_le_radius hc)
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hx
  exact hps.analyticAt_of_mem hmem

lemma finite_tsum_choose (m : ℕ) (g : ℕ → ℝ) :
    ∑' i, (Nat.choose m i : ℝ) * g i = ∑ i ∈ range (m + 1), (Nat.choose m i : ℝ) * g i := by
  refine tsum_eq_sum fun i hi => ?_
  rw [mem_range, not_lt] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma kummer_small (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) {z : ℝ} (hz : |z| < 1 / 5) :
    ∑' n, T α β ((α + β + 1) / 2) n * z ^ n =
      ∑' m, T (α / 2) (β / 2) ((α + β + 1) / 2) m * (4 * z * (1 - z)) ^ m := by
  set γ := (α + β + 1) / 2 with hγdef
  set f : ℕ × ℕ → ℝ := fun p => T (α / 2) (β / 2) γ p.1 * 4 ^ p.1 *
    ((Nat.choose p.1 p.2 : ℝ) * ((-1) ^ p.2 * z ^ (p.1 + p.2))) with hf
  have hz0 := abs_nonneg z
  have hx1 : |4 * |z| * (1 + |z|)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsumT := summable_T (a := α / 2) (b := β / 2) hγ hx1
  have hinner : ∀ m : ℕ, ∑' i, |f (m, i)| =
      |T (α / 2) (β / 2) γ m * (4 * |z| * (1 + |z|)) ^ m| := by
    intro m
    have e : ∀ i, |f (m, i)| = |T (α / 2) (β / 2) γ m| * 4 ^ m * |z| ^ m *
        ((Nat.choose m i : ℝ) * |z| ^ i) := by
      intro i
      simp only [hf, abs_mul, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, pow_add]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    simp_rw [e]
    rw [tsum_mul_left, finite_tsum_choose]
    have hb : ∑ i ∈ range (m + 1), (Nat.choose m i : ℝ) * |z| ^ i = (1 + |z|) ^ m := by
      rw [add_comm (1 : ℝ) |z|, add_pow]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [hb, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * |z| * (1 + |z|)) ^ m),
      mul_pow, mul_pow]
    ring
  have hfin : ∀ m : ℕ, Summable fun i => f (m, i) := by
    intro m
    refine summable_of_ne_finset_zero (s := range (m + 1)) fun i hi => ?_
    rw [mem_range, not_lt] at hi
    simp [hf, Nat.choose_eq_zero_of_lt (show m < i by omega)]
  have habs : Summable fun p => |f p| := by
    rw [summable_prod_of_nonneg (fun p => abs_nonneg (f p))]
    refine ⟨fun m => (hfin m).abs, ?_⟩
    simp_rw [hinner]
    exact hsumT
  have hsum : Summable f := habs.of_abs
  -- first evaluation: fibres over the first coordinate
  have h1 : ∑' p, f p = ∑' m, T (α / 2) (β / 2) γ m * (4 * z * (1 - z)) ^ m := by
    rw [hsum.tsum_prod' hfin]
    refine tsum_congr fun m => ?_
    have e : ∀ i, f (m, i) = T (α / 2) (β / 2) γ m * 4 ^ m * z ^ m *
        ((Nat.choose m i : ℝ) * (-z) ^ i) := by
      intro i
      simp only [hf]
      rw [neg_pow z i, pow_add]
      ring
    simp_rw [e]
    rw [tsum_mul_left, finite_tsum_choose]
    have hb : ∑ i ∈ range (m + 1), (Nat.choose m i : ℝ) * (-z) ^ i = (1 - z) ^ m := by
      rw [sub_eq_neg_add, add_pow]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [hb, mul_pow, mul_pow]
    ring
  -- second evaluation: antidiagonals
  have h2 : ∑' p, f p = ∑' n, T α β γ n * z ^ n := by
    rw [← (hasSum_antidiag hsum).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← kummer_coeff hγ n, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    simp only [hf, KF, if_pos (show m ≤ n by omega), show m + (n - m) = n by omega]
    ring
  rw [← h1, h2]

lemma kummer_eq (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) {z : ℝ} (hz : z ∈ Set.Ioo (-1 / 5 : ℝ) (1 / 2)) :
    ordinaryHypergeometric α β ((α + β + 1) / 2) z =
      ordinaryHypergeometric (α / 2) (β / 2) ((α + β + 1) / 2) (4 * z * (1 - z)) := by
  set U := Set.Ioo (-1 / 5 : ℝ) (1 / 2)
  have hw : ∀ y ∈ U, |4 * y * (1 - y)| < 1 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    rw [abs_lt]
    constructor <;> nlinarith
  have hf : AnalyticOnNhd ℝ (ordinaryHypergeometric α β ((α + β + 1) / 2)) U := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    exact F_analyticAt hγ (by rw [abs_lt]; constructor <;> linarith)
  have hg : AnalyticOnNhd ℝ
      (fun y => ordinaryHypergeometric (α / 2) (β / 2) ((α + β + 1) / 2) (4 * y * (1 - y))) U := by
    intro y hy
    have h1 : AnalyticAt ℝ (fun y : ℝ => 4 * y * (1 - y)) y := by fun_prop
    exact (F_analyticAt (x := 4 * y * (1 - y)) hγ (hw y hy)).comp_of_eq h1 rfl
  have hev : (fun y : ℝ => ordinaryHypergeometric α β ((α + β + 1) / 2) y) =ᶠ[𝓝 (0 : ℝ)]
      (fun y => ordinaryHypergeometric (α / 2) (β / 2) ((α + β + 1) / 2) (4 * y * (1 - y))) := by
    have hmem : Set.Ioo (-1 / 5 : ℝ) (1 / 5) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with y hy
    obtain ⟨h1, h2⟩ := hy
    rw [hyp_eq, hyp_eq]
    exact kummer_small hγ (by rw [abs_lt]; constructor <;> linarith)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioo
    (by norm_num [U]) hev hz

theorem gauss_two (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) :
    ordinaryHypergeometric α β ((α + β + 1) / 2) (1 / 2) =
      √π * Real.Gamma ((α + β + 1) / 2) / (Real.Gamma ((α + 1) / 2) * Real.Gamma ((β + 1) / 2)) := by
  set γ := (α + β + 1) / 2 with hγdef
  have hG := gauss_one (α := α / 2) (β := β / 2) hγ (by rw [hγdef]; linarith)
  have e1 : γ - α / 2 - β / 2 = 1 / 2 := by rw [hγdef]; ring
  have e2 : γ - α / 2 = (β + 1) / 2 := by rw [hγdef]; ring
  have e3 : γ - β / 2 = (α + 1) / 2 := by rw [hγdef]; ring
  rw [e1, e2, e3, Real.Gamma_one_half_eq] at hG
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hG.tendsto_sum_nat
  have hw : Tendsto (fun z : ℝ => 4 * z * (1 - z)) (𝓝[<] (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℝ => 4 * z * (1 - z)) (𝓝 (1 / 2)) (𝓝 (4 * (1 / 2) * (1 - 1 / 2))) :=
        (by fun_prop : Continuous fun z : ℝ => 4 * z * (1 - z)).tendsto _
      norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Set.mem_Iio] at hz ⊢
      nlinarith
  have h1 : Tendsto (fun z : ℝ => ∑' n, T (α / 2) (β / 2) γ n * (4 * z * (1 - z)) ^ n)
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (Real.Gamma γ * √π / (Real.Gamma ((β + 1) / 2) * Real.Gamma ((α + 1) / 2)))) :=
    habel.comp hw
  have h2 : Tendsto (fun z : ℝ => ordinaryHypergeometric α β γ z) (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (Real.Gamma γ * √π / (Real.Gamma ((β + 1) / 2) * Real.Gamma ((α + 1) / 2)))) := by
    refine h1.congr' ?_
    have hmem : Set.Ioo (-1 / 5 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2) :=
      Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with z hz
    rw [kummer_eq hγ hz, hyp_eq]
  have h3 : Tendsto (fun z : ℝ => ordinaryHypergeometric α β γ z) (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (ordinaryHypergeometric α β γ (1 / 2 : ℝ))) :=
    ((F_analyticAt hγ (by norm_num [abs_of_pos])).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [tendsto_nhds_unique h3 h2]
  ring

end KummerSeries
section Main

lemma Gamma_add_nat {s : ℝ} (hs : ∀ k : ℕ, s ≠ -k) (j : ℕ) :
    Real.Gamma (s + j) = P s j * Real.Gamma s := by
  induction j with
  | zero => simp [P_zero]
  | succ j ih =>
    have h : s + j ≠ 0 := fun h => hs j (by linarith)
    rw [show s + ((j + 1 : ℕ) : ℝ) = (s + j) + 1 by push_cast; ring, Real.Gamma_add_one h, ih,
      P_succ]
    ring

lemma P_div_Gamma (s : ℝ) (j : ℕ) : P s j * (Real.Gamma (s + j))⁻¹ = (Real.Gamma s)⁻¹ := by
  by_cases hs : ∃ k : ℕ, s = -k
  · obtain ⟨k, rfl⟩ := hs
    rw [Real.Gamma_neg_nat_eq_zero, inv_zero]
    rcases lt_or_ge k j with h | h
    · rw [P_neg_nat h, zero_mul]
    · have e : -(k : ℝ) + j = -((k - j : ℕ) : ℝ) := by push_cast [Nat.cast_sub h]; ring
      rw [e, Real.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
  · push Not at hs
    rw [Gamma_add_nat hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ (P_ne_zero hs j), one_mul]

lemma P_two_mul (a : ℝ) (j : ℕ) : P a (2 * j) = 4 ^ j * P (a / 2) j * P ((a + 1) / 2) j := by
  induction j with
  | zero => simp [P_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, P_succ, P_succ, ih, P_succ, P_succ]
    push_cast
    ring

lemma P_two_mul_succ (a : ℝ) (j : ℕ) :
    P a (2 * j + 1) = 2 * 4 ^ j * P (a / 2) (j + 1) * P ((a + 1) / 2) j := by
  rw [P_succ, P_two_mul, P_succ]
  push_cast
  ring

lemma fact_two_mul (j : ℕ) : (((2 * j).factorial : ℕ) : ℝ) = 4 ^ j * j.factorial * P (1 / 2) j := by
  induction j with
  | zero => simp [P_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ j, P_succ]
    push_cast
    rw [ih]
    ring

lemma fact_two_mul_succ (j : ℕ) :
    (((2 * j + 1).factorial : ℕ) : ℝ) = 4 ^ j * j.factorial * P (3 / 2) j := by
  have h := P_succ_left (1 / 2) j
  rw [P_succ] at h
  rw [Nat.factorial_succ]
  push_cast
  rw [fact_two_mul]
  have e : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [e] at h
  linear_combination (4 : ℝ) ^ j * (j.factorial : ℝ) * 2 * h

lemma T_add_choose (a b c : ℝ) (k m : ℕ) :
    T a b c (k + m) * (Nat.choose (k + m) k : ℝ) = T a b c k * T (a + k) (b + k) (c + k) m := by
  have hf : ((Nat.choose (k + m) k : ℕ) : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
      ((k + m).factorial : ℝ) := by
    have := Nat.add_choose_mul_factorial_mul_factorial m k
    rw [add_comm m k] at this
    exact_mod_cast this
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hC : ((Nat.choose (k + m) k : ℕ) : ℝ) ≠ 0 := by
    have := Nat.choose_pos (show k ≤ k + m by omega)
    positivity
  simp only [T, P_add]
  rw [← hf]
  field_simp

lemma alg_even {s g Pc F H W u Pa Pb A1 B1 GA GB GA0 GB0 : ℝ} (hPc : Pc ≠ 0) (_hF : F ≠ 0)
    (_hH : H ≠ 0) (hW : W ≠ 0) (hu : u * W = 1) (h1 : A1 * GA⁻¹ = GA0⁻¹) (h2 : B1 * GB⁻¹ = GB0⁻¹) :
    (W * F * H)⁻¹ * (W * Pa * A1) * (W * Pb * B1) * Pc⁻¹ * u * (s * (Pc * g) / (GA * GB)) =
      s * g / (GA0 * GB0) * (F⁻¹ * Pa * Pb * H⁻¹) := by
  have hu' : u = W⁻¹ := by field_simp; linear_combination hu
  subst hu'
  have hW1 : W * W⁻¹ = 1 := mul_inv_cancel₀ hW
  have hP1 : Pc * Pc⁻¹ = 1 := mul_inv_cancel₀ hPc
  rw [div_eq_mul_inv, div_eq_mul_inv]
  simp only [mul_inv]
  rw [← h1, ← h2]
  linear_combination (s * g * Pa * Pb * A1 * B1 * F⁻¹ * H⁻¹ * GA⁻¹ * GB⁻¹ * (W * W⁻¹ + 1) *
    (Pc * Pc⁻¹)) * hW1 + (s * g * Pa * Pb * A1 * B1 * F⁻¹ * H⁻¹ * GA⁻¹ * GB⁻¹) * hP1

lemma alg_odd {s g Pc F H W u Pa Pb A1 B1 GA GB GA0 GB0 : ℝ} (hPc : Pc ≠ 0) (_hF : F ≠ 0)
    (_hH : H ≠ 0) (hW : W ≠ 0) (hu : u * W * 2 = 1) (h1 : Pa * GA⁻¹ = GA0⁻¹) (h2 : Pb * GB⁻¹ = GB0⁻¹) :
    (W * F * H)⁻¹ * (2 * W * Pa * A1) * (2 * W * Pb * B1) * Pc⁻¹ * u * (s * (Pc * g) / (GA * GB)) =
      2 * s * g / (GA0 * GB0) * (F⁻¹ * A1 * B1 * H⁻¹) := by
  have hu' : u = W⁻¹ * 2⁻¹ := by field_simp; linear_combination hu
  subst hu'
  have hW1 : W * W⁻¹ = 1 := mul_inv_cancel₀ hW
  have hP1 : Pc * Pc⁻¹ = 1 := mul_inv_cancel₀ hPc
  rw [div_eq_mul_inv, div_eq_mul_inv]
  simp only [mul_inv]
  rw [← h1, ← h2]
  linear_combination (2 * s * g * Pa * Pb * A1 * B1 * F⁻¹ * H⁻¹ * GA⁻¹ * GB⁻¹ * (W * W⁻¹ + 1) *
    (Pc * Pc⁻¹)) * hW1 + (2 * s * g * Pa * Pb * A1 * B1 * F⁻¹ * H⁻¹ * GA⁻¹ * GB⁻¹) * hP1

lemma coeff_even (a b : ℝ) (hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -k) (j : ℕ) :
    T a b ((a + b + 1) / 2) (2 * j) * (1 / 2) ^ (2 * j) *
      (√π * Real.Gamma ((a + b + 1) / 2 + ((2 * j : ℕ) : ℝ)) /
        (Real.Gamma ((a + ((2 * j : ℕ) : ℝ) + 1) / 2) * Real.Gamma ((b + ((2 * j : ℕ) : ℝ) + 1) / 2))) =
    √π * Real.Gamma ((a + b + 1) / 2) / (Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2)) *
      T (a / 2) (b / 2) (1 / 2) j := by
  rw [show (a + ((2 * j : ℕ) : ℝ) + 1) / 2 = (a + 1) / 2 + (j : ℝ) by push_cast; ring,
    show (b + ((2 * j : ℕ) : ℝ) + 1) / 2 = (b + 1) / 2 + (j : ℝ) by push_cast; ring,
    Gamma_add_nat hc]
  have h1 := P_div_Gamma ((a + 1) / 2) j
  have h2 := P_div_Gamma ((b + 1) / 2) j
  have hu : (1 / 2 : ℝ) ^ (2 * j) * 4 ^ j = 1 := by
    rw [pow_mul, ← mul_pow]; norm_num
  simp only [T]
  rw [P_two_mul a j, P_two_mul b j, fact_two_mul j]
  exact alg_even (P_ne_zero hc _) (by positivity) (P_pos (by norm_num) j).ne' (by positivity) hu h1 h2

lemma coeff_odd (a b : ℝ) (hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -k) (j : ℕ) :
    T a b ((a + b + 1) / 2) (2 * j + 1) * (1 / 2) ^ (2 * j + 1) *
      (√π * Real.Gamma ((a + b + 1) / 2 + ((2 * j + 1 : ℕ) : ℝ)) /
        (Real.Gamma ((a + ((2 * j + 1 : ℕ) : ℝ) + 1) / 2) *
          Real.Gamma ((b + ((2 * j + 1 : ℕ) : ℝ) + 1) / 2))) =
    2 * √π * Real.Gamma ((a + b + 1) / 2) / (Real.Gamma (a / 2) * Real.Gamma (b / 2)) *
      T ((a + 1) / 2) ((b + 1) / 2) (3 / 2) j := by
  rw [show (a + ((2 * j + 1 : ℕ) : ℝ) + 1) / 2 = a / 2 + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    show (b + ((2 * j + 1 : ℕ) : ℝ) + 1) / 2 = b / 2 + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    Gamma_add_nat hc]
  have h1 := P_div_Gamma (a / 2) (j + 1)
  have h2 := P_div_Gamma (b / 2) (j + 1)
  have hu : (1 / 2 : ℝ) ^ (2 * j + 1) * 4 ^ j * 2 = 1 := by
    rw [pow_succ, pow_mul]
    have : ((1 / 2 : ℝ) ^ 2) ^ j * 4 ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination this
  simp only [T]
  rw [P_two_mul_succ a j, P_two_mul_succ b j, fact_two_mul_succ j]
  exact alg_odd (P_ne_zero hc _) (by positivity) (P_pos (by norm_num) j).ne' (by positivity) hu h1 h2

lemma expand (a b x : ℝ) (hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -k) (hx : |x| < 1) :
    HasSum (fun k : ℕ => x ^ k * (T a b ((a + b + 1) / 2) k * (1 / 2) ^ k *
      ordinaryHypergeometric (a + k) (b + k) ((a + b + 1) / 2 + k) (1 / 2)))
      (ordinaryHypergeometric a b ((a + b + 1) / 2) ((x + 1) / 2)) := by
  set c := (a + b + 1) / 2 with hcdef
  set f : ℕ × ℕ → ℝ := fun p => T a b c (p.1 + p.2) * (Nat.choose (p.1 + p.2) p.1 : ℝ) *
    (1 / 2) ^ (p.1 + p.2) * x ^ p.1 with hf
  have hx0 := abs_nonneg x
  have hy : |(1 + |x|) / 2| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hsT := summable_T (a := a) (b := b) hc hy
  have hfib : ∀ n : ℕ, ∑ ij ∈ antidiagonal n, |f ij| = |T a b c n * ((1 + |x|) / 2) ^ n| := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have e : ∀ k ∈ range n.succ, |f (k, n - k)| =
        |T a b c n| * (1 / 2) ^ n * ((Nat.choose n k : ℝ) * |x| ^ k) := by
      intro k hk
      rw [mem_range] at hk
      simp only [hf, show k + (n - k) = n by omega, abs_mul, abs_pow, Nat.abs_cast]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [sum_congr rfl e, ← mul_sum]
    have hb : ∑ k ∈ range n.succ, (Nat.choose n k : ℝ) * |x| ^ k = (1 + |x|) ^ n := by
      rw [add_comm, add_pow]
      refine sum_congr rfl fun k _ => ?_
      ring
    have hp : (1 / 2 : ℝ) ^ n * (1 + |x|) ^ n = ((1 + |x|) / 2) ^ n := by
      rw [← mul_pow]; ring_nf
    rw [hb, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 + |x|) / 2) ^ n), mul_assoc, hp]
  have habs : Summable (fun p => |f p|) := by
    rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).summable_iff]
    refine (summable_sigma_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun n => Summable.of_finite, ?_⟩
    refine hsT.congr fun n => ?_
    rw [tsum_fintype, ← hfib n, ← Finset.sum_coe_sort]
    rfl
  have hsum : Summable f := habs.of_abs
  have hval : ∑' p, f p = ordinaryHypergeometric a b c ((x + 1) / 2) := by
    rw [← (hasSum_antidiag hsum).tsum_eq, hyp_eq]
    refine tsum_congr fun n => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have e : ∀ k ∈ range n.succ, f (k, n - k) =
        T a b c n * (1 / 2) ^ n * (x ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ)) := by
      intro k hk
      rw [mem_range] at hk
      simp only [hf, show k + (n - k) = n by omega]
      ring
    rw [sum_congr rfl e, ← mul_sum, ← add_pow]
    have hp : (1 / 2 : ℝ) ^ n * (x + 1) ^ n = ((x + 1) / 2) ^ n := by
      rw [← mul_pow]; ring_nf
    rw [mul_assoc, hp]
  have hfiber := hsum.hasSum.prod_fiberwise fun k => (hsum.prod_factor k).hasSum
  rw [hval] at hfiber
  refine hfiber.congr_fun fun k => ?_
  have e : ∀ m, f (k, m) = x ^ k * (T a b c k * (1 / 2) ^ k *
      (T (a + k) (b + k) (c + k) m * (1 / 2) ^ m)) := by
    intro m
    simp only [hf]
    rw [T_add_choose, pow_add]
    ring
  simp_rw [e]
  rw [tsum_mul_left, tsum_mul_left, hyp_eq]

theorem main_thm (a b x : ℝ) (hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -(k : ℝ)) (h1 : -1 < x) (h2 : x < 1) :
    ordinaryHypergeometric a b ((a + b + 1) / 2) ((x + 1) / 2) =
      √π * Real.Gamma ((a + b + 1) / 2) / (Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2)) *
          ordinaryHypergeometric (a / 2) (b / 2) (1 / 2) (x ^ 2) +
        2 * √π * Real.Gamma ((a + b + 1) / 2) / (Real.Gamma (a / 2) * Real.Gamma (b / 2)) * x *
          ordinaryHypergeometric ((a + 1) / 2) ((b + 1) / 2) (3 / 2) (x ^ 2) := by
  have hx : |x| < 1 := abs_lt.mpr ⟨h1, h2⟩
  have hE := expand a b x hc hx
  have hG : ∀ k : ℕ, ordinaryHypergeometric (a + k) (b + k) ((a + b + 1) / 2 + k) (1 / 2) =
      √π * Real.Gamma ((a + b + 1) / 2 + k) /
        (Real.Gamma ((a + k + 1) / 2) * Real.Gamma ((b + k + 1) / 2)) := by
    intro k
    have hk : ∀ j : ℕ, (a + k + (b + k) + 1) / 2 ≠ -j := fun j h => hc (j + k) (by push_cast; linarith)
    have e : (a + k + (b + k) + 1) / 2 = (a + b + 1) / 2 + (k : ℝ) := by ring
    have := gauss_two hk
    rw [e] at this
    exact this
  simp_rw [hG] at hE
  have hs := hE.summable
  rw [← hE.tsum_eq, ← tsum_even_add_odd]
  · congr 1
    · rw [hyp_eq, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      have := coeff_even a b hc j
      rw [this, pow_mul]
      ring
    · rw [hyp_eq, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      have := coeff_odd a b hc j
      rw [this, pow_succ, pow_mul]
      ring
  · exact hs.comp_injective (mul_right_injective₀ two_ne_zero)
  · exact hs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))

end Main

end OMA.P_mo_452637


open OMA.P_mo_452637 in
theorem OMA.solution : type_of% @OMA.S_mo_452637.main := by
  intro a b x hc h1 h2
  exact main_thm a b x hc h1 h2
