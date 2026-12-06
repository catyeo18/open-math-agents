import OMAReductions.R_Erdos408_erdos_408_parts_ii_R2

open Filter Erdos408
open scoped Topology Classical

private lemma totient_iter_one (k : ℕ) : Nat.totient^[k] 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.totient_one]

private lemma totient_iter_fixed_of_le {n k m : ℕ} (hk : Nat.totient^[k] n = 1) (hkm : k ≤ m) :
    Nat.totient^[m] n = 1 := by
  have heq : m = (m - k) + k := by omega
  rw [heq, Function.iterate_add_apply, hk, totient_iter_one]

private lemma totient_iter_eventually_one : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ Nat.totient^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨1, le_rfl, Nat.totient_one⟩
    · have hgt1 : 1 < n := by omega
      have hlt : Nat.totient n < n := Nat.totient_lt n hgt1
      have hpos : 1 ≤ Nat.totient n := Nat.totient_pos.mpr (by omega)
      obtain ⟨k, hk1, hk⟩ := ih (Nat.totient n) hlt hpos
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hk

private lemma f_le_of_totient_iter_eq_one {n k : ℕ} (hk : 1 ≤ k) (h : Nat.totient^[k] n = 1) :
    Erdos408.f n ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

private lemma lt_f_of_two_le_totient_iter {n k : ℕ} (hn : 1 ≤ n) (h : 2 ≤ Nat.totient^[k] n) :
    k < Erdos408.f n := by
  have hne : {m : ℕ | 1 ≤ m ∧ Nat.totient^[m] n = 1}.Nonempty := totient_iter_eventually_one n hn
  have hmem := Nat.sInf_mem hne
  by_contra hle
  push Not at hle
  have h1 : Nat.totient^[k] n = 1 := totient_iter_fixed_of_le hmem.2 hle
  omega

private lemma partialDensity_univ_eq (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N = (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity
  rw [Set.inter_univ, Set.univ_inter]
  have h1 : (S ∩ Set.Iio N) = (((Finset.range N).filter (· ∈ S)) : Set ℕ) := by
    ext x
    simp [Set.mem_Iio, and_comm]
  have h2 : Set.Iio N = ((Finset.range N) : Set ℕ) := by
    ext x
    simp [Set.mem_Iio]
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

private lemma log_div_log_two_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) / Real.log 2 - 1 < (Nat.log 2 n : ℝ) ∧
      (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlt_pow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  constructor
  · have hlog_lt := Real.log_lt_log hn_pos hlt_pow
    rw [Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog2_pos]
    linarith
  · have hlog_le := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_le
    rw [le_div_iff₀ hlog2_pos]
    exact hlog_le

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R2.H1 := by
  rintro ⟨β, hβ, hcond⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨β / Real.log 2, fun ε hε => ?_⟩
  let S : Set ℕ := {n : ℕ | |(Erdos408.f n : ℝ) / Real.log n - β / Real.log 2| < ε}
  let η : ℝ := ε * Real.log 2 / 4
  have hη_pos : 0 < η := by positivity
  obtain ⟨q₀, hq₀⟩ := exists_nat_one_div_lt hη_pos
  let q : ℕ := q₀ + 1
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have h1q_lt : 1 / (q : ℝ) < η := by simpa [q] using hq₀
  let p₁ : ℤ := ⌈β * (q : ℝ)⌉ - 1
  let p₂ : ℕ := ⌊β * (q : ℝ)⌋₊ + 1
  have hp₁_lt : (p₁ : ℝ) < β * (q : ℝ) := by
    dsimp [p₁]
    push_cast
    have hlt : (⌈β * (q : ℝ)⌉ : ℝ) - 1 < β * (q : ℝ) := by
      have := Int.ceil_lt_add_one (β * (q : ℝ))
      linarith
    exact hlt
  have hp₁_ge : β * (q : ℝ) - 1 ≤ (p₁ : ℝ) := by
    dsimp [p₁]
    push_cast
    have := Int.le_ceil (β * (q : ℝ))
    linarith
  have hp₂_gt : β * (q : ℝ) < (p₂ : ℝ) := by
    dsimp [p₂]
    push_cast
    exact Nat.lt_floor_add_one (β * (q : ℝ))
  have hp₂_le : (p₂ : ℝ) ≤ β * (q : ℝ) + 1 := by
    dsimp [p₂]
    push_cast
    have := Nat.floor_le (mul_nonneg hβ hq_pos.le)
    linarith
  -- Choose threshold n₁ such that for all n ≥ n₁, the Good condition implies n ∈ S
  let L₀ : ℝ := max 2 (4 * (β + η + 2) / ε)
  let n₁ : ℕ := max (max 2 (2 ^ q)) (Nat.ceil (Real.exp L₀) + 1)
  have hgood_sub : ∀ n : ℕ, n₁ ≤ n →
      Nat.totient^[p₂ * Nat.log 2 n / q] n = 1 →
      (0 < p₁ → 2 ≤ Nat.totient^[p₁.toNat * Nat.log 2 n / q] n) →
      n ∈ S := by
    intro n hn htop hbot
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left 2 (2 ^ q)) (le_max_left _ _)) hn
    have hnq : 2 ^ q ≤ n := le_trans (le_trans (le_max_right 2 (2 ^ q)) (le_max_left _ _)) hn
    have hlog2n_ge_q : q ≤ Nat.log 2 n := by
      have h1 : Nat.log 2 (2 ^ q) ≤ Nat.log 2 n := Nat.log_mono_right hnq
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
    have hp₂_pos : 1 ≤ p₂ := by dsimp [p₂]; omega
    have hk₂_pos : 1 ≤ p₂ * Nat.log 2 n / q := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
      nlinarith
    have hf_le : Erdos408.f n ≤ p₂ * Nat.log 2 n / q := f_le_of_totient_iter_eq_one hk₂_pos htop
    have hlogn_gt : L₀ < Real.log (n : ℝ) := by
      have hn_gt_exp : Real.exp L₀ < (n : ℝ) := by
        have h1 : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.exp L₀) + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
        have h3 : (Nat.ceil (Real.exp L₀) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have h := Real.log_lt_log (Real.exp_pos L₀) hn_gt_exp
      rwa [Real.log_exp] at h
    have hlogn_pos : 0 < Real.log (n : ℝ) := by
      have : (2 : ℝ) ≤ L₀ := le_max_left _ _
      linarith
    have hlog_bds := log_div_log_two_bounds hn2
    have hratio_small : (β + η + 2) / Real.log (n : ℝ) < ε / 4 := by
      have hL₀_ge : 4 * (β + η + 2) / ε ≤ L₀ := le_max_right _ _
      rw [div_lt_iff₀ hlogn_pos]
      have h1 : 4 * (β + η + 2) ≤ L₀ * ε := (div_le_iff₀ hε).mp hL₀_ge
      have h2 : ε * L₀ < ε * Real.log (n : ℝ) := mul_lt_mul_of_pos_left hlogn_gt hε
      linarith
    -- Upper bound: f n / log n < β / log 2 + ε
    have hupper : (Erdos408.f n : ℝ) / Real.log (n : ℝ) < β / Real.log 2 + ε := by
      have hf_real : (Erdos408.f n : ℝ) ≤ ((p₂ * Nat.log 2 n : ℕ) : ℝ) / (q : ℝ) := by
        have h1 : (Erdos408.f n : ℝ) ≤ ((p₂ * Nat.log 2 n / q : ℕ) : ℝ) := by exact_mod_cast hf_le
        have h2 : ((p₂ * Nat.log 2 n / q : ℕ) : ℝ) ≤ ((p₂ * Nat.log 2 n : ℕ) : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ hq_pos]
          exact_mod_cast Nat.div_mul_le_self (p₂ * Nat.log 2 n) q
        linarith
      have hp₂q_lt : (p₂ : ℝ) / (q : ℝ) < β + η := by
        rw [div_lt_iff₀ hq_pos]
        have h1 : 1 < η * (q : ℝ) := (div_lt_iff₀ hq_pos).mp h1q_lt
        linarith
      have hlog2n_nonneg : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
      have hmul_le : (Erdos408.f n : ℝ) ≤ (β + η) * (Real.log (n : ℝ) / Real.log 2) := by
        calc (Erdos408.f n : ℝ)
            ≤ ((p₂ : ℝ) / (q : ℝ)) * (Nat.log 2 n : ℝ) := by
              push_cast at hf_real
              rwa [div_mul_eq_mul_div]
          _ ≤ (β + η) * (Nat.log 2 n : ℝ) := mul_le_mul_of_nonneg_right hp₂q_lt.le hlog2n_nonneg
          _ ≤ (β + η) * (Real.log (n : ℝ) / Real.log 2) :=
              mul_le_mul_of_nonneg_left hlog_bds.2 (by positivity)
      have hdiv_le : (Erdos408.f n : ℝ) / Real.log (n : ℝ) ≤ (β + η) / Real.log 2 := by
        rw [div_le_iff₀ hlogn_pos]
        have heq : (β + η) / Real.log 2 * Real.log (n : ℝ) =
            (β + η) * (Real.log (n : ℝ) / Real.log 2) := by ring
        linarith
      have hη_div : η / Real.log 2 = ε / 4 := by
        dsimp [η]; field_simp
      have hsplit : (β + η) / Real.log 2 = β / Real.log 2 + ε / 4 := by
        rw [add_div, hη_div]
      linarith
    -- Lower bound: β / log 2 - ε < f n / log n
    have hlower : β / Real.log 2 - ε < (Erdos408.f n : ℝ) / Real.log (n : ℝ) := by
      by_cases hp₁_pos : 0 < p₁
      · have hbot' := hbot hp₁_pos
        have hf_gt : p₁.toNat * Nat.log 2 n / q < Erdos408.f n :=
          lt_f_of_two_le_totient_iter (by omega) hbot'
        have hp₁_nat : (p₁.toNat : ℝ) = (p₁ : ℝ) := by
          have : (p₁.toNat : ℤ) = p₁ := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hdiv_gt : ((p₁ : ℝ) / (q : ℝ)) * (Nat.log 2 n : ℝ) - 1 < (Erdos408.f n : ℝ) := by
          have h1 : ((p₁.toNat * Nat.log 2 n / q : ℕ) : ℝ) + 1 ≤ (Erdos408.f n : ℝ) := by
            exact_mod_cast hf_gt
          have h2 : ((p₁.toNat * Nat.log 2 n : ℕ) : ℝ) <
              ((p₁.toNat * Nat.log 2 n / q : ℕ) + 1 : ℝ) * (q : ℝ) := by
            have hnat : p₁.toNat * Nat.log 2 n < (p₁.toNat * Nat.log 2 n / q + 1) * q := by
              have hmod := Nat.div_add_mod (p₁.toNat * Nat.log 2 n) q
              have hlt := Nat.mod_lt (p₁.toNat * Nat.log 2 n) (by omega : 0 < q)
              nlinarith
            exact_mod_cast hnat
          have h3 : ((p₁.toNat * Nat.log 2 n : ℕ) : ℝ) / (q : ℝ) - 1 <
              ((p₁.toNat * Nat.log 2 n / q : ℕ) : ℝ) := by
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_pos]
            linarith
          push_cast at h3
          rw [hp₁_nat] at h3
          have heq : (p₁ : ℝ) * (Nat.log 2 n : ℝ) / (q : ℝ) = ((p₁ : ℝ) / (q : ℝ)) * (Nat.log 2 n : ℝ) := by ring
          linarith
        have hp₁q_gt : β - η < (p₁ : ℝ) / (q : ℝ) := by
          rw [lt_div_iff₀ hq_pos]
          have h1 : 1 < η * (q : ℝ) := (div_lt_iff₀ hq_pos).mp h1q_lt
          linarith
        have hp₁q_pos : 0 < (p₁ : ℝ) / (q : ℝ) := by
          have : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁_pos
          exact div_pos this hq_pos
        have hstep1 : ((p₁ : ℝ) / (q : ℝ)) * (Real.log (n : ℝ) / Real.log 2 - 1) - 1 <
            (Erdos408.f n : ℝ) := by
          have := mul_lt_mul_of_pos_left hlog_bds.1 hp₁q_pos
          linarith
        have hp₁q_le : (p₁ : ℝ) / (q : ℝ) ≤ β := by
          rw [div_le_iff₀ hq_pos]; exact hp₁_lt.le
        have hstep2 : (β - η) * (Real.log (n : ℝ) / Real.log 2) - (β + 1) < (Erdos408.f n : ℝ) := by
          have hlog_div_pos : 0 < Real.log (n : ℝ) / Real.log 2 := div_pos hlogn_pos hlog2_pos
          have h1 := mul_lt_mul_of_pos_right hp₁q_gt hlog_div_pos
          nlinarith
        have hdiv : (β - η) / Real.log 2 - (β + 1) / Real.log (n : ℝ) <
            (Erdos408.f n : ℝ) / Real.log (n : ℝ) := by
          rw [lt_div_iff₀ hlogn_pos]
          have heq : ((β - η) / Real.log 2 - (β + 1) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
              (β - η) * (Real.log (n : ℝ) / Real.log 2) - (β + 1) := by
            field_simp
          linarith
        have hη_div : η / Real.log 2 = ε / 4 := by dsimp [η]; field_simp
        have hsplit : (β - η) / Real.log 2 = β / Real.log 2 - ε / 4 := by rw [sub_div, hη_div]
        have hsmall2 : (β + 1) / Real.log (n : ℝ) < ε / 4 := by
          have : (β + 1) / Real.log (n : ℝ) ≤ (β + η + 2) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlogn_pos.le
          linarith
        linarith
      · have hp₁_le0 : (p₁ : ℝ) ≤ 0 := by exact_mod_cast (show p₁ ≤ 0 by omega)
        have hβ_lt : β < η := by
          have h1 : β * (q : ℝ) ≤ 1 := by linarith
          have h2 : β ≤ 1 / (q : ℝ) := (le_div_iff₀ hq_pos).mpr h1
          linarith
        have hα_lt : β / Real.log 2 < ε / 4 := by
          have h1 : β / Real.log 2 < η / Real.log 2 := div_lt_div_of_pos_right hβ_lt hlog2_pos
          have h2 : η / Real.log 2 = ε / 4 := by dsimp [η]; field_simp
          linarith
        have hf_nonneg : 0 ≤ (Erdos408.f n : ℝ) / Real.log (n : ℝ) := by positivity
        linarith
    show |(Erdos408.f n : ℝ) / Real.log (n : ℝ) - β / Real.log 2| < ε
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Prove HasDensity 1
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by linarith)
  let m : ℕ := m₀ + 1
  have hm1 : 1 ≤ m := by omega
  have h1m : 1 / (m : ℝ) < δ / 2 := by simpa [m] using hm₀
  obtain ⟨N₀, hN₀⟩ := hcond p₁ p₂ q hq1 hp₁_lt hp₂_gt m hm1
  let N₁ : ℕ := max (max N₀ 1) (Nat.ceil (2 * (n₁ : ℝ) / δ) + 1)
  refine ⟨N₁, fun N hN => ?_⟩
  have hN₀' : N₀ ≤ N := le_trans (le_trans (le_max_left N₀ 1) (le_max_left _ _)) hN
  have hN_pos : 0 < N := by
    have : 1 ≤ N := le_trans (le_trans (le_max_right N₀ 1) (le_max_left _ _)) hN
    omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hpd_le1 : S.partialDensity Set.univ N ≤ 1 := Set.partialDensity_le_one S Set.univ N
  let G : Finset ℕ := (Finset.range N).filter (fun n =>
    Nat.totient^[p₂ * Nat.log 2 n / q] n = 1 ∧
    (0 < p₁ → 2 ≤ Nat.totient^[p₁.toNat * Nat.log 2 n / q] n))
  have hG_card : (m - 1) * N ≤ m * G.card := hN₀ N hN₀'
  have hsub : G \ Finset.range n₁ ⊆ (Finset.range N).filter (· ∈ S) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_range] at hn
    have hgn := Finset.mem_filter.mp hn.1
    exact Finset.mem_filter.mpr ⟨hgn.1, hgood_sub n (by omega) hgn.2.1 hgn.2.2⟩
  have hcard_ge : G.card - n₁ ≤ ((Finset.range N).filter (· ∈ S)).card := by
    calc G.card - n₁
        = G.card - (Finset.range n₁).card := by rw [Finset.card_range]
      _ ≤ (G \ Finset.range n₁).card := Finset.le_card_sdiff _ _
      _ ≤ ((Finset.range N).filter (· ∈ S)).card := Finset.card_le_card hsub
  have hpd_ge : 1 - 1 / (m : ℝ) - (n₁ : ℝ) / (N : ℝ) ≤ S.partialDensity Set.univ N := by
    rw [partialDensity_univ_eq]
    have h1 : ((m : ℝ) - 1) * (N : ℝ) ≤ (m : ℝ) * (G.card : ℝ) := by
      have hcast : (((m - 1) * N : ℕ) : ℝ) ≤ ((m * G.card : ℕ) : ℝ) := by exact_mod_cast hG_card
      rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one, Nat.cast_mul] at hcast
      exact hcast
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hG_real : (1 - 1 / (m : ℝ)) * (N : ℝ) ≤ (G.card : ℝ) := by
      have hdiv : ((m : ℝ) - 1) * (N : ℝ) / (m : ℝ) ≤ (G.card : ℝ) :=
        (div_le_iff₀ hm_pos).mpr (by linarith)
      have heq : ((m : ℝ) - 1) * (N : ℝ) / (m : ℝ) = (1 - 1 / (m : ℝ)) * (N : ℝ) := by field_simp
      linarith
    have hS_real : (G.card : ℝ) - (n₁ : ℝ) ≤ (((Finset.range N).filter (· ∈ S)).card : ℝ) := by
      by_cases hle : n₁ ≤ G.card
      · have hcast : ((G.card - n₁ : ℕ) : ℝ) ≤ (((Finset.range N).filter (· ∈ S)).card : ℝ) := by
          exact_mod_cast hcard_ge
        rw [Nat.cast_sub hle] at hcast
        exact hcast
      · have : (G.card : ℝ) - (n₁ : ℝ) ≤ 0 := by
          have : (G.card : ℝ) < (n₁ : ℝ) := by exact_mod_cast (show G.card < n₁ by omega)
          linarith
        have : (0 : ℝ) ≤ (((Finset.range N).filter (· ∈ S)).card : ℝ) := Nat.cast_nonneg _
        linarith
    have hnum : (1 - 1 / (m : ℝ) - (n₁ : ℝ) / (N : ℝ)) * (N : ℝ) ≤
        (((Finset.range N).filter (· ∈ S)).card : ℝ) := by
      have heq : (1 - 1 / (m : ℝ) - (n₁ : ℝ) / (N : ℝ)) * (N : ℝ) =
          (1 - 1 / (m : ℝ)) * (N : ℝ) - (n₁ : ℝ) := by field_simp
      linarith
    exact (le_div_iff₀ hN_real_pos).mpr hnum
  have hn₁_small : (n₁ : ℝ) / (N : ℝ) < δ / 2 := by
    have h1 : 2 * (n₁ : ℝ) / δ < (N : ℝ) := by
      have hc : 2 * (n₁ : ℝ) / δ ≤ (Nat.ceil (2 * (n₁ : ℝ) / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * (n₁ : ℝ) / δ) + 1 : ℕ) ≤ N := le_trans (le_max_right _ _) hN
      have h3 : (Nat.ceil (2 * (n₁ : ℝ) / δ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h2
      linarith
    rw [div_lt_iff₀ hN_real_pos]
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
