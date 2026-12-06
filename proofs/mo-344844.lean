import OMAStatements.S_mo_344844
import Mathlib

open scoped BigOperators

private lemma units_zpow_nonneg_mem {R : Type} [CommRing R] (A₀ : Subring R) (π : Rˣ)
    (hπ : (π : R) ∈ A₀) {k : ℤ} (hk : 0 ≤ k) : (↑(π ^ k) : R) ∈ A₀ := by
  lift k to ℕ using hk
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  exact A₀.pow_mem hπ k

private def ratioSet {R : Type} [CommRing R] (A₀ : Subring R) (π : Rˣ) (x : R) : Set ℝ :=
  {r : ℝ | ∃ (m : ℕ+) (k : ℤ),
    (↑(π ^ k) : R) * x ^ (m : ℕ) ∈ A₀ ∧ r = Real.exp ((k : ℝ) / (m : ℝ))}

private lemma ratioSet_bddBelow {R : Type} [CommRing R] (A₀ : Subring R) (π : Rˣ) (x : R) :
    BddBelow (ratioSet A₀ π x) := by
  refine ⟨0, ?_⟩
  rintro r ⟨m, k, _, rfl⟩
  exact (Real.exp_pos _).le

private lemma ratioSet_nonempty {R : Type} [CommRing R] (A₀ : Subring R) (π : Rˣ)
    (hexh : ∀ x : R, ∃ k : ℕ, (↑(π ^ (k : ℤ)) : R) * x ∈ A₀) (x : R) :
    (ratioSet A₀ π x).Nonempty := by
  rcases hexh x with ⟨k, hk⟩
  refine ⟨Real.exp ((k : ℝ) / ((1 : ℕ+) : ℝ)), 1, (k : ℤ), ?_, rfl⟩
  simpa using hk

private lemma isNonarchimedean_rho {R : Type} [CommRing R] (A₀ : Subring R) (π : Rˣ)
    (hπ : (π : R) ∈ A₀)
    (hexh : ∀ x : R, ∃ k : ℕ, (↑(π ^ (k : ℤ)) : R) * x ∈ A₀) :
    IsNonarchimedean (fun x : R => sInf (ratioSet A₀ π x)) := by
  intro x y
  apply le_of_forall_pos_lt_add
  intro ε hε
  set M : ℝ := max (sInf (ratioSet A₀ π x)) (sInf (ratioSet A₀ π y)) + ε
  have hx_lt : sInf (ratioSet A₀ π x) < M := by
    have := le_max_left (sInf (ratioSet A₀ π x)) (sInf (ratioSet A₀ π y))
    linarith
  have hy_lt : sInf (ratioSet A₀ π y) < M := by
    have := le_max_right (sInf (ratioSet A₀ π x)) (sInf (ratioSet A₀ π y))
    linarith
  rcases (csInf_lt_iff (ratioSet_bddBelow A₀ π x) (ratioSet_nonempty A₀ π hexh x)).mp hx_lt with
    ⟨r₁, ⟨m₁, k₁, hk₁, rfl⟩, hr₁⟩
  rcases (csInf_lt_iff (ratioSet_bddBelow A₀ π y) (ratioSet_nonempty A₀ π hexh y)).mp hy_lt with
    ⟨r₂, ⟨m₂, k₂, hk₂, rfl⟩, hr₂⟩
  have hM_pos : 0 < M := lt_trans (Real.exp_pos _) hr₁
  have hlog₁ : (k₁ : ℝ) / (m₁ : ℝ) < Real.log M := by
    rw [← Real.log_exp ((k₁ : ℝ) / (m₁ : ℝ))]
    exact Real.log_lt_log (Real.exp_pos _) hr₁
  have hlog₂ : (k₂ : ℝ) / (m₂ : ℝ) < Real.log M := by
    rw [← Real.log_exp ((k₂ : ℝ) / (m₂ : ℝ))]
    exact Real.log_lt_log (Real.exp_pos _) hr₂
  let b : ℕ+ := m₁ * m₂
  let a : ℤ := max (k₁ * (m₂ : ℤ)) (k₂ * (m₁ : ℤ))
  have ha₁ : k₁ * (m₂ : ℤ) ≤ a := le_max_left _ _
  have ha₂ : k₂ * (m₁ : ℤ) ≤ a := le_max_right _ _
  have hax : (↑(π ^ a) : R) * x ^ (b : ℕ) ∈ A₀ := by
    have hpow : (↑(π ^ (k₁ * (m₂ : ℤ))) : R) * x ^ (b : ℕ) ∈ A₀ := by
      have hmem := A₀.pow_mem hk₁ (m₂ : ℕ)
      rw [mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← pow_mul] at hmem
      simpa [b] using hmem
    have hdiff := units_zpow_nonneg_mem A₀ π hπ (sub_nonneg.mpr ha₁)
    have hmul := A₀.mul_mem hdiff hpow
    have hcalc : (↑(π ^ (a - k₁ * (m₂ : ℤ))) : R) * ((↑(π ^ (k₁ * (m₂ : ℤ))) : R) * x ^ (b : ℕ)) =
        (↑(π ^ a) : R) * x ^ (b : ℕ) := by
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel]
    rwa [hcalc] at hmul
  have hay : (↑(π ^ a) : R) * y ^ (b : ℕ) ∈ A₀ := by
    have hpow : (↑(π ^ (k₂ * (m₁ : ℤ))) : R) * y ^ (b : ℕ) ∈ A₀ := by
      have hmem := A₀.pow_mem hk₂ (m₁ : ℕ)
      rw [mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← pow_mul] at hmem
      have hb' : (m₂ : ℕ) * (m₁ : ℕ) = (b : ℕ) := by
        simpa [b] using mul_comm (m₂ : ℕ) (m₁ : ℕ)
      simpa [hb'] using hmem
    have hdiff := units_zpow_nonneg_mem A₀ π hπ (sub_nonneg.mpr ha₂)
    have hmul := A₀.mul_mem hdiff hpow
    have hcalc : (↑(π ^ (a - k₂ * (m₁ : ℤ))) : R) * ((↑(π ^ (k₂ * (m₁ : ℤ))) : R) * y ^ (b : ℕ)) =
        (↑(π ^ a) : R) * y ^ (b : ℕ) := by
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel]
    rwa [hcalc] at hmul
  have hab_lt : (a : ℝ) / (b : ℝ) < Real.log M := by
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by positivity
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by positivity
    have hb_eq : (b : ℝ) = (m₁ : ℝ) * (m₂ : ℝ) := by
      simp [b]
    rw [hb_eq, div_lt_iff₀ (mul_pos hm₁_pos hm₂_pos)]
    have h1 : (k₁ : ℝ) * (m₂ : ℝ) < Real.log M * ((m₁ : ℝ) * (m₂ : ℝ)) := by
      have := (div_lt_iff₀ hm₁_pos).mp hlog₁
      nlinarith
    have h2 : (k₂ : ℝ) * (m₁ : ℝ) < Real.log M * ((m₁ : ℝ) * (m₂ : ℝ)) := by
      have := (div_lt_iff₀ hm₂_pos).mp hlog₂
      nlinarith
    have hmax : (a : ℝ) = max ((k₁ : ℝ) * (m₂ : ℝ)) ((k₂ : ℝ) * (m₁ : ℝ)) := by
      simp [a]
    rw [hmax]
    exact max_lt h1 h2
  choose kx hkx using fun r : ℕ => hexh (x ^ r)
  choose ky hky using fun r : ℕ => hexh (y ^ r)
  let Kx : ℕ := (Finset.range (b : ℕ)).sup kx
  let Ky : ℕ := (Finset.range (b : ℕ)).sup ky
  let K₀ : ℕ := Kx + Ky
  have hrem : ∀ r₁ r₂ : ℕ, r₁ < (b : ℕ) → r₂ < (b : ℕ) →
      (↑(π ^ (K₀ : ℤ)) : R) * (x ^ r₁ * y ^ r₂) ∈ A₀ := by
    intro r₁ r₂ hr₁ hr₂
    have hkx_le : kx r₁ ≤ Kx := Finset.le_sup (Finset.mem_range.mpr hr₁)
    have hky_le : ky r₂ ≤ Ky := Finset.le_sup (Finset.mem_range.mpr hr₂)
    have hx_mem : (↑(π ^ (Kx : ℤ)) : R) * x ^ r₁ ∈ A₀ := by
      have hdiff := units_zpow_nonneg_mem A₀ π hπ (sub_nonneg.mpr (Int.ofNat_le.mpr hkx_le))
      have hmul := A₀.mul_mem hdiff (hkx r₁)
      have hcalc : (↑(π ^ ((Kx : ℤ) - (kx r₁ : ℤ))) : R) * ((↑(π ^ (kx r₁ : ℤ)) : R) * x ^ r₁) =
          (↑(π ^ (Kx : ℤ)) : R) * x ^ r₁ := by
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel]
      rwa [hcalc] at hmul
    have hy_mem : (↑(π ^ (Ky : ℤ)) : R) * y ^ r₂ ∈ A₀ := by
      have hdiff := units_zpow_nonneg_mem A₀ π hπ (sub_nonneg.mpr (Int.ofNat_le.mpr hky_le))
      have hmul := A₀.mul_mem hdiff (hky r₂)
      have hcalc : (↑(π ^ ((Ky : ℤ) - (ky r₂ : ℤ))) : R) * ((↑(π ^ (ky r₂ : ℤ)) : R) * y ^ r₂) =
          (↑(π ^ (Ky : ℤ)) : R) * y ^ r₂ := by
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel]
      rwa [hcalc] at hmul
    have hmul := A₀.mul_mem hx_mem hy_mem
    have hcalc : ((↑(π ^ (Kx : ℤ)) : R) * x ^ r₁) * ((↑(π ^ (Ky : ℤ)) : R) * y ^ r₂) =
        (↑(π ^ (K₀ : ℤ)) : R) * (x ^ r₁ * y ^ r₂) := by
      have hK : (K₀ : ℤ) = (Kx : ℤ) + (Ky : ℤ) := by simp [K₀]
      rw [hK, zpow_add, Units.val_mul]
      ring
    rwa [hcalc] at hmul
  have hN_ex : ∃ N : ℕ+,
      ((N : ℝ) * (a : ℝ) + (a.natAbs : ℝ) + (K₀ : ℝ)) / ((N : ℝ) * (b : ℝ)) < Real.log M := by
    have hgap : 0 < Real.log M - (a : ℝ) / (b : ℝ) := sub_pos.mpr hab_lt
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    let c : ℝ := ((a.natAbs : ℝ) + (K₀ : ℝ)) / ((b : ℝ) * (Real.log M - (a : ℝ) / (b : ℝ)))
    let Nnat : ℕ := Nat.floor c + 1
    have hNnat_pos : 0 < Nnat := Nat.succ_pos _
    let N : ℕ+ := ⟨Nnat, hNnat_pos⟩
    refine ⟨N, ?_⟩
    have hN_gt : c < (N : ℝ) := by
      have : c < (Nat.floor c : ℝ) + 1 := Nat.lt_floor_add_one c
      simpa [N, Nnat] using this
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hmul : (a.natAbs : ℝ) + (K₀ : ℝ) < (N : ℝ) * ((b : ℝ) * (Real.log M - (a : ℝ) / (b : ℝ))) :=
      (div_lt_iff₀ (mul_pos hb_pos hgap)).mp hN_gt
    rw [div_lt_iff₀ (mul_pos hN_pos hb_pos)]
    have hcancel : (a : ℝ) / (b : ℝ) * ((N : ℝ) * (b : ℝ)) = (N : ℝ) * (a : ℝ) := by
      field_simp [hb_pos.ne']
    linarith [show (N : ℝ) * ((b : ℝ) * (Real.log M - (a : ℝ) / (b : ℝ))) =
        Real.log M * ((N : ℝ) * (b : ℝ)) - (N : ℝ) * (a : ℝ) by
      rw [← hcancel]; ring]
  rcases hN_ex with ⟨N, hN⟩
  let kSum : ℤ := (N : ℤ) * a + (a.natAbs : ℤ) + (K₀ : ℤ)
  have hmemSum : (↑(π ^ kSum) : R) * (x + y) ^ ((N * b : ℕ+) : ℕ) ∈ A₀ := by
    rw [PNat.mul_coe, add_pow, Finset.mul_sum]
    apply A₀.sum_mem
    intro j hj
    have hjle : j ≤ (N : ℕ) * (b : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hb_pos : 0 < (b : ℕ) := b.pos
    let q₁ : ℕ := j / (b : ℕ)
    let r₁ : ℕ := j % (b : ℕ)
    let q₂ : ℕ := ((N : ℕ) * (b : ℕ) - j) / (b : ℕ)
    let r₂ : ℕ := ((N : ℕ) * (b : ℕ) - j) % (b : ℕ)
    have hr₁ : r₁ < (b : ℕ) := Nat.mod_lt _ hb_pos
    have hr₂ : r₂ < (b : ℕ) := Nat.mod_lt _ hb_pos
    have hj_eq : j = q₁ * (b : ℕ) + r₁ := by
      dsimp [q₁, r₁]
      rw [mul_comm]
      exact (Nat.div_add_mod j (b : ℕ)).symm
    have hnj_eq : (N : ℕ) * (b : ℕ) - j = q₂ * (b : ℕ) + r₂ := by
      dsimp [q₂, r₂]
      exact (Nat.div_add_mod' ((N : ℕ) * (b : ℕ) - j) (b : ℕ)).symm
    have hsum_j : j + ((N : ℕ) * (b : ℕ) - j) = (N : ℕ) * (b : ℕ) := Nat.add_sub_of_le hjle
    have hsum_qr : (q₁ + q₂) * (b : ℕ) + (r₁ + r₂) = (N : ℕ) * (b : ℕ) := by
      linarith [hj_eq, hnj_eq, hsum_j]
    have hq_le : q₁ + q₂ ≤ (N : ℕ) := by
      have h1 : (q₁ + q₂) * (b : ℕ) ≤ (N : ℕ) * (b : ℕ) := by linarith
      exact Nat.le_of_mul_le_mul_right h1 hb_pos
    have hq_ge : (N : ℕ) ≤ q₁ + q₂ + 1 := by
      have h2 : (N : ℕ) * (b : ℕ) < (q₁ + q₂ + 2) * (b : ℕ) := by linarith
      have h3 : (N : ℕ) < q₁ + q₂ + 2 := Nat.lt_of_mul_lt_mul_right h2
      omega
    let d : ℕ := (N : ℕ) - (q₁ + q₂)
    have hd_le : d ≤ 1 := by omega
    have hd_nonneg : 0 ≤ (d : ℤ) * a + (a.natAbs : ℤ) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le with hd0 | hd1
      · simp [hd0]
      · simp only [hd1, Nat.cast_one, one_mul]
        omega
    have hterm1 : (↑(π ^ a) : R) ^ q₁ * x ^ (q₁ * (b : ℕ)) ∈ A₀ := by
      have := A₀.pow_mem hax q₁
      rwa [mul_pow, ← pow_mul, mul_comm (b : ℕ) q₁] at this
    have hterm2 : (↑(π ^ a) : R) ^ q₂ * y ^ (q₂ * (b : ℕ)) ∈ A₀ := by
      have := A₀.pow_mem hay q₂
      rwa [mul_pow, ← pow_mul, mul_comm (b : ℕ) q₂] at this
    have hterm3 : (↑(π ^ (K₀ : ℤ)) : R) * (x ^ r₁ * y ^ r₂) ∈ A₀ := hrem r₁ r₂ hr₁ hr₂
    have hterm4 : (↑(π ^ ((d : ℤ) * a + (a.natAbs : ℤ))) : R) ∈ A₀ :=
      units_zpow_nonneg_mem A₀ π hπ hd_nonneg
    have hterm5 : (((N : ℕ) * (b : ℕ)).choose j : R) ∈ A₀ := natCast_mem A₀ _
    have hprod := A₀.mul_mem (A₀.mul_mem (A₀.mul_mem hterm1 hterm2) (A₀.mul_mem hterm3 hterm4)) hterm5
    have hexp_pi : ((q₁ : ℤ) * a + (q₂ : ℤ) * a + (K₀ : ℤ) + ((d : ℤ) * a + (a.natAbs : ℤ))) = kSum := by
      have hd_eq : (q₁ : ℤ) + (q₂ : ℤ) + (d : ℤ) = (N : ℤ) := by
        dsimp [d]
        omega
      dsimp [kSum]
      linear_combination a * hd_eq
    have hcalc : (↑(π ^ a) : R) ^ q₁ * x ^ (q₁ * (b : ℕ)) *
        ((↑(π ^ a) : R) ^ q₂ * y ^ (q₂ * (b : ℕ))) *
        ((↑(π ^ (K₀ : ℤ)) : R) * (x ^ r₁ * y ^ r₂) * (↑(π ^ ((d : ℤ) * a + (a.natAbs : ℤ))) : R)) *
        (((N : ℕ) * (b : ℕ)).choose j : R) =
        (↑(π ^ kSum) : R) * (x ^ j * y ^ ((N : ℕ) * (b : ℕ) - j) *
          (((N : ℕ) * (b : ℕ)).choose j : R)) := by
      have hxpow : x ^ (q₁ * (b : ℕ)) * x ^ r₁ = x ^ j := by
        rw [← pow_add, ← hj_eq]
      have hypow : y ^ (q₂ * (b : ℕ)) * y ^ r₂ = y ^ ((N : ℕ) * (b : ℕ) - j) := by
        rw [← pow_add, ← hnj_eq]
      have hpi : (↑(π ^ a) : R) ^ q₁ * (↑(π ^ a) : R) ^ q₂ * (↑(π ^ (K₀ : ℤ)) : R) *
          (↑(π ^ ((d : ℤ) * a + (a.natAbs : ℤ))) : R) = (↑(π ^ kSum) : R) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
          ← zpow_mul, ← zpow_mul, mul_comm a (q₁ : ℤ), mul_comm a (q₂ : ℤ),
          ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
          ← zpow_add, ← zpow_add, ← zpow_add, hexp_pi]
      calc (↑(π ^ a) : R) ^ q₁ * x ^ (q₁ * (b : ℕ)) *
          ((↑(π ^ a) : R) ^ q₂ * y ^ (q₂ * (b : ℕ))) *
          ((↑(π ^ (K₀ : ℤ)) : R) * (x ^ r₁ * y ^ r₂) * (↑(π ^ ((d : ℤ) * a + (a.natAbs : ℤ))) : R)) *
          (((N : ℕ) * (b : ℕ)).choose j : R)
          = ((↑(π ^ a) : R) ^ q₁ * (↑(π ^ a) : R) ^ q₂ * (↑(π ^ (K₀ : ℤ)) : R) *
              (↑(π ^ ((d : ℤ) * a + (a.natAbs : ℤ))) : R)) *
            ((x ^ (q₁ * (b : ℕ)) * x ^ r₁) * (y ^ (q₂ * (b : ℕ)) * y ^ r₂) *
              (((N : ℕ) * (b : ℕ)).choose j : R)) := by ring
        _ = (↑(π ^ kSum) : R) * (x ^ j * y ^ ((N : ℕ) * (b : ℕ) - j) *
              (((N : ℕ) * (b : ℕ)).choose j : R)) := by rw [hpi, hxpow, hypow]
    rwa [hcalc] at hprod
  have hmemR : Real.exp ((kSum : ℝ) / ((N * b : ℕ+) : ℝ)) ∈ ratioSet A₀ π (x + y) :=
    ⟨N * b, kSum, hmemSum, rfl⟩
  have hle : sInf (ratioSet A₀ π (x + y)) ≤ Real.exp ((kSum : ℝ) / ((N * b : ℕ+) : ℝ)) :=
    csInf_le (ratioSet_bddBelow A₀ π (x + y)) hmemR
  have hexp_lt : Real.exp ((kSum : ℝ) / ((N * b : ℕ+) : ℝ)) < M := by
    rw [← Real.exp_log hM_pos, Real.exp_lt_exp]
    have hkSum : (kSum : ℝ) = (N : ℝ) * (a : ℝ) + (a.natAbs : ℝ) + (K₀ : ℝ) := by
      simp [kSum]
    have hNb : ((N * b : ℕ+) : ℝ) = (N : ℝ) * (b : ℝ) := by
      simp
    rwa [hkSum, hNb]
  exact lt_of_le_of_lt hle hexp_lt

theorem OMA.solution : type_of% @OMA.S_mo_344844.main := by
  intro R _ A₀ π hπ hexh hsep
  refine ⟨isNonarchimedean_rho A₀ π hπ hexh, ?_⟩
  rintro ⟨x, hx0, m, hm⟩ ⟨B, ⟨N, hB⟩, hroot⟩
  apply hx0
  apply hsep
  intro k
  let y : R := (↑(π ^ (-((N : ℤ) + (k : ℤ)))) : R) * x
  have hym : y ^ m = 0 := by
    dsimp [y]
    rw [mul_pow, hm, mul_zero]
  have hym_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq, pow_zero] at hm
    apply hx0
    calc x = 1 * x := (one_mul x).symm
      _ = 0 * x := by rw [hm]
      _ = 0 := zero_mul x
  have hyB : y ∈ B := by
    apply hroot y m hym_pos
    rw [hym]
    exact B.zero_mem
  have hmem := hB y hyB
  have hcalc : (↑(π ^ (N : ℤ)) : R) * y = (↑(π ^ (-(k : ℤ))) : R) * x := by
    dsimp [y]
    have hexp : (N : ℤ) + -((N : ℤ) + (k : ℤ)) = -(k : ℤ) := by ring
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, hexp]
  rwa [hcalc] at hmem
