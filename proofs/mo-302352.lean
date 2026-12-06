import OMAStatements.S_mo_302352

/-!
# Proof of OMA.S_mo_302352.main

For `n = m + 1`, induction on finite subsets of `Fin n` bounds every polynomial coefficient of
`∏ i, (X ^ 2 - C (u i) * X + 1)` with `u i ∈ [-2, 2]` by `4 ^ n`, placing `body n` inside the
box `[-4 ^ n, 4 ^ n] ^ n` of side length `b = 2 * 4 ^ n` and finite Lebesgue measure.

For any grid `(a, h)` with `mesh h ≤ D`, if `mesh h ≤ 1` then `discrepancy ≤ A ≤ explicitBound`
by the unit-mesh hypothesis. If `1 < mesh h ≤ D`, bounding `gridPoints` inside the product of
integer intervals `Finset.Icc ⌈L_i⌉ ⌊U_i⌋` yields
`ncard * ∏ h_i ≤ (mesh h + b) ^ n`, and the binomial expansion of `(u + b) ^ (m + 1) / u`
gives `discrepancy ≤ (t + b) ^ (m + 1) / t + b ^ (m + 1) + vol ≤ explicitBound`.

As `D → ∞`, choosing `a ∈ body n` and `h ≡ D > b` leaves `gridPoints = {0}`, giving
`best (body n) D / D ^ m ≥ 1 - vol / D ^ (m + 1) → 1`. For the matching upper bound,
`explicitBound m A D / D ^ m → 1` when `m ≥ 1`, while for `m = 0` (`n = 1`, `body 1` an
interval of length `4`) every grid discrepancy is directly bounded by `1`.
-/

namespace MO302352Proof

open OMA.S_mo_302352 Polynomial MeasureTheory Filter
open scoped BigOperators Topology

private lemma prod_coeff_abs_le {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Icc (-2 : ℝ) 2)
    (s : Finset (Fin n)) :
    ∀ k : ℕ, |(∏ i ∈ s, (X ^ 2 - C (u i) * X + 1 : ℝ[X])).coeff k| ≤ (4 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> norm_num
  | insert i s his ih =>
    intro k
    rw [Finset.prod_insert his, Finset.card_insert_of_notMem his]
    let P : ℝ[X] := ∏ j ∈ s, (X ^ 2 - C (u j) * X + 1 : ℝ[X])
    change |((X ^ 2 - C (u i) * X + 1 : ℝ[X]) * P).coeff k| ≤ (4 : ℝ) ^ (s.card + 1)
    have hsplit : (X ^ 2 - C (u i) * X + 1 : ℝ[X]) * P =
        X ^ 2 * P - C (u i) * (X * P) + P := by ring
    rw [hsplit, coeff_add, coeff_sub, coeff_C_mul]
    have h1 : |(X ^ 2 * P).coeff k| ≤ (4 : ℝ) ^ s.card := by
      rcases lt_or_ge k 2 with hk | hk
      · rw [coeff_X_pow_mul']
        split_ifs with hle
        · omega
        · simp [pow_nonneg]
      · rw [coeff_X_pow_mul' P 2 k, if_pos hk]
        exact ih (k - 2)
    have h2 : |u i * (X * P).coeff k| ≤ 2 * (4 : ℝ) ^ s.card := by
      rw [abs_mul]
      have hui : |u i| ≤ 2 := abs_le.mpr (hu i)
      have hxp : |(X * P).coeff k| ≤ (4 : ℝ) ^ s.card := by
        cases k with
        | zero => simp [pow_nonneg]
        | succ k =>
          rw [coeff_X_mul]
          exact ih k
      exact mul_le_mul hui hxp (abs_nonneg _) (by norm_num)
    have h3 : |P.coeff k| ≤ (4 : ℝ) ^ s.card := ih k
    have htri : |(X ^ 2 * P).coeff k - u i * (X * P).coeff k + P.coeff k| ≤
        |(X ^ 2 * P).coeff k| + |u i * (X * P).coeff k| + |P.coeff k| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    calc
      |(X ^ 2 * P).coeff k - u i * (X * P).coeff k + P.coeff k|
          ≤ |(X ^ 2 * P).coeff k| + |u i * (X * P).coeff k| + |P.coeff k| := htri
      _ ≤ (4 : ℝ) ^ s.card + 2 * (4 : ℝ) ^ s.card + (4 : ℝ) ^ s.card := by linarith
      _ = (4 : ℝ) ^ (s.card + 1) := by rw [pow_succ]; ring

private lemma body_subset_box (n : ℕ) :
    body n ⊆ Set.univ.pi fun _ : Fin n => Set.Icc (-(4 : ℝ) ^ n) ((4 : ℝ) ^ n) := by
  rintro x ⟨u, hu, rfl⟩ j _
  dsimp [coeffVector]
  have h := prod_coeff_abs_le hu Finset.univ (2 * n - (j.val + 1))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact abs_le.mp h

private lemma volume_body_ne_top (n : ℕ) : MeasureTheory.volume (body n) ≠ ⊤ := by
  refine ne_of_lt ((measure_mono (body_subset_box n)).trans_lt ?_)
  rw [volume_pi_pi]
  refine ENNReal.prod_lt_top fun _ _ => ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private lemma gridPoints_ncard_prod_le {m : ℕ} (a h : Fin (m + 1) → ℝ)
    (hh : ∀ i, 0 < h i) :
    ((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i) ≤
      (mesh h + 2 * (4 : ℝ) ^ (m + 1)) ^ (m + 1) := by
  let R : ℝ := (4 : ℝ) ^ (m + 1)
  let b : ℝ := 2 * R
  let K : Fin (m + 1) → Finset ℤ := fun i =>
    Finset.Icc ⌈(-R - a i) / h i⌉ ⌊(R - a i) / h i⌋
  have hsub : gridPoints (body (m + 1)) a h ⊆ (Fintype.piFinset K : Set (Fin (m + 1) → ℤ)) := by
    intro z hz
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hbox := body_subset_box (m + 1) hz i (Set.mem_univ i)
    dsimp [K]
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ceil_le.mpr ((div_le_iff₀ (hh i)).mpr (by linarith [hbox.1]))
    · exact Int.le_floor.mpr ((le_div_iff₀ (hh i)).mpr (by linarith [hbox.2]))
  have hcard : (gridPoints (body (m + 1)) a h).ncard ≤ ∏ i, (K i).card := by
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Fintype.card_piFinset] at h1
  have hcoord : ∀ i, ((K i).card : ℝ) ≤ b / h i + 1 := by
    intro i
    dsimp [K]
    rw [Int.card_Icc]
    have hle1 : (-R - a i) / h i ≤ (⌈(-R - a i) / h i⌉ : ℝ) := Int.le_ceil _
    have hle2 : (⌊(R - a i) / h i⌋ : ℝ) ≤ (R - a i) / h i := Int.floor_le _
    by_cases hnonneg : 0 ≤ ⌊(R - a i) / h i⌋ + 1 - ⌈(-R - a i) / h i⌉
    · have hcast : ((⌊(R - a i) / h i⌋ + 1 - ⌈(-R - a i) / h i⌉).toNat : ℝ) =
          (⌊(R - a i) / h i⌋ : ℝ) + 1 - (⌈(-R - a i) / h i⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [hcast]
      have hb : (R - a i) / h i - (-R - a i) / h i = b / h i := by
        dsimp [b]
        ring
      linarith
    · have h0 : (⌊(R - a i) / h i⌋ + 1 - ⌈(-R - a i) / h i⌉).toNat = 0 :=
        Int.toNat_of_nonpos (le_of_not_ge hnonneg)
      rw [h0, Nat.cast_zero]
      have hpos : 0 ≤ b / h i + 1 := by
        have hR : 0 ≤ b := by positivity
        exact add_nonneg (div_nonneg hR (hh i).le) zero_le_one
      exact hpos
  have hprod_le : ((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i) ≤
      ∏ i, (b + h i) := by
    have h1 : ((gridPoints (body (m + 1)) a h).ncard : ℝ) ≤ ∏ i, ((K i).card : ℝ) := by
      exact_mod_cast hcard
    have hprod_pos : 0 ≤ ∏ i, h i := Finset.prod_nonneg fun i _ => (hh i).le
    calc
      ((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i)
          ≤ (∏ i, ((K i).card : ℝ)) * (∏ i, h i) := mul_le_mul_of_nonneg_right h1 hprod_pos
      _ = ∏ i, ((K i).card : ℝ) * h i := by rw [Finset.prod_mul_distrib]
      _ ≤ ∏ i, (b + h i) := by
        refine Finset.prod_le_prod (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hh i).le) ?_
        intro i _
        have hc := mul_le_mul_of_nonneg_right (hcoord i) (hh i).le
        have hhi : h i ≠ 0 := (hh i).ne'
        have hrw : (b / h i + 1) * h i = b + h i := by field_simp [hhi]
        linarith
  have hmesh_le : ∏ i : Fin (m + 1), (b + h i) ≤ (mesh h + b) ^ (m + 1) := by
    calc
      ∏ i : Fin (m + 1), (b + h i)
          ≤ ∏ _i : Fin (m + 1), (mesh h + b) := by
        refine Finset.prod_le_prod (fun i _ => add_nonneg (by positivity) (hh i).le) fun i _ => ?_
        have hle : h i ≤ mesh h := Finset.le_sup' h (Finset.mem_univ i)
        linarith
      _ = (mesh h + b) ^ (m + 1) := by simp [Finset.prod_const]
  exact hprod_le.trans hmesh_le

private lemma add_pow_div_le (m : ℕ) {b u t : ℝ} (hb : 0 ≤ b) (hu : 1 ≤ u) (hut : u ≤ t) :
    (u + b) ^ (m + 1) / u ≤ (t + b) ^ (m + 1) / t + b ^ (m + 1) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have ht0 : 0 < t := lt_of_lt_of_le hu0 hut
  conv_lhs => rw [add_pow, Finset.sum_range_succ']
  conv_rhs => rw [add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_div, add_div, add_assoc]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have hdiv_u : u ^ (k + 1) * b ^ (m + 1 - (k + 1)) * ↑((m + 1).choose (k + 1)) / u =
        u ^ k * b ^ (m + 1 - (k + 1)) * ↑((m + 1).choose (k + 1)) := by
      rw [pow_succ']
      field_simp [hu0.ne']
    have hdiv_t : t ^ (k + 1) * b ^ (m + 1 - (k + 1)) * ↑((m + 1).choose (k + 1)) / t =
        t ^ k * b ^ (m + 1 - (k + 1)) * ↑((m + 1).choose (k + 1)) := by
      rw [pow_succ']
      field_simp [ht0.ne']
    rw [hdiv_u, hdiv_t]
    gcongr
  · have h1 : b ^ (m + 1) / u ≤ b ^ (m + 1) := div_le_self (pow_nonneg hb _) hu
    have h2 : 0 ≤ b ^ (m + 1) / t := div_nonneg (pow_nonneg hb _) ht0.le
    linarith

private lemma explicitBound_upper (m : ℕ) {A D : ℝ}
    (hA : A ∈ upperBounds (errors (body (m + 1)) 1)) (_hD : 0 < D) :
    explicitBound m A D ∈ upperBounds (errors (body (m + 1)) D) := by
  intro e he
  rcases he with rfl | ⟨a, h, hh, hmeshD, rfl⟩
  · have h0 : (0 : ℝ) ≤ A := hA (Set.mem_insert 0 _)
    exact h0.trans (le_max_left _ _)
  · by_cases hmesh1 : mesh h ≤ 1
    · have he1 : discrepancy (body (m + 1)) a h ∈ errors (body (m + 1)) 1 :=
        Set.mem_insert_of_mem 0 ⟨a, h, hh, hmesh1, rfl⟩
      exact (hA he1).trans (le_max_left _ _)
    · have hu1 : 1 ≤ mesh h := le_of_not_ge hmesh1
      have hu0 : 0 < mesh h := lt_of_lt_of_le zero_lt_one hu1
      let b : ℝ := 2 * (4 : ℝ) ^ (m + 1)
      let t : ℝ := max 1 D
      have hut : mesh h ≤ t := hmeshD.trans (le_max_right 1 D)
      have hnc : ((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i) ≤
          (mesh h + b) ^ (m + 1) := gridPoints_ncard_prod_le a h hh
      let V : ℝ := (MeasureTheory.volume (body (m + 1))).toReal
      have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
      have hP0 : 0 ≤ ((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i) :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hh i).le)
      have habs : |((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i) - V| ≤
          (mesh h + b) ^ (m + 1) + V := by
        rw [abs_sub_le_iff]
        constructor <;> linarith
      have hdiv : discrepancy (body (m + 1)) a h ≤
          (mesh h + b) ^ (m + 1) / mesh h + V := by
        dsimp [discrepancy]
        rw [div_le_iff₀ hu0]
        calc
          |((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i) - V|
              ≤ (mesh h + b) ^ (m + 1) + V := habs
          _ ≤ (mesh h + b) ^ (m + 1) + V * mesh h := by
            nlinarith [hV0, hu1]
          _ = ((mesh h + b) ^ (m + 1) / mesh h + V) * mesh h := by
            field_simp [hu0.ne']
      have hpow := add_pow_div_le m (by positivity : 0 ≤ b) hu1 hut
      have hbound : discrepancy (body (m + 1)) a h ≤
          (t + b) ^ (m + 1) / t + b ^ (m + 1) + V := by linarith
      exact hbound.trans (le_max_right _ _)

private lemma mem_body_zero (n : ℕ) : coeffVector n (fun _ => 0) ∈ body n :=
  ⟨fun _ => 0, fun _ => ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma best_lower_of_large {m : ℕ} {D : ℝ} (hD : 2 * (4 : ℝ) ^ (m + 1) < D)
    (hbdd : BddAbove (errors (body (m + 1)) D)) :
    (D ^ (m + 1) - (MeasureTheory.volume (body (m + 1))).toReal) / D ≤ best (body (m + 1)) D := by
  let a : Fin (m + 1) → ℝ := coeffVector (m + 1) (fun _ => 0)
  let h : Fin (m + 1) → ℝ := fun _ => D
  have hh : ∀ i, 0 < h i := fun _ => lt_trans (by positivity) hD
  have hmesh : mesh h = D := by
    dsimp [mesh, h]
    exact Finset.sup'_const _ _
  have hgrid : gridPoints (body (m + 1)) a h = {0} := by
    ext z
    rw [Set.mem_singleton_iff]
    constructor
    · intro hz
      ext i
      have ha_box := body_subset_box (m + 1) (mem_body_zero (m + 1)) i (Set.mem_univ i)
      have hz_box := body_subset_box (m + 1) hz i (Set.mem_univ i)
      have hdiff : |(z i : ℝ) * D| ≤ 2 * (4 : ℝ) ^ (m + 1) := by
        rw [abs_le]
        constructor <;> linarith [ha_box.1, ha_box.2, hz_box.1, hz_box.2]
      rw [abs_mul, abs_of_pos (hh i)] at hdiff
      have hlt1 : |(z i : ℝ)| < 1 := by
        have : |(z i : ℝ)| * D < 1 * D := hdiff.trans_lt (by linarith)
        exact lt_of_mul_lt_mul_right this (hh i).le
      have hcast : |z i| < 1 := by exact_mod_cast hlt1
      have hbounds : -1 < z i ∧ z i < 1 := abs_lt.mp hcast
      change z i = (0 : ℤ)
      omega
    · rintro rfl
      change (fun i => a i + ((0 : Fin (m + 1) → ℤ) i : ℝ) * h i) ∈ body (m + 1)
      simpa using mem_body_zero (m + 1)
  have hncard : (gridPoints (body (m + 1)) a h).ncard = 1 := by
    rw [hgrid, Set.ncard_singleton]
  have hmem : discrepancy (body (m + 1)) a h ∈ errors (body (m + 1)) D :=
    Set.mem_insert_of_mem 0 ⟨a, h, hh, hmesh.le, rfl⟩
  have hle : discrepancy (body (m + 1)) a h ≤ best (body (m + 1)) D :=
    le_csSup hbdd hmem
  have hdisc : discrepancy (body (m + 1)) a h =
      |D ^ (m + 1) - (MeasureTheory.volume (body (m + 1))).toReal| / D := by
    dsimp [discrepancy]
    rw [hncard, Nat.cast_one, one_mul, hmesh]
    simp [h, Finset.prod_const]
  rw [hdisc] at hle
  have hle2 : (D ^ (m + 1) - (MeasureTheory.volume (body (m + 1))).toReal) / D ≤
      |D ^ (m + 1) - (MeasureTheory.volume (body (m + 1))).toReal| / D :=
    div_le_div_of_nonneg_right (le_abs_self _) (hh 0).le
  exact hle2.trans hle

private lemma body_one_eq : body 1 = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-2 : ℝ) 2} := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    dsimp [coeffVector]
    have hcoeff : (∏ i : Fin 1, (X ^ 2 - C (u i) * X + 1 : ℝ[X])).coeff 1 = -u 0 := by
      simp [coeff_one]
    rw [hcoeff]
    have h := hu 0
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · intro hx
    refine ⟨fun _ => -x 0, fun _ => ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    ext i
    fin_cases i
    dsimp [coeffVector]
    simp [coeff_one]

private lemma dim_one_discrepancy_le_one (D : ℝ) :
    ∀ e ∈ errors (body 1) D, e ≤ 1 := by
  intro e he
  rcases he with rfl | ⟨a, h, hh, _, rfl⟩
  · norm_num
  · let h0 : ℝ := h 0
    have hh0 : 0 < h0 := hh 0
    have hmesh : mesh h = h0 := by
      dsimp [mesh]
      exact le_antisymm (Finset.sup'_le _ _ fun i _ => by fin_cases i; exact le_rfl)
        (Finset.le_sup' h (Finset.mem_univ 0))
    have hprod : (∏ i : Fin 1, h i) = h0 := Fin.prod_univ_one h
    have hvol : (MeasureTheory.volume (body 1)).toReal = 4 := by
      rw [body_one_eq]
      have heq : {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-2 : ℝ) 2} =
          Set.univ.pi fun _ : Fin 1 => Set.Icc (-2 : ℝ) 2 := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_pi]
        simp only [Set.mem_univ, forall_true_left, Fin.forall_fin_one]
      rw [heq, volume_pi_pi]
      simp [Real.volume_Icc]
      norm_num
    let L : ℝ := (-2 - a 0) / h0
    let U : ℝ := (2 - a 0) / h0
    have hUL : U - L = 4 / h0 := by
      dsimp [U, L]
      ring
    let K : Finset ℤ := Finset.Icc ⌈L⌉ ⌊U⌋
    have hgrid_eq : gridPoints (body 1) a h =
        (fun k : ℤ => fun _ : Fin 1 => k) '' (K : Set ℤ) := by
      ext z
      simp only [gridPoints, body_one_eq, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, K,
        Finset.mem_Icc]
      constructor
      · intro hz
        refine ⟨z 0, ⟨Int.ceil_le.mpr ((div_le_iff₀ hh0).mpr (by linarith [hz.1])),
          Int.le_floor.mpr ((le_div_iff₀ hh0).mpr (by linarith [hz.2]))⟩, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨k, hk, rfl⟩
        have hkL : L ≤ (k : ℝ) := (Int.le_ceil L).trans (by exact_mod_cast hk.1)
        have hkU : (k : ℝ) ≤ U := (by exact_mod_cast hk.2 : (k : ℝ) ≤ ⌊U⌋).trans (Int.floor_le U)
        have h1 : -2 ≤ a 0 + (k : ℝ) * h0 := by
          have := (div_le_iff₀ hh0).mp hkL
          linarith
        have h2 : a 0 + (k : ℝ) * h0 ≤ 2 := by
          have := (le_div_iff₀ hh0).mp hkU
          linarith
        exact ⟨h1, h2⟩
    have hinj : Function.Injective (fun k : ℤ => fun _ : Fin 1 => k) := fun k₁ k₂ heq =>
      congrFun heq 0
    have hncard : (gridPoints (body 1) a h).ncard = K.card := by
      rw [hgrid_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
    have hupper : (K.card : ℝ) * h0 ≤ 4 + h0 := by
      dsimp [K]
      rw [Int.card_Icc]
      by_cases hnn : 0 ≤ ⌊U⌋ + 1 - ⌈L⌉
      · have hcast : ((⌊U⌋ + 1 - ⌈L⌉).toNat : ℝ) = (⌊U⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]
        have hle : (⌊U⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) ≤ 4 / h0 + 1 := by
          linarith [Int.floor_le U, Int.le_ceil L, hUL]
        have hm := mul_le_mul_of_nonneg_right hle hh0.le
        have hrw : (4 / h0 + 1) * h0 = 4 + h0 := by field_simp [hh0.ne']
        linarith
      · have h0' : (⌊U⌋ + 1 - ⌈L⌉).toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge hnn)
        rw [h0', Nat.cast_zero, zero_mul]
        linarith
    have hlower : 4 - h0 ≤ (K.card : ℝ) * h0 := by
      by_cases h4 : 4 ≤ h0
      · have hnn : 0 ≤ (K.card : ℝ) * h0 := mul_nonneg (Nat.cast_nonneg _) hh0.le
        linarith
      · have hh4 : h0 < 4 := lt_of_not_ge h4
        have hdiff_gt : (1 : ℝ) < U - L := by
          rw [hUL, one_lt_div hh0]
          exact hh4
        have hlt : 0 < (⌊U⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) := by
          linarith [Int.sub_one_lt_floor U, Int.ceil_lt_add_one L, hdiff_gt]
        have hnn : 0 ≤ ⌊U⌋ + 1 - ⌈L⌉ := by
          have : (0 : ℝ) < ((⌊U⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by exact_mod_cast hlt
          exact_mod_cast this.le
        dsimp [K]
        rw [Int.card_Icc]
        have hcast : ((⌊U⌋ + 1 - ⌈L⌉).toNat : ℝ) = (⌊U⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]
        have hge : 4 / h0 - 1 ≤ (⌊U⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) := by
          linarith [Int.sub_one_lt_floor U, Int.ceil_lt_add_one L, hUL]
        have hm := mul_le_mul_of_nonneg_right hge hh0.le
        have hrw : (4 / h0 - 1) * h0 = 4 - h0 := by field_simp [hh0.ne']
        linarith
    dsimp [discrepancy]
    rw [hncard, hprod, hmesh, hvol]
    rw [div_le_one hh0, abs_sub_le_iff]
    constructor <;> linarith

theorem proof_main :
    ∀ (m : ℕ) (A : ℝ), A ∈ upperBounds (errors (body (m + 1)) 1) →
      (∀ D : ℝ, 0 < D →
        explicitBound m A D ∈ upperBounds (errors (body (m + 1)) D) ∧
        IsLUB (errors (body (m + 1)) D) (best (body (m + 1)) D)) ∧
      Filter.Tendsto (fun D => best (body (m + 1)) D / D ^ m) Filter.atTop (nhds 1) := by
  intro m A hA
  have hpart1 : ∀ D : ℝ, 0 < D →
      explicitBound m A D ∈ upperBounds (errors (body (m + 1)) D) ∧
      IsLUB (errors (body (m + 1)) D) (best (body (m + 1)) D) := fun D hD =>
    let hup := explicitBound_upper m hA hD
    ⟨hup, isLUB_csSup ⟨0, Set.mem_insert 0 _⟩ ⟨explicitBound m A D, hup⟩⟩
  refine ⟨hpart1, ?_⟩
  let V : ℝ := (MeasureTheory.volume (body (m + 1))).toReal
  let b : ℝ := 2 * (4 : ℝ) ^ (m + 1)
  have htend_low : Filter.Tendsto (fun D : ℝ => 1 - V / D ^ (m + 1)) Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun D : ℝ => D ^ (m + 1)) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop (Nat.succ_ne_zero m)
    have hdiv : Filter.Tendsto (fun D : ℝ => V / D ^ (m + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hpow
    simpa using tendsto_const_nhds.sub hdiv
  have hev_low : ∀ᶠ D : ℝ in Filter.atTop,
      1 - V / D ^ (m + 1) ≤ best (body (m + 1)) D / D ^ m := by
    refine Filter.eventually_atTop.mpr ⟨max 1 (b + 1), fun D hD => ?_⟩
    have hD1 : 1 ≤ D := (le_max_left _ _).trans hD
    have hDb : b < D := by linarith [le_max_right (1 : ℝ) (b + 1)]
    have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
    have hDm : 0 < D ^ m := pow_pos hD0 m
    have hbdd : BddAbove (errors (body (m + 1)) D) := ⟨explicitBound m A D, (hpart1 D hD0).1⟩
    have hlow := best_lower_of_large (m := m) hDb hbdd
    have hdiv := div_le_div_of_nonneg_right hlow hDm.le
    have hlhs : (D ^ (m + 1) - V) / D / D ^ m = 1 - V / D ^ (m + 1) := by
      rw [div_div, ← pow_succ']
      field_simp [hD0.ne']
    rwa [hlhs] at hdiv
  cases m with
  | zero =>
    have htend_high : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    have hev_high : ∀ᶠ D : ℝ in Filter.atTop, best (body 1) D / D ^ 0 ≤ 1 := by
      refine Filter.eventually_atTop.mpr ⟨1, fun D _ => ?_⟩
      rw [pow_zero, div_one]
      exact csSup_le ⟨0, Set.mem_insert 0 _⟩ (dim_one_discrepancy_le_one D)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_high hev_low hev_high
  | succ k =>
    let high : ℝ → ℝ := fun D =>
      max (A / D ^ (k + 1)) ((1 + b / D) ^ (k + 2) + (b ^ (k + 2) + V) / D ^ (k + 1))
    have htend_high : Filter.Tendsto high Filter.atTop (nhds 1) := by
      have hpow1 : Filter.Tendsto (fun D : ℝ => D ^ (k + 1)) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop (Nat.succ_ne_zero k)
      have h1 : Filter.Tendsto (fun D : ℝ => A / D ^ (k + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hpow1
      have h2 : Filter.Tendsto (fun D : ℝ => (1 + b / D) ^ (k + 2)) Filter.atTop (nhds 1) := by
        have hbD : Filter.Tendsto (fun D : ℝ => 1 + b / D) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        simpa using hbD.pow (k + 2)
      have h3 : Filter.Tendsto (fun D : ℝ => (b ^ (k + 2) + V) / D ^ (k + 1))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hpow1
      have hsum : Filter.Tendsto
          (fun D : ℝ => (1 + b / D) ^ (k + 2) + (b ^ (k + 2) + V) / D ^ (k + 1))
          Filter.atTop (nhds 1) := by
        simpa using h2.add h3
      have hmax : Filter.Tendsto high Filter.atTop (nhds (max 0 1)) := h1.max hsum
      simpa using hmax
    have hev_high : ∀ᶠ D : ℝ in Filter.atTop,
        best (body (k + 2)) D / D ^ (k + 1) ≤ high D := by
      refine Filter.eventually_atTop.mpr ⟨1, fun D hD1 => ?_⟩
      have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
      have hDm : 0 < D ^ (k + 1) := pow_pos hD0 (k + 1)
      have hbest : best (body (k + 2)) D ≤ explicitBound (k + 1) A D :=
        csSup_le ⟨0, Set.mem_insert 0 _⟩ (hpart1 D hD0).1
      have hdiv := div_le_div_of_nonneg_right hbest hDm.le
      have hexp : explicitBound (k + 1) A D / D ^ (k + 1) = high D := by
        dsimp [explicitBound, high]
        rw [max_eq_right hD1, div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hDm.le),
          ← div_eq_mul_inv, ← div_eq_mul_inv]
        congr 1
        have hpow : (D + b) ^ (k + 2) / D / D ^ (k + 1) = (1 + b / D) ^ (k + 2) := by
          rw [div_div, ← pow_succ', ← div_pow, add_div, div_self hD0.ne']
        rw [add_div, add_div, hpow, add_assoc]
        ring
      rwa [hexp] at hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_high hev_low hev_high

end MO302352Proof

theorem OMA.solution : type_of% @OMA.S_mo_302352.main := MO302352Proof.proof_main
