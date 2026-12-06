import OMAStatements.S_mo_357810
import Mathlib

open OMA.S_mo_357810 Filter Topology Finset

namespace H357810

noncomputable def wt (p : ℝ) (L : ℕ) (a : Fin L → Bool) : ℝ :=
  p ^ upCount L a L * (1 - p) ^ (L - upCount L a L)

noncomputable def G (p : ℝ) (L : ℕ) (c : ℤ) (n m : ℕ) : ℝ := by
  classical
  exact ∑ a : Fin L → Bool,
    if (∃ j : ℕ, j ≤ m ∧ ((n + j : ℕ) : ℤ) + c ≤ 2 * (upCount L a (n + j) : ℤ)) then wt p L a else 0

theorem up_cons (L : ℕ) (b : Bool) (a : Fin L → Bool) (l : ℕ) :
    upCount (L + 1) (Fin.cons b a : Fin (L + 1) → Bool) (l + 1) =
      (if b then 1 else 0) + upCount L a l := by
  classical
  unfold upCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  congr 1
  · simp
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Fin.cons_succ]

theorem up_zero (L : ℕ) (a : Fin L → Bool) : upCount L a 0 = 0 := by
  classical
  unfold upCount
  simp

theorem up_le (L : ℕ) (a : Fin L → Bool) (l : ℕ) : upCount L a l ≤ L := by
  classical
  unfold upCount
  calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
    _ = L := by simp

theorem wt_cons (p : ℝ) (L : ℕ) (b : Bool) (a : Fin L → Bool) :
    wt p (L + 1) (Fin.cons b a : Fin (L + 1) → Bool) = (if b then p else 1 - p) * wt p L a := by
  unfold wt
  rw [up_cons]
  have hle := up_le L a L
  cases b
  · simp only [Bool.false_eq_true, if_false, zero_add]
    rw [show L + 1 - upCount L a L = (L - upCount L a L) + 1 by omega, pow_succ]
    ring
  · simp only [if_true]
    rw [show L + 1 - (1 + upCount L a L) = L - upCount L a L by omega, pow_add]
    ring

theorem sum_cons (L : ℕ) (Φ : (Fin (L + 1) → Bool) → ℝ) :
    ∑ a, Φ a = ∑ a : Fin L → Bool, Φ (Fin.cons true a) + ∑ a : Fin L → Bool, Φ (Fin.cons false a) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem wt_total (p : ℝ) (L : ℕ) : ∑ a : Fin L → Bool, wt p L a = 1 := by
  induction L with
  | zero => simp [wt, up_zero]
  | succ L ih =>
    rw [sum_cons]
    simp only [wt_cons, if_true, Bool.false_eq_true, if_false, ← mul_sum, ih]
    ring

theorem wt_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) (a : Fin L → Bool) : 0 ≤ wt p L a := by
  unfold wt
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem G_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) (c : ℤ) (n m : ℕ) : 0 ≤ G p L c n m := by
  unfold G
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact wt_nonneg p hp hp1 L a
  · exact le_refl 0

theorem G_le_one (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) (c : ℤ) (n m : ℕ) : G p L c n m ≤ 1 := by
  rw [← wt_total p L]
  unfold G
  apply Finset.sum_le_sum
  intro a _
  split_ifs
  · exact le_refl _
  · exact wt_nonneg p hp hp1 L a

theorem cond_true (L : ℕ) (a : Fin L → Bool) (c : ℤ) (n m : ℕ) :
    (∃ j : ℕ, j ≤ m ∧ ((n + 1 + j : ℕ) : ℤ) + c ≤
        2 * (upCount (L + 1) (Fin.cons true a : Fin (L + 1) → Bool) (n + 1 + j) : ℤ)) ↔
    (∃ j : ℕ, j ≤ m ∧ ((n + j : ℕ) : ℤ) + (c - 1) ≤ 2 * (upCount L a (n + j) : ℤ)) := by
  apply exists_congr
  intro j
  rw [show n + 1 + j = (n + j) + 1 by omega, up_cons]
  simp only [if_true]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem cond_false (L : ℕ) (a : Fin L → Bool) (c : ℤ) (n m : ℕ) :
    (∃ j : ℕ, j ≤ m ∧ ((n + 1 + j : ℕ) : ℤ) + c ≤
        2 * (upCount (L + 1) (Fin.cons false a : Fin (L + 1) → Bool) (n + 1 + j) : ℤ)) ↔
    (∃ j : ℕ, j ≤ m ∧ ((n + j : ℕ) : ℤ) + (c + 1) ≤ 2 * (upCount L a (n + j) : ℤ)) := by
  apply exists_congr
  intro j
  rw [show n + 1 + j = (n + j) + 1 by omega, up_cons]
  simp only [Bool.false_eq_true, if_false, zero_add]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem G_succ (p : ℝ) (L : ℕ) (c : ℤ) (n m : ℕ) :
    G p (L + 1) c (n + 1) m = p * G p L (c - 1) n m + (1 - p) * G p L (c + 1) n m := by
  classical
  unfold G
  rw [sum_cons]
  simp only [cond_true, cond_false, wt_cons, if_true, Bool.false_eq_true, if_false, mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp

theorem cond0_true (L : ℕ) (a : Fin L → Bool) (c : ℤ) (hc : 0 < c) (m : ℕ) :
    (∃ j : ℕ, j ≤ m + 1 ∧ ((0 + j : ℕ) : ℤ) + c ≤
        2 * (upCount (L + 1) (Fin.cons true a : Fin (L + 1) → Bool) (0 + j) : ℤ)) ↔
    (∃ j : ℕ, j ≤ m ∧ ((0 + j : ℕ) : ℤ) + (c - 1) ≤ 2 * (upCount L a (0 + j) : ℤ)) := by
  simp only [zero_add]
  constructor
  · rintro ⟨j, hj, h⟩
    cases j with
    | zero => rw [up_zero] at h; simp at h; omega
    | succ j =>
      rw [up_cons] at h
      simp only [if_true] at h
      push_cast at h
      exact ⟨j, by omega, by linarith⟩
  · rintro ⟨j, hj, h⟩
    refine ⟨j + 1, by omega, ?_⟩
    rw [up_cons]
    simp only [if_true]
    push_cast at h ⊢
    linarith

theorem cond0_false (L : ℕ) (a : Fin L → Bool) (c : ℤ) (hc : 0 < c) (m : ℕ) :
    (∃ j : ℕ, j ≤ m + 1 ∧ ((0 + j : ℕ) : ℤ) + c ≤
        2 * (upCount (L + 1) (Fin.cons false a : Fin (L + 1) → Bool) (0 + j) : ℤ)) ↔
    (∃ j : ℕ, j ≤ m ∧ ((0 + j : ℕ) : ℤ) + (c + 1) ≤ 2 * (upCount L a (0 + j) : ℤ)) := by
  simp only [zero_add]
  constructor
  · rintro ⟨j, hj, h⟩
    cases j with
    | zero => rw [up_zero] at h; simp at h; omega
    | succ j =>
      rw [up_cons] at h
      simp only [Bool.false_eq_true, if_false, zero_add] at h
      push_cast at h
      exact ⟨j, by omega, by linarith⟩
  · rintro ⟨j, hj, h⟩
    refine ⟨j + 1, by omega, ?_⟩
    rw [up_cons]
    simp only [Bool.false_eq_true, if_false, zero_add]
    push_cast at h ⊢
    linarith

theorem G_le0 (p : ℝ) (L : ℕ) (c : ℤ) (hc : c ≤ 0) (m : ℕ) : G p L c 0 m = 1 := by
  classical
  rw [← wt_total p L]
  unfold G
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [if_pos]
  exact ⟨0, Nat.zero_le _, by simp [up_zero]; omega⟩

theorem G0_succ (p : ℝ) (m : ℕ) (c : ℤ) (hc : 0 < c) :
    G p (m + 1) c 0 (m + 1) = p * G p m (c - 1) 0 m + (1 - p) * G p m (c + 1) 0 m := by
  classical
  unfold G
  rw [sum_cons]
  simp only [cond0_true m _ c hc, cond0_false m _ c hc, wt_cons, if_true, Bool.false_eq_true,
    if_false, mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp

theorem G00 (p : ℝ) (c : ℤ) (hc : 0 < c) : G p 0 c 0 0 = 0 := by
  classical
  unfold G
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [if_neg]
  rintro ⟨j, hj, h⟩
  have : j = 0 := by omega
  subst this
  simp [up_zero] at h
  omega

theorem finiteHit_eq (p : ℝ) (n m : ℕ) : finiteHit p n m = G p (n + m) 0 n m := by
  classical
  unfold finiteHit G wt
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  apply propext
  apply exists_congr
  intro j
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
  · push_cast; exact_mod_cast h2
  · push_cast at h2; exact_mod_cast h2

section anal
variable (p : ℝ)

noncomputable def H (m : ℕ) (c : ℤ) : ℝ := G p m c 0 m

noncomputable def r : ℝ := p / (1 - p)

noncomputable def bt (c : ℤ) : ℝ := if c ≤ 0 then 1 else r p ^ c.toNat

variable {p}

theorem q_pos (hp2 : p < 1 / 2) : 0 < 1 - p := by linarith

theorem r_nonneg (hp : 0 ≤ p) (hp2 : p < 1 / 2) : 0 ≤ r p := by
  unfold r; have := q_pos hp2; positivity

theorem r_lt_one (hp2 : p < 1 / 2) : r p < 1 := by
  unfold r; have := q_pos hp2
  rw [div_lt_one this]; linarith

theorem qr_eq (hp2 : p < 1 / 2) : (1 - p) * r p = p := by
  unfold r; have := q_pos hp2
  field_simp

theorem bt_nat (d : ℕ) : bt p (d : ℤ) = r p ^ d := by
  unfold bt
  split_ifs with h
  · have : d = 0 := by omega
    subst this; simp
  · simp

theorem bt_nonneg (hp : 0 ≤ p) (hp2 : p < 1 / 2) (c : ℤ) : 0 ≤ bt p c := by
  unfold bt
  split_ifs
  · norm_num
  · exact pow_nonneg (r_nonneg hp hp2) _

theorem bt_rec (hp2 : p < 1 / 2) (c : ℤ) (hc : 0 < c) :
    p * bt p (c - 1) + (1 - p) * bt p (c + 1) = bt p c := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, c = (d : ℤ) + 1 := ⟨(c - 1).toNat, by omega⟩
  subst hd
  have e1 : (d : ℤ) + 1 - 1 = ((d : ℕ) : ℤ) := by ring
  have e2 : (d : ℤ) + 1 + 1 = ((d + 2 : ℕ) : ℤ) := by push_cast; ring
  have e3 : (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3, bt_nat, bt_nat, bt_nat]
  have e := qr_eq hp2
  linear_combination (r p ^ d * (r p - 1)) * e

theorem H_le0 (m : ℕ) (c : ℤ) (hc : c ≤ 0) : H p m c = 1 := G_le0 p m c hc m

theorem H_zero (c : ℤ) (hc : 0 < c) : H p 0 c = 0 := G00 p c hc

theorem H_succ (m : ℕ) (c : ℤ) (hc : 0 < c) :
    H p (m + 1) c = p * H p m (c - 1) + (1 - p) * H p m (c + 1) := G0_succ p m c hc

theorem H_nonneg (hp : 0 ≤ p) (hp2 : p < 1 / 2) (m : ℕ) (c : ℤ) : 0 ≤ H p m c :=
  G_nonneg p hp (by linarith) m c 0 m

theorem H_le_one (hp : 0 ≤ p) (hp2 : p < 1 / 2) (m : ℕ) (c : ℤ) : H p m c ≤ 1 :=
  G_le_one p hp (by linarith) m c 0 m

theorem H_mono (hp : 0 ≤ p) (hp2 : p < 1 / 2) (m : ℕ) : ∀ c, H p m c ≤ H p (m + 1) c := by
  induction m with
  | zero =>
    intro c
    by_cases hc : c ≤ 0
    · rw [H_le0 0 c hc, H_le0 1 c hc]
    · rw [H_zero c (by omega)]; exact H_nonneg hp hp2 1 c
  | succ m ih =>
    intro c
    by_cases hc : c ≤ 0
    · rw [H_le0 _ c hc, H_le0 _ c hc]
    · rw [H_succ (m + 1) c (by omega), H_succ m c (by omega)]
      have := q_pos hp2
      have h1 := ih (c - 1)
      have h2 := ih (c + 1)
      nlinarith

theorem H_le_bt (hp : 0 ≤ p) (hp2 : p < 1 / 2) (m : ℕ) : ∀ c, H p m c ≤ bt p c := by
  induction m with
  | zero =>
    intro c
    by_cases hc : c ≤ 0
    · rw [H_le0 0 c hc]; unfold bt; rw [if_pos hc]
    · rw [H_zero c (by omega)]; exact bt_nonneg hp hp2 c
  | succ m ih =>
    intro c
    by_cases hc : c ≤ 0
    · rw [H_le0 _ c hc]; unfold bt; rw [if_pos hc]
    · rw [H_succ m c (by omega), ← bt_rec hp2 c (by omega)]
      have := q_pos hp2
      have h1 := ih (c - 1)
      have h2 := ih (c + 1)
      nlinarith

noncomputable def Hl (p : ℝ) (c : ℤ) : ℝ := ⨆ m, H p m c

theorem H_tend (hp : 0 ≤ p) (hp2 : p < 1 / 2) (c : ℤ) :
    Tendsto (fun m => H p m c) atTop (𝓝 (Hl p c)) := by
  apply tendsto_atTop_ciSup
  · exact monotone_nat_of_le_succ (fun m => H_mono hp hp2 m c)
  · exact ⟨1, by rintro _ ⟨m, rfl⟩; exact H_le_one hp hp2 m c⟩

theorem Hl_le_bt (hp : 0 ≤ p) (hp2 : p < 1 / 2) (c : ℤ) : Hl p c ≤ bt p c :=
  le_of_tendsto' (H_tend hp hp2 c) (fun m => H_le_bt hp hp2 m c)

theorem Hl_nonneg (hp : 0 ≤ p) (hp2 : p < 1 / 2) (c : ℤ) : 0 ≤ Hl p c :=
  ge_of_tendsto' (H_tend hp hp2 c) (fun m => H_nonneg hp hp2 m c)

theorem Hl_le0 (hp : 0 ≤ p) (hp2 : p < 1 / 2) (c : ℤ) (hc : c ≤ 0) : Hl p c = 1 := by
  refine tendsto_nhds_unique (H_tend hp hp2 c) ?_
  refine tendsto_const_nhds.congr (fun m => ?_)
  rw [H_le0 m c hc]

theorem Hl_rec (hp : 0 ≤ p) (hp2 : p < 1 / 2) (c : ℤ) (hc : 0 < c) :
    Hl p c = p * Hl p (c - 1) + (1 - p) * Hl p (c + 1) := by
  refine tendsto_nhds_unique ((H_tend hp hp2 c).comp (tendsto_add_atTop_nat 1)) ?_
  refine (((H_tend hp hp2 (c - 1)).const_mul p).add
    ((H_tend hp hp2 (c + 1)).const_mul (1 - p))).congr (fun m => ?_)
  rw [Function.comp_apply, H_succ m c hc]

theorem Hl_nat (hp : 0 ≤ p) (hp2 : p < 1 / 2) (d : ℕ) : Hl p (d : ℤ) = r p ^ d := by
  set u : ℕ → ℝ := fun d => Hl p (d : ℤ) with hu_def
  have hq := q_pos hp2
  have u0 : u 0 = 1 := Hl_le0 hp hp2 0 (le_refl 0)
  have hrec : ∀ d, u (d + 1) = p * u d + (1 - p) * u (d + 2) := by
    intro d
    have := Hl_rec hp hp2 ((d + 1 : ℕ) : ℤ) (by omega)
    simp only [hu_def]
    rw [this]
    congr 3
    all_goals (push_cast; ring)
  set w : ℕ → ℝ := fun d => u (d + 1) - u d with hw_def
  have hw : ∀ d, w (d + 1) = r p * w d := by
    intro d
    have e := hrec d
    have e2 := qr_eq hp2
    simp only [hw_def]
    have : (1 - p) * (u (d + 1 + 1) - u (d + 1)) = (1 - p) * (r p * (u (d + 1) - u d)) := by
      linear_combination (-1 : ℝ) * e - (u (d + 1) - u d) * e2
    exact mul_left_cancel₀ hq.ne' this
  have hwd : ∀ d, w d = r p ^ d * w 0 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [hw, ih, pow_succ]; ring
  have hud : ∀ d, u d = 1 + w 0 * ∑ i ∈ range d, r p ^ i := by
    intro d
    induction d with
    | zero => simp [u0]
    | succ d ih =>
      have : u (d + 1) = u d + w d := by simp only [hw_def]; ring
      rw [this, ih, hwd d, sum_range_succ]; ring
  have hr0 := r_nonneg hp hp2
  have hr1 := r_lt_one hp2
  have lim1 : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero (fun d => Hl_nonneg hp hp2 _) (fun d => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    have := Hl_le_bt hp hp2 (d : ℤ)
    rw [bt_nat] at this
    exact this
  have lim2 : Tendsto u atTop (𝓝 (1 + w 0 * (1 - r p)⁻¹)) := by
    have := ((hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat.const_mul (w 0)).const_add 1
    refine this.congr (fun d => ?_)
    rw [hud d]
  have hw0 : w 0 = r p - 1 := by
    have h := tendsto_nhds_unique lim2 lim1
    have hne : (1 - r p) ≠ 0 := by linarith
    field_simp at h
    linarith
  have := hud d
  rw [hw0] at this
  show u d = _
  rw [this]
  have g := geom_sum_mul (r p) d
  linear_combination g

theorem Hl_eq_bt (hp : 0 ≤ p) (hp2 : p < 1 / 2) (c : ℤ) : Hl p c = bt p c := by
  by_cases hc : c ≤ 0
  · rw [Hl_le0 hp hp2 c hc]; unfold bt; rw [if_pos hc]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, c = (d : ℤ) := ⟨c.toNat, by omega⟩
    rw [Hl_nat hp hp2, bt_nat]

variable (p)

noncomputable def E : ℕ → ℤ → ℝ
  | 0, c => bt p c
  | n + 1, c => p * E n (c - 1) + (1 - p) * E n (c + 1)

variable {p}

theorem F_tend (hp : 0 ≤ p) (hp2 : p < 1 / 2) (n : ℕ) :
    ∀ c, Tendsto (fun m => G p (n + m) c n m) atTop (𝓝 (E p n c)) := by
  induction n with
  | zero =>
    intro c
    have := H_tend hp hp2 c
    rw [Hl_eq_bt hp hp2] at this
    refine this.congr (fun m => ?_)
    simp only [H, zero_add]
  | succ n ih =>
    intro c
    refine (((ih (c - 1)).const_mul p).add ((ih (c + 1)).const_mul (1 - p))).congr (fun m => ?_)
    rw [show n + 1 + m = (n + m) + 1 by omega, G_succ]

theorem pascal (p q : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) * p ^ k * q ^ (n + 1 - k) * f k =
      p * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * q ^ (n - k) * f (k + 1) +
      q * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * q ^ (n - k) * f k := by
  have h1 : ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) * p ^ k * q ^ (n + 1 - k) * f k =
      ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1) +
        q ^ (n + 1) * f 0 := by
    rw [sum_range_succ']
    simp
  have h2 : ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1) =
      p * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * q ^ (n - k) * f (k + 1) +
      ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring
  have h3 : ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1) +
      q ^ (n + 1) * f 0 =
      q * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * q ^ (n - k) * f k := by
    rw [sum_range_succ, Nat.choose_succ_self, sum_range_succ' _ n, mul_add, mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul, Nat.sub_zero]
    congr 1
    · refine sum_congr rfl (fun k hk => ?_)
      have : n - k = (n - (k + 1)) + 1 := by simp at hk; omega
      rw [this, pow_succ]; ring
    · ring
  rw [h1, h2, add_assoc, h3]

theorem E_closed (n : ℕ) : ∀ c, E p n c = ∑ k ∈ range (n + 1),
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * bt p (c + n - 2 * k) := by
  induction n with
  | zero => intro c; simp [E]
  | succ n ih =>
    intro c
    rw [E, ih, ih, pascal p (1 - p) (fun k => bt p (c + ((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ))) n]
    congr 2
    · refine sum_congr rfl (fun k _ => ?_)
      congr 2; push_cast; ring
    · refine sum_congr rfl (fun k _ => ?_)
      congr 2; push_cast; ring

theorem bt_val (n k : ℕ) :
    bt p ((0 : ℤ) + (n : ℤ) - 2 * (k : ℤ)) = if n ≤ 2 * k then 1 else r p ^ (n - 2 * k) := by
  split_ifs with h
  · unfold bt; rw [if_pos (by omega)]
  · rw [show (0 : ℤ) + (n : ℤ) - 2 * (k : ℤ) = ((n - 2 * k : ℕ) : ℤ) by push_cast [Nat.cast_sub (by omega : 2 * k ≤ n)]; ring, bt_nat]

theorem E_zero_eq (hp : 0 ≤ p) (hp2 : p < 1 / 2) (n : ℕ) : E p n 0 = endpointExpression p n := by
  have hq := q_pos hp2
  rw [E_closed n 0]
  simp only [bt_val]
  set T : ℕ → ℝ := fun k => (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) with hT
  have hrefl : ∀ k, 2 * k < n → T k * r p ^ (n - 2 * k) = T (n - k) := by
    intro k hk
    simp only [hT]
    rw [Nat.choose_symm (by omega : k ≤ n), show n - (n - k) = k by omega]
    unfold r
    rw [div_pow]
    have e1 : n - k = k + (n - 2 * k) := by omega
    rw [e1, pow_add, pow_add]
    field_simp
  have step1 : ∑ k ∈ range (n + 1), T k * (if n ≤ 2 * k then 1 else r p ^ (n - 2 * k)) =
      ∑ k ∈ range (n + 1), (if n ≤ 2 * k then T k else 0) +
      ∑ k ∈ range (n + 1), (if 2 * k < n then T (n - k) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    split_ifs with h1 h2 h2
    · omega
    · ring
    · rw [hrefl k h2]; ring
    · omega
  have step2 : ∑ k ∈ range (n + 1), (if 2 * k < n then T (n - k) else 0) =
      ∑ k ∈ range (n + 1), (if n < 2 * k then T k else 0) := by
    rw [← sum_range_reflect (fun k => if n < 2 * k then T k else 0) (n + 1)]
    refine sum_congr rfl (fun k hk => ?_)
    simp only [mem_range] at hk
    simp only [show n + 1 - 1 - k = n - k by omega]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl
  have : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
      (if n ≤ 2 * k then 1 else r p ^ (n - 2 * k)) =
      ∑ k ∈ range (n + 1), T k * (if n ≤ 2 * k then 1 else r p ^ (n - 2 * k)) := rfl
  rw [this, step1, step2, ← sum_add_distrib]
  unfold endpointExpression
  refine sum_congr rfl (fun k _ => ?_)
  simp only [hT]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first | omega | ring

end anal

end H357810

open H357810 in
theorem OMA.solution : type_of% @OMA.S_mo_357810.main := by
  intro p t hp hp2 ht
  have hlim : ∀ n, Tendsto (fun m => finiteHit p n m) atTop (𝓝 (endpointExpression p n)) := by
    intro n
    rw [← E_zero_eq hp hp2 n]
    refine (F_tend hp hp2 n 0).congr (fun m => ?_)
    rw [finiteHit_eq]
  have hpm : ∀ n, 0 ≤ poissonMass t n := fun n => by unfold poissonMass; positivity
  apply tendsto_tsum_of_dominated_convergence (bound := fun n => poissonMass t n)
  · have := (Real.summable_pow_div_factorial t).mul_left (Real.exp (-t))
    refine this.congr (fun n => ?_)
    unfold poissonMass; ring
  · intro k
    exact (hlim k).const_mul _
  · refine Eventually.of_forall (fun m k => ?_)
    have h0 : 0 ≤ finiteHit p k m := by
      rw [finiteHit_eq]; exact G_nonneg p hp (by linarith) _ _ _ _
    have h1 : finiteHit p k m ≤ 1 := by
      rw [finiteHit_eq]; exact G_le_one p hp (by linarith) _ _ _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpm k) h0)]
    calc poissonMass t k * finiteHit p k m ≤ poissonMass t k * 1 :=
          mul_le_mul_of_nonneg_left h1 (hpm k)
      _ = poissonMass t k := mul_one _
