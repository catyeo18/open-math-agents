import OMAStatements.S_mo_259513
import Mathlib

open Finset

namespace OMA.S_mo_259513_proof

open OMA.S_mo_259513

theorem sum_cons {n : ℕ} (r : Row (n + 1)) (x0 : ℚ) (x : Fin n → ℚ) :
    ∑ i, r.coeff i * (Fin.cons x0 x : Fin (n + 1) → ℚ) i = r.coeff 0 * x0 + leftSide r x := by
  rw [Fin.sum_univ_succ]
  simp [leftSide]

theorem accepts_cons {n : ℕ} (r : Row (n + 1)) (x0 : ℚ) (x : Fin n → ℚ) :
    accepts r (Fin.cons x0 x) ↔ r.coeff 0 * x0 + leftSide r x ≤ r.rhs := by
  unfold accepts; rw [sum_cons]

theorem accepts_tail {n : ℕ} (r : Row (n + 1)) (h : r.coeff 0 = 0) (x0 : ℚ) (x : Fin n → ℚ) :
    accepts (tailRow r) x ↔ accepts r (Fin.cons x0 x) := by
  rw [accepts_cons, h, zero_mul, zero_add]
  rfl

theorem bound_eq {n : ℕ} (r : Row (n + 1)) (x : Fin n → ℚ) :
    bound r x = r.rhs / r.coeff 0 - ∑ i, r.coeff i.succ / r.coeff 0 * x i := by
  unfold bound leftSide
  rw [sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem accepts_paired {n : ℕ} (l u : Row (n + 1)) (x : Fin n → ℚ) :
    accepts (paired l u) x ↔ bound l x ≤ bound u x := by
  rw [bound_eq, bound_eq]
  unfold accepts paired
  simp only [sub_mul, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

theorem lower_iff {n : ℕ} (r : Row (n + 1)) (h : r.coeff 0 < 0) (x0 : ℚ) (x : Fin n → ℚ) :
    accepts r (Fin.cons x0 x) ↔ bound r x ≤ x0 := by
  rw [accepts_cons]
  unfold bound
  rw [div_le_iff_of_neg h]
  constructor <;> intro h' <;> linarith

theorem upper_iff {n : ℕ} (r : Row (n + 1)) (h : 0 < r.coeff 0) (x0 : ℚ) (x : Fin n → ℚ) :
    accepts r (Fin.cons x0 x) ↔ x0 ≤ bound r x := by
  rw [accepts_cons]
  unfold bound
  rw [le_div_iff₀ h]
  constructor <;> intro h' <;> linarith

theorem between (A B : Finset ℚ) (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    ∃ x : ℚ, (∀ a ∈ A, a ≤ x) ∧ (∀ b ∈ B, x ≤ b) := by
  by_cases hA : A.Nonempty
  · refine ⟨A.max' hA, fun a ha => A.le_max' a ha, fun b hb => ?_⟩
    exact h _ (A.max'_mem hA) b hb
  · by_cases hB : B.Nonempty
    · refine ⟨B.min' hB, fun a ha => (hA ⟨a, ha⟩).elim, fun b hb => B.min'_le b hb⟩
    · exact ⟨0, fun a ha => (hA ⟨a, ha⟩).elim, fun b hb => (hB ⟨b, hb⟩).elim⟩

theorem fm_step {n : ℕ} (S : Finset (Row (n + 1))) (x : Fin n → ℚ) :
    feasible (projection S) x ↔ ∃ x0 : ℚ, feasible S (Fin.cons x0 x) := by
  constructor
  · intro hx
    have hpair : ∀ l ∈ lowers S, ∀ u ∈ uppers S, bound l x ≤ bound u x := by
      intro l hl u hu
      rw [← accepts_paired]
      apply hx
      unfold projection
      apply mem_union_right
      exact mem_image.2 ⟨(l, u), mem_product.2 ⟨hl, hu⟩, rfl⟩
    obtain ⟨x0, h1, h2⟩ := between ((lowers S).image fun r => bound r x)
      ((uppers S).image fun r => bound r x) (by
        intro a ha b hb
        obtain ⟨l, hl, rfl⟩ := mem_image.1 ha
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
        exact hpair l hl u hu)
    refine ⟨x0, fun r hr => ?_⟩
    rcases lt_trichotomy (r.coeff 0) 0 with hneg | hzero | hpos
    · rw [lower_iff r hneg]
      exact h1 _ (mem_image.2 ⟨r, mem_filter.2 ⟨hr, hneg⟩, rfl⟩)
    · rw [← accepts_tail r hzero x0 x]
      apply hx
      unfold projection
      apply mem_union_left
      exact mem_image.2 ⟨r, mem_filter.2 ⟨hr, hzero⟩, rfl⟩
    · rw [upper_iff r hpos]
      exact h2 _ (mem_image.2 ⟨r, mem_filter.2 ⟨hr, hpos⟩, rfl⟩)
  · rintro ⟨x0, hx0⟩ r hr
    unfold projection at hr
    rcases mem_union.1 hr with h | h
    · obtain ⟨r', hr', rfl⟩ := mem_image.1 h
      have := mem_filter.1 hr'
      rw [accepts_tail r' this.2 x0 x]
      exact hx0 r' this.1
    · obtain ⟨⟨l, u⟩, hlu, rfl⟩ := mem_image.1 h
      obtain ⟨hl, hu⟩ := mem_product.1 hlu
      have hl' := mem_filter.1 hl
      have hu' := mem_filter.1 hu
      rw [accepts_paired]
      exact ((lower_iff l hl'.2 x0 x).1 (hx0 l hl'.1)).trans
        ((upper_iff u hu'.2 x0 x).1 (hx0 u hu'.1))

theorem hasRational_iff : ∀ (n : ℕ) (S : Finset (Row n)),
    hasRational n S = true ↔ ∃ p, feasible S p := by
  intro n
  induction n with
  | zero =>
    intro S
    simp only [hasRational, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨_, h⟩
    · rintro ⟨p, hp⟩
      have : p = fun _ => 0 := funext fun i => i.elim0
      rwa [this] at hp
  | succ n ih =>
    intro S
    simp only [hasRational]
    rw [ih]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨x0, h⟩ := (fm_step S x).1 hx
      exact ⟨_, h⟩
    · rintro ⟨p, hp⟩
      refine ⟨Fin.tail p, (fm_step S _).2 ⟨p 0, ?_⟩⟩
      rwa [Fin.cons_self_tail]

theorem accepts_outside {n : ℕ} (i : Fin n) (R : ℕ) (s : ℚ) (p : Fin n → ℚ) :
    accepts (outside i R s) p ↔ s * p i ≤ -((R : ℚ) + 1) := by
  unfold accepts outside
  simp [Pi.single_apply]

theorem fits_iff {n : ℕ} (S : Finset (Row n)) (R : ℕ) :
    fits S R = true ↔ ∀ p, feasible S p → ∀ i, -((R : ℚ) + 1) < p i ∧ p i < (R : ℚ) + 1 := by
  unfold fits
  simp only [decide_eq_true_eq]
  constructor
  · intro h p hp i
    obtain ⟨h1, h2⟩ := h i
    have e1 : ¬ ∃ q, feasible (insert (outside i R 1) S) q := by
      rw [← hasRational_iff]; simp [h1]
    have e2 : ¬ ∃ q, feasible (insert (outside i R (-1)) S) q := by
      rw [← hasRational_iff]; simp [h2]
    constructor
    · by_contra hc
      apply e1
      refine ⟨p, fun r hr => ?_⟩
      rcases mem_insert.1 hr with rfl | hr
      · rw [accepts_outside]; linarith
      · exact hp r hr
    · by_contra hc
      apply e2
      refine ⟨p, fun r hr => ?_⟩
      rcases mem_insert.1 hr with rfl | hr
      · rw [accepts_outside]; linarith
      · exact hp r hr
  · intro h i
    constructor
    · rw [Bool.eq_false_iff]
      intro ht
      obtain ⟨q, hq⟩ := (hasRational_iff n _).1 ht
      have a1 := (accepts_outside i R 1 q).1 (hq _ (mem_insert_self _ _))
      have a2 := h q (fun r hr => hq r (mem_insert_of_mem hr)) i
      linarith [a2.1]
    · rw [Bool.eq_false_iff]
      intro ht
      obtain ⟨q, hq⟩ := (hasRational_iff n _).1 ht
      have a1 := (accepts_outside i R (-1) q).1 (hq _ (mem_insert_self _ _))
      have a2 := h q (fun r hr => hq r (mem_insert_of_mem hr)) i
      linarith [a2.2]

theorem mem_intRange (R : ℕ) (z : ℤ) (h1 : -(R : ℤ) ≤ z) (h2 : z ≤ R) : z ∈ intRange R := by
  unfold intRange
  refine mem_image.2 ⟨(z + R).toNat, mem_range.2 (by omega), by omega⟩

theorem site_in_box {n : ℕ} (S : Finset (Row n)) (R : ℕ) (hf : fits S R = true)
    (p : Fin n → ℤ) (hp : isSite S p) : p ∈ OMA.S_mo_259513.box R := by
  have h := (fits_iff S R).1 hf _ hp
  unfold OMA.S_mo_259513.box
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := h i
  have h1' : -((R : ℤ) + 1) < p i := by exact_mod_cast h1
  have h2' : p i < (R : ℤ) + 1 := by exact_mod_cast h2
  exact mem_intRange R (p i) (by omega) (by omega)

def smallEquiv {n : ℕ} (S : Finset (Row n)) (R : ℕ) (hf : fits S R = true) :
    Small S R ≃ {p // isSite S p} where
  toFun := includeSmall S R
  invFun q := ⟨q.val, site_in_box S R hf q.val q.property, q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OMA.S_mo_259513_proof

open OMA.S_mo_259513_proof OMA.S_mo_259513 in
theorem OMA.solution : type_of% @OMA.S_mo_259513.main := by
  intro n S hb
  constructor
  · obtain ⟨R, hR⟩ := hb
    refine ⟨R, decide (smallGraph S R).Preconnected, ?_⟩
    have hf : fits S R = true := by
      rw [fits_iff]
      intro p hp i
      have := hR p hp i
      constructor <;> linarith [this.1, this.2]
    unfold trial
    rw [if_pos hf]
  · intro R b h
    unfold trial at h
    split_ifs at h with hf
    cases h
    rw [decide_eq_true_iff]
    let φ : smallGraph S R ≃g graph S :=
      { toEquiv := smallEquiv S R hf, map_rel_iff' := Iff.rfl }
    rw [φ.preconnected_iff]
    rfl
