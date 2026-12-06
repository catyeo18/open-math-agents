import OMAReductions.R_Green69_green_69_R4
import Mathlib

/-!
Every ordered pair of distinct points of A spans one line of Lset, and the pairs that span
a line L are exactly the ordered pairs of distinct points of A ∩ L. With m_L = |A ∩ L|,
this gives |A|(|A| - 1) = Σ_L m_L(m_L - 1), where m_L ≥ 2. A pair has a third point on its
line iff m_L ≥ 3, so numPairsWithThird = Σ_{m_L ≥ 3} m_L(m_L - 1), and the ordinary lines
contribute 2 t₂. On a line with m_L ≥ 4 we have m_L(m_L - 1) ≤ k(k - 1)(m_L - 3), and the
Melchior hypothesis bounds Σ (m_L - 3) by t₂ - 3. For k = 4 every m_L is 2, 3 or 4, the
excess equals t₄, and |A|(|A| - 1) = 2t₂ + 6t₃ + 12t₄.
-/

namespace OMA.P_Green69_green_69_R4_H2
open scoped Classical

abbrev Pt := ℝ × ℝ

noncomputable def S (B : Finset Pt) : Finset (Pt × Pt) :=
  (B ×ˢ B).filter (fun pq => pq.1 ≠ pq.2 ∧ ∃ z ∈ B, z ≠ pq.1 ∧ z ≠ pq.2 ∧ z ∈ line[ℝ, pq.1, pq.2])

lemma pairs_eq (B : Finset Pt) : Green69.numPairsWithThird B = (S B).card := by
  unfold Green69.numPairsWithThird S
  congr 1

lemma col_sub {x y : Pt} {T : Set Pt} (h : T ⊆ (line[ℝ, x, y] : Set Pt)) : Collinear ℝ T := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, y -ᵥ x, fun p hp => ?_⟩
  have hp' : p ∈ line[ℝ, x, y] := h hp
  rw [← vsub_vadd p x, vadd_left_mem_affineSpan_pair] at hp'
  obtain ⟨r, hr⟩ := hp'
  exact ⟨r, by rw [hr, vsub_vadd]⟩

noncomputable def ML (A : Finset Pt) (L : AffineSubspace ℝ Pt) : Finset Pt :=
  A.filter (fun x => x ∈ L)

noncomputable def LS (A : Finset Pt) : Finset (AffineSubspace ℝ Pt) :=
  ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])

lemma fiber_eq (A : Finset Pt) (x y : Pt) :
    ((A ×ˢ A).filter (fun pq : Pt × Pt => pq.1 ≠ pq.2)).filter
      (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y]) = (ML A (line[ℝ, x, y])).offDiag := by
  ext ⟨a, b⟩
  simp only [ML, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hne⟩, hl⟩
    refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩, hne⟩
    · rw [← hl]; exact left_mem_affineSpan_pair _ _ _
    · rw [← hl]; exact right_mem_affineSpan_pair _ _ _
  · rintro ⟨⟨ha, hal⟩, ⟨hb, hbl⟩, hne⟩
    exact ⟨⟨⟨ha, hb⟩, hne⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne hal hbl hne⟩

lemma third_iff (A : Finset Pt) {p q : Pt} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    (∃ z ∈ A, z ≠ p ∧ z ≠ q ∧ z ∈ line[ℝ, p, q]) ↔
      3 ≤ (A.filter (fun w => w ∈ line[ℝ, p, q])).card := by
  have hpM : p ∈ A.filter (fun w => w ∈ line[ℝ, p, q]) :=
    Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair _ _ _⟩
  have hqM : q ∈ A.filter (fun w => w ∈ line[ℝ, p, q]) :=
    Finset.mem_filter.mpr ⟨hq, right_mem_affineSpan_pair _ _ _⟩
  constructor
  · rintro ⟨z, hz, hzp, hzq, hzl⟩
    have hzM : z ∈ A.filter (fun w => w ∈ line[ℝ, p, q]) := Finset.mem_filter.mpr ⟨hz, hzl⟩
    calc 3 = ({p, q, z} : Finset Pt).card :=
          (Finset.card_eq_three.mpr ⟨p, q, z, hpq, hzp.symm, hzq.symm, rfl⟩).symm
      _ ≤ _ := Finset.card_le_card (by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption)
  · intro h3
    have hne : (((A.filter (fun w => w ∈ line[ℝ, p, q])).erase p).erase q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqM⟩),
        Finset.card_erase_of_mem hpM]
      omega
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hzq, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzp, hzM⟩ := Finset.mem_erase.mp hz'
    exact ⟨z, (Finset.mem_filter.mp hzM).1, hzp, hzq, (Finset.mem_filter.mp hzM).2⟩

lemma core (k : ℕ) (A : Finset Pt) (hA : Green69.AtMostOnLine k A)
    (hmel : 3 + ∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card), ((ML A L).card - 3) ≤
      ((LS A).filter (fun L => (ML A L).card = 2)).card) :
    Green69.numPairsWithThird A + 2 * ((LS A).filter (fun L => (ML A L).card = 2)).card =
        A.card * (A.card - 1) ∧
      (∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card), (ML A L).card * ((ML A L).card - 1)) ≤
        k * (k - 1) * (((LS A).filter (fun L => (ML A L).card = 2)).card - 3) ∧
      A.card * (A.card - 1) ≤ 6 * ((LS A).filter (fun L => (ML A L).card = 3)).card +
        (k * (k - 1) + 2) * ((LS A).filter (fun L => (ML A L).card = 2)).card ∧
      (k = 4 → 14 * ((LS A).filter (fun L => (ML A L).card = 4)).card +
        6 * ((LS A).filter (fun L => (ML A L).card = 3)).card + 6 ≤ A.card * (A.card - 1)) := by
  have hLs : ∀ L ∈ LS A, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = line[ℝ, x, y] := by
    intro L hL
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hAA, hne⟩ := Finset.mem_filter.mp hxy
    exact ⟨x, (Finset.mem_product.mp hAA).1, y, (Finset.mem_product.mp hAA).2, hne, rfl⟩
  have hm2 : ∀ L ∈ LS A, 2 ≤ (ML A L).card := by
    intro L hL
    obtain ⟨x, hx, y, hy, hne, rfl⟩ := hLs L hL
    exact Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, left_mem_affineSpan_pair _ _ _⟩,
      y, Finset.mem_filter.mpr ⟨hy, right_mem_affineSpan_pair _ _ _⟩, hne⟩
  have hmk : ∀ L ∈ LS A, (ML A L).card ≤ k := by
    intro L hL
    obtain ⟨x, hx, y, hy, hne, rfl⟩ := hLs L hL
    exact hA _ (Finset.filter_subset _ _) (col_sub (fun w hw => (Finset.mem_filter.mp hw).2))
  have hD : (A ×ˢ A).filter (fun pq : Pt × Pt => pq.1 ≠ pq.2) = A.offDiag := by
    ext ⟨a, b⟩
    simp [Finset.mem_offDiag, and_assoc]
  have hsum : A.card * (A.card - 1) = ∑ L ∈ LS A, (ML A L).card * ((ML A L).card - 1) := by
    rw [Nat.mul_sub_one, ← Finset.offDiag_card, ← hD,
      Finset.card_eq_sum_card_image (fun pq : Pt × Pt => line[ℝ, pq.1, pq.2])]
    refine Finset.sum_congr rfl fun L hL => ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hL
    show (((A ×ˢ A).filter (fun pq : Pt × Pt => pq.1 ≠ pq.2)).filter
      (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y])).card =
        (ML A (line[ℝ, x, y])).card * ((ML A (line[ℝ, x, y])).card - 1)
    rw [fiber_eq, Finset.offDiag_card, Nat.mul_sub_one]
  have hpairs : Green69.numPairsWithThird A = ∑ L ∈ LS A,
      if 3 ≤ (ML A L).card then (ML A L).card * ((ML A L).card - 1) else 0 := by
    rw [pairs_eq, Finset.card_eq_sum_card_fiberwise
      (f := fun pq : Pt × Pt => line[ℝ, pq.1, pq.2]) (t := LS A) ?_]
    · refine Finset.sum_congr rfl fun L hL => ?_
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hL
      show ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y])).card =
        if 3 ≤ (ML A (line[ℝ, x, y])).card then
          (ML A (line[ℝ, x, y])).card * ((ML A (line[ℝ, x, y])).card - 1) else 0
      by_cases h3 : 3 ≤ (ML A (line[ℝ, x, y])).card
      · rw [if_pos h3, Nat.mul_sub_one, ← Finset.offDiag_card, ← fiber_eq]
        congr 1
        ext pq
        simp only [S, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hAA, hne, -⟩, hl⟩
          exact ⟨⟨hAA, hne⟩, hl⟩
        · rintro ⟨⟨hAA, hne⟩, hl⟩
          refine ⟨⟨hAA, hne, (third_iff A (Finset.mem_product.mp hAA).1
            (Finset.mem_product.mp hAA).2 hne).mpr ?_⟩, hl⟩
          rw [hl]
          exact h3
      · rw [if_neg h3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro pq hpq hl
        obtain ⟨hAA, hne, third⟩ := Finset.mem_filter.mp hpq
        apply h3
        have := (third_iff A (Finset.mem_product.mp hAA).1 (Finset.mem_product.mp hAA).2 hne).mp
          third
        rw [hl] at this
        exact this
    · intro pq hpq
      obtain ⟨hAA, hne, -⟩ := Finset.mem_filter.mp hpq
      exact Finset.mem_image.mpr ⟨pq, Finset.mem_filter.mpr ⟨hAA, hne⟩, rfl⟩
  have ht2 : ((LS A).filter (fun L => (ML A L).card = 2)).card =
      ∑ L ∈ LS A, if (ML A L).card = 2 then 1 else 0 := Finset.card_filter _ _
  have ht3 : ((LS A).filter (fun L => (ML A L).card = 3)).card =
      ∑ L ∈ LS A, if (ML A L).card = 3 then 1 else 0 := Finset.card_filter _ _
  have ht4 : ((LS A).filter (fun L => (ML A L).card = 4)).card =
      ∑ L ∈ LS A, if (ML A L).card = 4 then 1 else 0 := Finset.card_filter _ _
  have hbig : ∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card),
      (ML A L).card * ((ML A L).card - 1) = ∑ L ∈ LS A,
        if 4 ≤ (ML A L).card then (ML A L).card * ((ML A L).card - 1) else 0 :=
    Finset.sum_filter _ _
  have hex : ∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card), ((ML A L).card - 3) =
      ∑ L ∈ LS A, if 4 ≤ (ML A L).card then (ML A L).card - 3 else 0 := Finset.sum_filter _ _
  have hii : (∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card),
      (ML A L).card * ((ML A L).card - 1)) ≤
        k * (k - 1) * (((LS A).filter (fun L => (ML A L).card = 2)).card - 3) := by
    calc _ ≤ ∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card),
          k * (k - 1) * ((ML A L).card - 3) := by
          refine Finset.sum_le_sum fun L hL => ?_
          obtain ⟨hL1, h4⟩ := Finset.mem_filter.mp hL
          have hk' := hmk L hL1
          calc (ML A L).card * ((ML A L).card - 1) ≤ k * (k - 1) :=
                Nat.mul_le_mul hk' (by omega)
            _ = k * (k - 1) * 1 := (mul_one _).symm
            _ ≤ k * (k - 1) * ((ML A L).card - 3) := Nat.mul_le_mul_left _ (by omega)
      _ = k * (k - 1) * ∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card),
          ((ML A L).card - 3) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hdec : A.card * (A.card - 1) = 2 * ((LS A).filter (fun L => (ML A L).card = 2)).card +
      6 * ((LS A).filter (fun L => (ML A L).card = 3)).card +
      ∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card), (ML A L).card * ((ML A L).card - 1) := by
    rw [hsum, ht2, ht3, hbig, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hc := hm2 L hL
    generalize (ML A L).card = c at hc ⊢
    rcases (show c = 2 ∨ c = 3 ∨ 4 ≤ c by omega) with h | h | h
    · subst h; norm_num
    · subst h; norm_num
    · simp [h, show c ≠ 2 by omega, show c ≠ 3 by omega]
  refine ⟨?_, hii, ?_, ?_⟩
  · rw [hpairs, ht2, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hc := hm2 L hL
    generalize (ML A L).card = c at hc ⊢
    rcases (show c = 2 ∨ 3 ≤ c by omega) with h | h
    · subst h; norm_num
    · simp [h, show c ≠ 2 by omega]
  · have h1 : k * (k - 1) * (((LS A).filter (fun L => (ML A L).card = 2)).card - 3) ≤
        k * (k - 1) * ((LS A).filter (fun L => (ML A L).card = 2)).card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (k * (k - 1) + 2) * ((LS A).filter (fun L => (ML A L).card = 2)).card =
        k * (k - 1) * ((LS A).filter (fun L => (ML A L).card = 2)).card +
          2 * ((LS A).filter (fun L => (ML A L).card = 2)).card := by ring
    rw [hdec, h2]
    omega
  · rintro rfl
    have hdec4 : A.card * (A.card - 1) = 2 * ((LS A).filter (fun L => (ML A L).card = 2)).card +
        6 * ((LS A).filter (fun L => (ML A L).card = 3)).card +
        12 * ((LS A).filter (fun L => (ML A L).card = 4)).card := by
      rw [hsum, ht2, ht3, ht4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun L hL => ?_
      have hc := hm2 L hL
      have hc4 := hmk L hL
      generalize (ML A L).card = c at hc hc4 ⊢
      rcases (show c = 2 ∨ c = 3 ∨ c = 4 by omega) with h | h | h <;> subst h <;> norm_num
    have hex4 : ∑ L ∈ (LS A).filter (fun L => 4 ≤ (ML A L).card), ((ML A L).card - 3) =
        ((LS A).filter (fun L => (ML A L).card = 4)).card := by
      rw [hex, ht4]
      refine Finset.sum_congr rfl fun L hL => ?_
      have hc := hm2 L hL
      have hc4 := hmk L hL
      generalize (ML A L).card = c at hc hc4 ⊢
      rcases (show c = 2 ∨ c = 3 ∨ c = 4 by omega) with h | h | h <;> subst h <;> norm_num
    rw [hex4] at hmel
    omega

theorem main : OMA.R_Green69_green_69_R4.H2 := by
  intro k _ A hA
  exact fun hmel => core k A hA hmel
end OMA.P_Green69_green_69_R4_H2

theorem OMA.solution : OMA.R_Green69_green_69_R4.H2 :=
  OMA.P_Green69_green_69_R4_H2.main
