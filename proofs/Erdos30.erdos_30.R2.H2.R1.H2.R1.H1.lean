import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H2_R1
import Mathlib

/-!
# Erdős 30: span and shifted-interval bounds for a finite Sidon set

Take `x = min A` and `y = max A`.

* Span: in a Sidon set two distinct ordered pairs have distinct differences. The `k (k - 1)`
  ordered pairs of distinct elements therefore give `k (k - 1)` distinct nonzero integers in
  `[-(y - x), y - x]`, so `k (k - 1) ≤ 2 (y - x)`.
* Shift: `a ↦ a - x + 1` maps `A` injectively into `[1, y - x + 1]` and keeps it Sidon, so
  `|A| ≤ h (y - x + 1)`.
-/

namespace OMA.Erdos30R2H2R1H2R1H1

/-- The span bound: `k (k - 1) ≤ 2 (y - x)` for a Sidon set inside `[x, y]`. -/
lemma card_mul_le (A : Finset ℕ) (hS : IsSidon (A : Set ℕ)) (x y : ℕ)
    (hx : ∀ a ∈ A, x ≤ a) (hy : ∀ a ∈ A, a ≤ y) :
    A.card * (A.card - 1) ≤ 2 * (y - x) := by
  classical
  rcases A.eq_empty_or_nonempty with h0 | ⟨a0, ha0⟩
  · simp [h0]
  have hxy : x ≤ y := (hx a0 ha0).trans (hy a0 ha0)
  have hcard : ((Finset.Icc (-((y - x : ℕ) : ℤ)) ((y - x : ℕ) : ℤ)).erase 0).card =
      2 * (y - x) := by
    rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
    omega
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => ((p.1 : ℤ) - p.2)) (A.offDiag : Set (ℕ × ℕ))
      (((Finset.Icc (-((y - x : ℕ) : ℤ)) ((y - x : ℕ) : ℤ)).erase 0 : Finset ℤ) : Set ℤ) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_offDiag] at hp
    obtain ⟨h1, h2, hne⟩ := hp
    have a1 := hx _ h1
    have a2 := hx _ h2
    have b1 := hy _ h1
    have b2 := hy _ h2
    have hne' : p.1 ≠ p.2 := hne
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ((p.1 : ℤ) - p.2)) (A.offDiag : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    rw [Finset.mem_coe, Finset.mem_offDiag] at hab hcd
    simp only at heq hab hcd
    have hsum : a + d = c + b := by omega
    rcases hS a (Finset.mem_coe.2 hab.1) c (Finset.mem_coe.2 hcd.1) d (Finset.mem_coe.2 hcd.2.1)
      b (Finset.mem_coe.2 hab.2.1) hsum with h | h
    · rw [h.1, h.2]
    · exact absurd h.1 hab.2.2
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.offDiag_card, hcard] at hle
  rw [Nat.mul_sub_one]
  exact hle

/-- The shift bound: a Sidon set inside `[x, y]` has at most `h (y - x + 1)` elements. -/
lemma card_le_h (A : Finset ℕ) (hS : IsSidon (A : Set ℕ)) (x y : ℕ)
    (hx : ∀ a ∈ A, x ≤ a) (hy : ∀ a ∈ A, a ≤ y) :
    A.card ≤ Erdos30.h (y - x + 1) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = A.image (fun a => a - x + 1) := ⟨_, rfl⟩
  have hinj : Set.InjOn (fun a => a - x + 1) (A : Set ℕ) := by
    intro a ha b hb h
    rw [Finset.mem_coe] at ha hb
    have h1 := hx a ha
    have h2 := hx b hb
    simp only at h
    omega
  have hcardB : B.card = A.card := by
    rw [hB]
    exact Finset.card_image_of_injOn hinj
  have hsub : B ⊆ Finset.Icc 1 (y - x + 1) := by
    intro b hb
    rw [hB, Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    have h1 := hx a ha
    have h2 := hy a ha
    rw [Finset.mem_Icc]
    omega
  have hSB : IsSidon (B : Set ℕ) := by
    unfold IsSidon
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    rw [hB, Finset.coe_image] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a₁, ha₁, rfl⟩ := hi₁
    obtain ⟨b₁, hb₁, rfl⟩ := hj₁
    obtain ⟨a₂, ha₂, rfl⟩ := hi₂
    obtain ⟨b₂, hb₂, rfl⟩ := hj₂
    have e1 := hx a₁ ha₁
    have e2 := hx b₁ hb₁
    have e3 := hx a₂ ha₂
    have e4 := hx b₂ hb₂
    simp only at hsum ⊢
    have hs : a₁ + a₂ = b₁ + b₂ := by omega
    rcases hS a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hs with h | h
    · left
      exact ⟨by rw [h.1], by rw [h.2]⟩
    · right
      exact ⟨by rw [h.1], by rw [h.2]⟩
  rw [← hcardB]
  show B.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (y - x + 1))
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hSB⟩)

end OMA.Erdos30R2H2R1H2R1H1

open OMA.Erdos30R2H2R1H2R1H1 in
theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1.H1 := by
  intro A hS hA
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨A.min' hne, A.min'_mem hne, A.max' hne, A.max'_mem hne,
    A.min'_le _ (A.max'_mem hne), ?_, ?_⟩
  · exact card_mul_le A hS _ _ (fun a ha => A.min'_le a ha) (fun a ha => A.le_max' a ha)
  · exact card_le_h A hS _ _ (fun a ha => A.min'_le a ha) (fun a ha => A.le_max' a ha)
