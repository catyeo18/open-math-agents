import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1

/-!
Bridge: if for all large `k` no exceptional `C(n, k)` in the cubic window `(n + 1 - k)^3 ≤ k!`
has three `k`-smooth terms `n - i₁, n - i₂, n - i₃` (`i₁ < i₂ < i₃ < k`), then only finitely many
`k` carry an exceptional `C(n, k)` of deficiency above `2`. Such a `C(n, k)` lies in the window
by `pow_deficiency_le`, and deficiency above `2` gives three distinct smooth indices, which we
sort; so every such `k` is below the threshold `K`.
-/

namespace OMABridge1093H1

open Erdos1093 Finset Nat

lemma no_three {k : ℕ} (P : ℕ → Prop)
    (h : ∀ i₁ i₂ i₃ : ℕ, i₁ < i₂ → i₂ < i₃ → i₃ < k → ¬ (P i₁ ∧ P i₂ ∧ P i₃))
    {a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (pa : P a) (pb : P b) (pc : P c) : False := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact h a b c h1 h3 hc ⟨pa, pb, pc⟩
  · exact h a c b h2 h3 hb ⟨pa, pc, pb⟩
  · omega
  · exact h c a b h2 h1 hb ⟨pc, pa, pb⟩
  · exact h b a c h1 h2 hc ⟨pb, pa, pc⟩
  · omega
  · exact h b c a h3 h2 ha ⟨pb, pc, pa⟩
  · exact h c b a h3 h1 ha ⟨pc, pb, pa⟩

end OMABridge1093H1

open Erdos1093 Finset Nat in
theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  refine (Set.finite_lt_nat K).subset ?_
  rintro k ⟨n, hn, hd, hC⟩
  show k < K
  by_contra hlt
  have hKk : K ≤ k := by omega
  have h3 : (n + 1 - k) ^ 3 ≤ k ! :=
    (Nat.pow_le_pow_right (by omega) hd).trans
      (OMA.R_Erdos1093_erdos_1093_parts_ii_R1.pow_deficiency_le hn hC)
  have hT := hK k hKk n hn h3 hC
  unfold deficiency at hd
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hd
  rw [Finset.mem_filter, Finset.mem_range] at ha hb hc
  let P : ℕ → Prop := fun i => ∀ p : ℕ, p.Prime → p ∣ n - i → p ≤ k
  have hP : ∀ i, n - i ∈ smoothNumbers (k + 1) → P i := by
    intro i hi p hp hpd
    have := (mem_smoothNumbers'.1 hi) p hp hpd
    omega
  exact OMABridge1093H1.no_three P hT ha.1 hb.1 hc.1 hab hac hbc (hP a ha.2) (hP b hb.2)
    (hP c hc.2)
