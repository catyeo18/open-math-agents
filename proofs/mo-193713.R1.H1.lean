import OMAReductions.R_mo_193713_R1
import Mathlib

/-!
# Proof of MathOverflow 193713 reduction step R1.H1

For every regular bipartite table `A ∈ tables n d` (row and column degrees equal to `d`),
we evaluate `switchObs (A i) (A k) (fun a => if a = j then 1 else 0)` explicitly as
`(if j ∈ A i then 1 else 0) - (if j ∈ A k then 1 else 0)`, and sum over `i, k` to
obtain `scaledDrift A x j = 2 * n * centered d A x j`.
-/

namespace OMA.Mo193713R1H1

open OMA.S_mo_193713

private lemma switchObs_indicator {n : ℕ} (S T : Finset (Fin n)) (j : Fin n)
    (hcard : S.card = T.card) :
    switchObs S T (fun a => if a = j then 1 else 0) =
      (if j ∈ S then (1 : ℝ) else 0) - (if j ∈ T then 1 else 0) := by
  have hdiff : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  by_cases h0 : (S \ T).card = 0
  · have hST : S \ T = ∅ := Finset.card_eq_zero.mp h0
    have hTS : T \ S = ∅ := Finset.card_eq_zero.mp (hdiff.symm.trans h0)
    have heq : S = T :=
      le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hST)
        (Finset.sdiff_eq_empty_iff_subset.mp hTS)
    subst heq
    simp [switchObs]
  · have hpos : ((S \ T).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    unfold switchObs
    have hsum : (∑ a ∈ S \ T, ∑ b ∈ T \ S,
        ((if a = j then (1 : ℝ) else 0) - (if b = j then 1 else 0))) =
        ((S \ T).card : ℝ) *
          ((if j ∈ S \ T then (1 : ℝ) else 0) - (if j ∈ T \ S then 1 else 0)) := by
      have h1 : ∀ a : Fin n, (∑ b ∈ T \ S,
          ((if a = j then (1 : ℝ) else 0) - (if b = j then 1 else 0))) =
          ((T \ S).card : ℝ) * (if a = j then (1 : ℝ) else 0) -
            (if j ∈ T \ S then (1 : ℝ) else 0) := by
        intro a
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq', hdiff]
      split_ifs <;> ring
    rw [hsum, mul_div_cancel_left₀ _ hpos]
    by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [hjS, hjT]

end OMA.Mo193713R1H1

theorem OMA.solution : OMA.R_mo_193713_R1.H1 := by
  intro n d hn A hA x j
  obtain ⟨hrow, hcol⟩ := (Finset.mem_filter.mp hA).2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcol_sum : (∑ k : Fin n, (if j ∈ A k then (1 : ℝ) else 0)) = (d : ℝ) := by
    rw [Finset.sum_boole]
    exact_mod_cast hcol j
  unfold OMA.S_mo_193713.scaledDrift OMA.S_mo_193713.centered
  have hsw : ∀ i k : Fin n,
      OMA.S_mo_193713.switchObs (A i) (A k) (fun a => if a = j then 1 else 0) =
        (if j ∈ A i then (1 : ℝ) else 0) - (if j ∈ A k then 1 else 0) :=
    fun i k => OMA.Mo193713R1H1.switchObs_indicator (A i) (A k) j ((hrow i).trans (hrow k).symm)
  simp_rw [hsw, Finset.sum_sub_distrib]
  have hs1 : (∑ i : Fin n, ∑ k : Fin n,
      if i = x then (if j ∈ A i then (1 : ℝ) else 0) - (if j ∈ A k then 1 else 0) else 0) =
      (n : ℝ) * (if j ∈ A x then (1 : ℝ) else 0) - (d : ℝ) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hcol_sum]
  have hs2 : (∑ i : Fin n, ∑ k : Fin n,
      if k = x then (if j ∈ A i then (1 : ℝ) else 0) - (if j ∈ A k then 1 else 0) else 0) =
      (d : ℝ) - (n : ℝ) * (if j ∈ A x then (1 : ℝ) else 0) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hcol_sum]
  rw [hs1, hs2]
  field_simp [hn0]
  ring
