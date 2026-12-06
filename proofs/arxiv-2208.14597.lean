import OMAStatements.S_arxiv_2208_14597
import Mathlib

namespace OMA.P_arxiv_2208_14597
open Dynamics Set Uniformity ExpGrowth

theorem fixed_le {X : Type*} [UniformSpace X] (T : X → X) (F : Set X) (hF : TotallyBounded F)
    (hfix : ∀ x ∈ F, T x = x) : coverEntropy T F ≤ 0 := by
  unfold coverEntropy
  refine iSup₂_le fun U hU => ?_
  obtain ⟨t, htF, htfin, hcov⟩ := totallyBounded_iff_subset.1 hF U hU
  have hdc : ∀ n, IsDynCoverOf T F U n (htfin.toFinset : Set X) := by
    intro n x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    refine ⟨y, by simpa using hy, ?_⟩
    show (x, y) ∈ dynEntourage T U n
    rw [mem_dynEntourage]
    intro k _
    rw [Function.iterate_fixed (hfix x hx), Function.iterate_fixed (hfix y (htF hy))]
    exact hxy
  have hle : ∀ n, ((coverMincard T F U n : ℕ∞) : ENNReal) ≤ ((max htfin.toFinset.card 1 : ℕ) : ENNReal) := by
    intro n
    have h1 := (hdc n).coverMincard_le_card
    have h2 : ((coverMincard T F U n : ℕ∞) : ENNReal) ≤ ((htfin.toFinset.card : ℕ∞) : ENNReal) :=
      ENat.toENNReal_mono h1
    refine h2.trans ?_
    simp only [ENat.toENNReal_coe]
    exact_mod_cast le_max_left _ _
  unfold coverEntropyEntourage
  calc expGrowthSup (fun n : ℕ => ((coverMincard T F U n : ℕ∞) : ENNReal))
      ≤ expGrowthSup (fun _ : ℕ => ((max htfin.toFinset.card 1 : ℕ) : ENNReal)) :=
        expGrowthSup_monotone hle
    _ = 0 := expGrowthSup_const (by simp) (by simp)

end OMA.P_arxiv_2208_14597

open OMA.P_arxiv_2208_14597 Dynamics Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597.main := by
  intro X _ T K hKc hKne hfix hK
  rw [coverEntropy_restrict hK]
  apply le_antisymm
  · exact le_iSup_of_le (⟨K, hKc⟩ : {K : Set X // IsCompact K}) le_rfl
  · refine iSup_le fun L => ?_
    calc coverEntropy T L.1 ≤ coverEntropy T (K ∪ (L.1 \ K)) :=
          coverEntropy_monotone T (fun x hx => by
            by_cases h : x ∈ K
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
      _ = max (coverEntropy T K) (coverEntropy T (L.1 \ K)) := coverEntropy_union
      _ ≤ coverEntropy T K := by
          apply max_le le_rfl
          exact (fixed_le T _ (L.2.totallyBounded.subset sdiff_subset)
            (fun x hx => hfix x hx.2)).trans (coverEntropy_nonneg T hKne)
