import OMAStatements.S_mo_279790
import Mathlib

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem OMA.key_279790 (k L : Type) [Field k] [Field L] [Algebra k L] (K : IntermediateField k L)
    (t : K) (ht : Transcendental k t) :
    (Algebra.trdeg k K = 1 ↔
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K) := by
  have hind : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.2 ht
  constructor
  · intro h1
    have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
      hind.isTranscendenceBasis_of_trdeg_le (by rw [h1]; exact Cardinal.one_lt_aleph0)
        (by rw [h1]; simp)
    exact hb.isAlgebraic_field
  · intro halg
    have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range fun _ : Unit => t))
        (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K
    have hb := hind.isTranscendenceBasis_iff_isAlgebraic.2 h2
    rw [← hb.cardinalMk_eq_trdeg]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  refine ⟨⟨fun h => ?_, fun ⟨t, ht, halg⟩ => (OMA.key_279790 k L K t ht).2 halg⟩,
    fun h t ht => (OMA.key_279790 k L K t ht).1 h⟩
  have h3 : Algebra.Transcendental k K := (trdeg_ne_zero_iff).1 (by rw [h]; exact one_ne_zero)
  obtain ⟨t, ht⟩ := Algebra.transcendental_def.1 h3
  exact ⟨t, ht, (OMA.key_279790 k L K t ht).1 h⟩
