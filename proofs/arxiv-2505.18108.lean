import OMAStatements.S_arxiv_2505_18108
import Mathlib

namespace OMA.P_arxiv_2505_18108

open OMA.S_arxiv_2505_18108

theorem adoIdeal_mono {R : Type} [CommRing R] {N : ℕ}
    (relations : ℕ → Ideal R) (d : Rˣ) (p q : ℕ → Polynomial ℤ)
    (hpq : ∀ m, q m ∣ p m) :
    adoIdeal (N := N) relations d p ≤ adoIdeal (N := N) relations d q := by
  unfold adoIdeal
  refine iInf_mono fun m => sup_le_sup_left ?_ _
  rw [Ideal.span_singleton_le_span_singleton]
  obtain ⟨r, hr⟩ := hpq m.val
  refine ⟨Polynomial.eval₂ (Int.castRingHom R) (d : R) r, ?_⟩
  rw [hr, Polynomial.eval₂_mul]

theorem solution_main : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c
  refine ⟨adoIdeal_mono _ _ _ _ fun m => Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * m) ℤ,
    Ideal.Quotient.factor_surjective _⟩

end OMA.P_arxiv_2505_18108

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main :=
  OMA.P_arxiv_2505_18108.solution_main
