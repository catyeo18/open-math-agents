import OMAStatements.S_mo_235835
import Mathlib

namespace OMA.P235835
open OMA.S_mo_235835

lemma mem_iff_nil (G : Type) [Group G] (n : ℕ) (hn : 1 ≤ n) (x : MonoidAlgebra ℚ G ⧸ augIdeal G ^ n) :
    x ∈ (augIdeal G).map (Ideal.Quotient.mk (augIdeal G ^ n)) ↔
      IsNilpotent x := by
  have hprime : (augIdeal G).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (Ideal.Quotient.mk (augIdeal G ^ n)) ≤ augIdeal G := by
    rw [Ideal.mk_ker]
    exact Ideal.pow_le_self (by omega)
  have hP : ((augIdeal G).map (Ideal.Quotient.mk (augIdeal G ^ n))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle
  constructor
  · intro hx
    refine ⟨n, ?_⟩
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hy n
  · intro hx
    obtain ⟨k, hk⟩ := hx
    exact hP.mem_of_pow_mem k (by rw [hk]; exact Ideal.zero_mem _)

end OMA.P235835

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ 0) :=
      Ideal.Quotient.subsingleton_iff.2 (by simp)
    rw [Subsingleton.elim (f x) 0, Subsingleton.elim x 0]
  · rw [OMA.P235835.mem_iff_nil G n hn, OMA.P235835.mem_iff_nil G n hn]
    exact ⟨fun h => by simpa using h.map f.symm, fun h => h.map f⟩
