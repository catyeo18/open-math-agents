import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3
import Mathlib

namespace OMAAux936

lemma aux (c : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (h : ∀ p ∈ s, p ^ 2 ∣ c) :
    ∏ p ∈ s, p ^ 2 ∣ c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q hq
      have hqa : q ≠ a := fun e => ha (e ▸ hq)
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs a (Finset.mem_insert_self _ _))
        (hs q (Finset.mem_insert_of_mem hq))).mpr hqa.symm)
    · exact h a (Finset.mem_insert_self _ _)
    · exact ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)) (fun p hp => h p (Finset.mem_insert_of_mem hp))

end OMAAux936

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3.H2 := by
  intro c hc hpow
  rw [← Finset.prod_pow]
  exact OMAAux936.aux c _ (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p hp => hpow p hp)
