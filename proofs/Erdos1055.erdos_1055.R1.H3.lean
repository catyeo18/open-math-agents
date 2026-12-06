import OMAReductions.R_Erdos1055_erdos_1055_R1
import Mathlib

/-! A nonempty set of naturals in which every element has a larger element is infinite. -/

namespace Erdos1055Step

lemma inf_of_step (S : Set ℕ) (h0 : S.Nonempty) (hs : ∀ n ∈ S, ∃ m ∈ S, n < m) :
    S.Infinite := by
  intro hfin
  obtain ⟨m, hm, hlt⟩ := hs _ (Nat.sSup_mem h0 hfin.bddAbove)
  exact absurd (le_csSup hfin.bddAbove hm) (not_le.mpr hlt)

end Erdos1055Step

theorem OMA.solution : OMA.R_Erdos1055_erdos_1055_R1.H3 := by
  intro h0 hs r
  obtain ⟨p, hp⟩ := h0 r
  exact Erdos1055Step.inf_of_step _ ⟨p, hp⟩ (fun k hk => by
    obtain ⟨m, h1, h2, h3⟩ := hs r k hk
    exact ⟨m, ⟨h2, h3⟩, h1⟩)
