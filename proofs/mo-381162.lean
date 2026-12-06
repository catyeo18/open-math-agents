import OMAStatements.S_mo_381162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381162.main := by
  refine ⟨?_, ?_⟩
  · intro L _ _ M _ reals hinj
    by_contra h
    push_neg at h
    choose f hf using h
    have finj : Function.Injective f := by
      intro r s hrs
      have h1 := hf r
      have h2 := hf s
      unfold OMA.S_mo_381162.DefinesElement at h1 h2
      have hs : (f s).Realize (fun _ => reals s) := (h2 (reals s)).2 rfl
      rw [← hrs] at hs
      exact hinj (((h1 (reals s)).1 hs).symm)
    have : Countable ℝ := finj.countable
    exact Cardinal.not_countable_real (Set.countable_univ)
  · intro M _ reals hinj
    have : Countable ℝ := hinj.countable
    exact Cardinal.not_countable_real (Set.countable_univ)
