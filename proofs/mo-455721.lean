import OMAStatements.S_mo_455721
import Mathlib

/-!
Direct computation: the inverses of (1,0) and (0,1) are (-1,0) and (0,-1), the products with
the inverses are (0,0), and the ball of radius one consists of five distinct pairs.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have him : OMA.S_mo_455721.generators.image OMA.S_mo_455721.inverse = {(-1, 0), (0, -1)} := by
    simp [OMA.S_mo_455721.generators, OMA.S_mo_455721.inverse]
  have hcard : OMA.S_mo_455721.ballOne.card = 5 := by
    rw [OMA.S_mo_455721.ballOne, him, OMA.S_mo_455721.generators]
    decide
  refine ⟨?_, hcard, ?_⟩
  · intro s hs
    simp only [OMA.S_mo_455721.generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num [OMA.S_mo_455721.mul, OMA.S_mo_455721.inverse]
  · rw [hcard]
    norm_num
