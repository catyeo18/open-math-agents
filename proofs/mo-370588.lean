import OMAStatements.S_mo_370588
import Mathlib

open OMA.S_mo_370588 in
theorem OMA.braided_value (s : Bool) (c : ℤ) (t : Triple) :
    braided s (value (c, t)) = value (if s then braid₂ (c, t) else braid₁ (c, t)) := by
  unfold value braided
  rw [map_smul, Module.Basis.constr_basis]
  cases s <;> simp [value, braid₁, braid₂, smul_smul, Int.cast_mul]

open OMA.S_mo_370588 in
theorem OMA.braidWord_value (w : List Bool) (p : Term) :
    braidWord w (value p) = value (word w p) := by
  induction w with
  | nil => simp [braidWord, word]
  | cons s ss ih =>
    simp only [braidWord, LinearMap.comp_apply, ih]
    rw [show word ss p = ((word ss p).1, (word ss p).2) from rfl, OMA.braided_value]
    rfl

open OMA.S_mo_370588 in
theorem OMA.words_eq : lifts.map (fun w => word w (1, witness)) =
    [(1,(0,2,1)), (1,(1,0,1)), (-1,(0,0,2)), (1,(0,0,2)), (1,(1,2,0)), (1,(0,1,0))] := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_370588.main := by
  open OMA.S_mo_370588 in
  refine ⟨⟨witness, by decide⟩, ?_, by decide⟩
  have h1 : ∀ w, braidWord w (tensorBasis witness) = value (word w (1, witness)) := by
    intro w
    rw [← OMA.braidWord_value]
    simp [value]
  simp only [h1]
  have h2 : lifts.map (fun w => value (word w (1, witness))) =
      (lifts.map (fun w => word w (1, witness))).map value := by
    simp [List.map_map, Function.comp_def]
  rw [h2, OMA.words_eq]
  simp [value, chains]
  module
