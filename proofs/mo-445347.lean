import OMAStatements.S_mo_445347
import Mathlib

/-!
A face is a class of darts under `a ∼ next (rev a)`. Given a colouring of the faces, let a dart be
outgoing when its face has colour `true`; the darts `rev d` and `next d` lie in the same face,
because `next d = next (rev (rev d))`. Conversely an orientation changing under `rev` and under
`next` is constant on faces, since `next (rev a)` is changed twice, so it descends to a colouring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445347.main := by
  intro D rev next hrev
  constructor
  · rintro ⟨color, hc⟩
    refine ⟨fun d => color (Quot.mk _ d), fun d => hc d, fun d => ?_⟩
    have h1 : Quot.mk (fun a b : D => b = next (rev a)) (rev d) = Quot.mk _ (next d) := by
      apply Quot.sound
      show next d = next (rev (rev d))
      rw [hrev]
    show color (Quot.mk _ (next d)) = !(color (Quot.mk _ d))
    rw [← h1]
    exact hc d
  · rintro ⟨outgoing, h1, h2⟩
    refine ⟨Quot.lift outgoing (fun a b hab => ?_), fun d => h1 d⟩
    have hab' : b = next (rev a) := hab
    rw [hab', h2, h1, Bool.not_not]
