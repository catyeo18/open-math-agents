import OMAStatements.S_mo_71560
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro hmain
  let G := Equiv.Perm (Fin 3)
  let left : G →* Equiv.Perm G := MulAction.toPermHom G G
  let right : Gᵐᵒᵖ →* Equiv.Perm G := MulAction.toPermHom Gᵐᵒᵖ G
  have hl : ∀ g p : G, left g p = g * p := fun g p => rfl
  have hr : ∀ h p : G, right (MulOpposite.op h) p = p * h := fun h p => rfl
  let e : OMA.S_mo_71560.associatedTangent right ≃ OMA.S_mo_71560.PointTangent :=
    { toFun := fun _ => default
      invFun := fun _ => Quot.mk _ ((1 : G), default)
      left_inv := by
        intro x
        induction x using Quot.ind with
        | mk a =>
          apply Quot.sound
          exact ⟨a.1, by rw [hr, one_mul], Subsingleton.elim _ _⟩
      right_inv := fun _ => Subsingleton.elim _ _ }
  let s : OMA.S_mo_71560.EquivariantPointStructure G G G :=
    { left := left
      right := right
      torsor := by
        refine ⟨⟨1⟩, fun p q => ⟨p⁻¹ * q, ?_, ?_⟩⟩
        · show right (MulOpposite.op (p⁻¹ * q)) p = q
          rw [hr, mul_inv_cancel_left]
        · intro y hy
          simp only [hr] at hy
          rw [← hy, inv_mul_cancel_left]
      commutes := by
        intro g h p
        simp only [hl, hr, mul_assoc]
      tangentIso := e
      tangentEquivariant := fun _ _ _ => Subsingleton.elim _ _ }
  obtain ⟨ρ, hρ⟩ := hmain G G G s
  have h1 := hρ (Equiv.swap 0 1) 1
  have h2 := hρ (Equiv.swap 0 1) (Equiv.swap 1 2)
  change (Equiv.swap 0 1 : G) * 1 = 1 * (ρ (Equiv.swap 0 1) : G) at h1
  change (Equiv.swap 0 1 : G) * Equiv.swap 1 2 = Equiv.swap 1 2 * (ρ (Equiv.swap 0 1) : G) at h2
  rw [mul_one, one_mul] at h1
  rw [← h1] at h2
  revert h2
  decide
