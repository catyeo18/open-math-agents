import OMAStatements.S_mo_85826
import Mathlib

namespace OMA_mo_85826_proof

private def bipGraph (n : ℕ) [NeZero n] (d : Fin (n + 1)) :
    SimpleGraph (Sum (ZMod n) (ZMod n)) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inr b => (b - a).val < d.val
    | Sum.inr b, Sum.inl a => (b - a).val < d.val
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨by
    intro u
    cases u <;> exact id⟩

private lemma degreeOf_bipGraph (n : ℕ) [NeZero n] (d : Fin (n + 1))
    (v : Sum (ZMod n) (ZMod n)) :
    OMA.S_mo_85826.degreeOf (bipGraph n d) v = d.val := by
  unfold OMA.S_mo_85826.degreeOf
  cases v with
  | inl a =>
    let e : (bipGraph n d).neighborSet (Sum.inl a) ≃ Fin d.val :=
      { toFun := fun u =>
          match hu : u.1, u.2 with
          | Sum.inr b, h => ⟨(b - a).val, by simpa [bipGraph, hu] using h⟩
          | Sum.inl _, h => False.elim (by simp [bipGraph] at h)
        invFun := fun k =>
          ⟨Sum.inr (a + (k.val : ZMod n)), by
            change ((a + (k.val : ZMod n)) - a).val < d.val
            rw [add_sub_cancel_left]
            have hkn : k.val < n := lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp d.isLt)
            rw [ZMod.val_natCast_of_lt hkn]
            exact k.isLt⟩
        left_inv := fun u => by
          rcases u with ⟨u, hu⟩
          cases u with
          | inl x => exact False.elim (by simp [bipGraph] at hu)
          | inr b =>
            apply Subtype.ext
            simp only [Sum.inr.injEq]
            rw [ZMod.natCast_zmod_val, add_sub_cancel]
        right_inv := fun k => by
          apply Fin.ext
          simp only [add_sub_cancel_left]
          have hkn : k.val < n := lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp d.isLt)
          exact ZMod.val_natCast_of_lt hkn }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  | inr b =>
    let e : (bipGraph n d).neighborSet (Sum.inr b) ≃ Fin d.val :=
      { toFun := fun u =>
          match hu : u.1, u.2 with
          | Sum.inl a, h => ⟨(b - a).val, by simpa [bipGraph, hu] using h⟩
          | Sum.inr _, h => False.elim (by simp [bipGraph] at h)
        invFun := fun k =>
          ⟨Sum.inl (b - (k.val : ZMod n)), by
            change (b - (b - (k.val : ZMod n))).val < d.val
            rw [sub_sub_cancel]
            have hkn : k.val < n := lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp d.isLt)
            rw [ZMod.val_natCast_of_lt hkn]
            exact k.isLt⟩
        left_inv := fun u => by
          rcases u with ⟨u, hu⟩
          cases u with
          | inr x => exact False.elim (by simp [bipGraph] at hu)
          | inl a =>
            apply Subtype.ext
            simp only [Sum.inl.injEq]
            rw [ZMod.natCast_zmod_val, sub_sub_cancel]
        right_inv := fun k => by
          apply Fin.ext
          simp only [sub_sub_cancel]
          have hkn : k.val < n := lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp d.isLt)
          exact ZMod.val_natCast_of_lt hkn }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end OMA_mo_85826_proof

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  intro n _ p
  refine ⟨p.map (OMA_mo_85826_proof.bipGraph n), ?_⟩
  intro v
  rw [PMF.map_comp]
  congr 1
  funext d
  exact OMA_mo_85826_proof.degreeOf_bipGraph n d v
