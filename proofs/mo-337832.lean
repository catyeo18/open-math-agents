import OMAStatements.S_mo_337832
import Mathlib

namespace OMA.Aux337832

theorem lemA {R : Type} [Ring R] (I : TwoSidedIdeal R) (a b c : R)
    (h1 : a * b - 1 ∈ I) (h2 : b * a - 1 ∈ I) :
    a * (b + (1 - b * a) * c) - 1 ∈ I ∧ (b + (1 - b * a) * c) * a - 1 ∈ I := by
  constructor
  · have e : a * (b + (1 - b * a) * c) - 1 = (a * b - 1) - a * ((b * a - 1) * c) := by
      noncomm_ring
    rw [e]
    exact I.sub_mem h1 (I.mul_mem_left _ _ (I.mul_mem_right _ _ h2))
  · have e : (b + (1 - b * a) * c) * a - 1 = -((b * a - 1) * (c * a - 1)) := by
      noncomm_ring
    rw [e]
    exact I.neg_mem (I.mul_mem_right _ _ h2)

theorem lemB {R : Type} [Ring R] (I : TwoSidedIdeal R) (a b c : R)
    (h3 : a * c - 1 ∈ I) (h4 : c * a - 1 ∈ I) :
    a * (b + (1 - b * a) * c) - 1 ∈ I ∧ (b + (1 - b * a) * c) * a - 1 ∈ I := by
  constructor
  · have e : a * (b + (1 - b * a) * c) - 1 = (a * c - 1) - (a * b) * (a * c - 1) := by
      noncomm_ring
    rw [e]
    exact I.sub_mem h3 (I.mul_mem_left _ _ h3)
  · have e : (b + (1 - b * a) * c) * a - 1 = -((b * a - 1) * (c * a - 1)) := by
      noncomm_ring
    rw [e]
    exact I.neg_mem (I.mul_mem_left _ _ h4)

theorem fin {R : Type} [Ring R] {S : Type} (J : S → TwoSidedIdeal R) (a : R)
    (h : ∀ k, ∃ b : R, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) (s : Finset S) :
    ∃ b : R, ∀ k ∈ s, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert k0 s hk0 ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc1, hc2⟩ := h k0
    refine ⟨b + (1 - b * a) * c, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact lemB (J k) a b c hc1 hc2
    · exact lemA (J k) a b c (hb k hk').1 (hb k hk').2

end OMA.Aux337832

theorem OMA.solution : type_of% @OMA.S_mo_337832.main := by
  intro R _ S _ J a
  unfold OMA.S_mo_337832.InvModInter
  constructor
  · rintro ⟨b, hb⟩ k
    exact ⟨b, hb k⟩
  · intro h
    haveI := Fintype.ofFinite S
    obtain ⟨b, hb⟩ := OMA.Aux337832.fin J a h Finset.univ
    exact ⟨b, fun k => hb k (Finset.mem_univ k)⟩
