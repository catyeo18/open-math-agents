import OMAStatements.S_mo_430232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  intro α G _ _ letter hsurj
  set L : Language α := {w | OMA.S_mo_430232.evalWord letter w = 1} with hL
  let q : G → Language α := fun g => {u | OMA.S_mo_430232.evalWord letter u = g⁻¹}
  have hmem : ∀ w, w ∈ L ↔ OMA.S_mo_430232.evalWord letter w = 1 := fun w => Iff.rfl
  have hmemq : ∀ g u, u ∈ q g ↔ OMA.S_mo_430232.evalWord letter u = g⁻¹ := fun g u => Iff.rfl
  have happ : ∀ w u, OMA.S_mo_430232.evalWord letter (w ++ u)
      = OMA.S_mo_430232.evalWord letter w * OMA.S_mo_430232.evalWord letter u := by
    intro w u
    simp [OMA.S_mo_430232.evalWord, List.map_append, List.prod_append]
  have hq : ∀ w, L.leftQuotient w = q (OMA.S_mo_430232.evalWord letter w) := by
    intro w
    ext u
    rw [Language.mem_leftQuotient, hmem, hmemq, happ, mul_eq_one_iff_eq_inv]
    exact ⟨fun h => by rw [h, inv_inv], fun h => by rw [h, inv_inv]⟩
  have hrange : Set.range L.leftQuotient = Set.range q := by
    ext K
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, (hq w).symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨w, hw⟩ := hsurj g
      exact ⟨w, by rw [hq, hw]⟩
  have hinj : Function.Injective q := by
    intro g h hgh
    obtain ⟨u, hu⟩ := hsurj g⁻¹
    have h1 : u ∈ q g := (hmemq g u).2 hu
    rw [hgh, hmemq] at h1
    have := hu.symm.trans h1
    exact inv_injective this
  rw [Language.isRegular_iff_finite_range_leftQuotient, hrange]
  constructor
  · intro hf
    have : Finite (Set.range q) := hf.to_subtype
    exact Finite.of_injective (fun g => (⟨q g, g, rfl⟩ : Set.range q))
      (fun a b h => hinj (congrArg Subtype.val h))
  · intro hG
    exact Set.finite_range q
