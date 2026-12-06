import OMAStatements.S_mo_251385

/-!
# Proof of OMA.S_mo_251385.main

For a distributive lattice `A` and a coframe `B`, we verify that
`a ↦ meetValue f g a = ⨅ p : Decomposition a, extend f p.1.1 ⊔ extend g p.1.2`
preserves binary suprema, defines the greatest lower bound of `f` and `g` in `SupHom A B`,
and satisfies coframe distributivity `h ⊔ meet f g = meet (h ⊔ f) (h ⊔ g)`.

Preservation of `a₁ ⊔ a₂` uses `Order.Coframe` (`iInf_sup_eq`, `sup_iInf_eq`) in one
direction and `DistribLattice (WithBot A)` (`(x ⊔ y) ⊓ aᵢ = aᵢ`) in the other.
Distributivity follows by rewriting `h a = extend h x ⊔ extend h y` inside `sup_iInf_eq`.
-/

namespace MO251385Proof

open OMA.S_mo_251385 Order

private lemma extend_coe {A B : Type*} [SemilatticeSup A] [SemilatticeSup B] [OrderBot B]
    (f : SupHom A B) (a : A) : extend f (a : WithBot A) = f a := rfl

private lemma extend_bot {A B : Type*} [SemilatticeSup A] [SemilatticeSup B] [OrderBot B]
    (f : SupHom A B) : extend f (⊥ : WithBot A) = ⊥ := rfl

private lemma extend_mono {A B : Type*} [SemilatticeSup A] [SemilatticeSup B] [OrderBot B]
    {f g : SupHom A B} (hfg : f ≤ g) (x : WithBot A) : extend f x ≤ extend g x := by
  induction x using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe a => exact hfg a

private lemma extend_sup_hom {A B : Type*} [SemilatticeSup A] [SemilatticeSup B] [OrderBot B]
    (f g : SupHom A B) (x : WithBot A) :
    extend (f ⊔ g) x = extend f x ⊔ extend g x := by
  induction x using WithBot.recBotCoe with
  | bot => simp [extend_bot]
  | coe a => rfl

private lemma supHom_mono {X Y : Type*} [SemilatticeSup X] [SemilatticeSup Y]
    (h : SupHom X Y) {u v : X} (huv : u ≤ v) : h u ≤ h v := by
  rw [← sup_eq_right.mpr huv, map_sup]
  exact le_sup_left

private lemma decomposition_proj {A : Type*} [DistribLattice A] {a₁ a₂ : A}
    (p : Decomposition (a₁ ⊔ a₂)) (b : A) (hb : b ≤ a₁ ⊔ a₂) :
    (p.val.1 ⊓ (b : WithBot A)) ⊔ (p.val.2 ⊓ (b : WithBot A)) = (b : WithBot A) := by
  rw [← inf_sup_right, p.prop, ← WithBot.coe_inf, inf_eq_right.mpr hb]

private lemma meetValue_map_sup {A B : Type*} [DistribLattice A] [Order.Coframe B]
    (f g : SupHom A B) (a₁ a₂ : A) :
    meetValue f g (a₁ ⊔ a₂) = meetValue f g a₁ ⊔ meetValue f g a₂ := by
  refine le_antisymm ?_ ?_
  · rw [meetValue, meetValue, meetValue, iInf_sup_eq]
    refine le_iInf fun p₁ => ?_
    rw [sup_iInf_eq]
    refine le_iInf fun p₂ => ?_
    let p : Decomposition (a₁ ⊔ a₂) :=
      ⟨(p₁.val.1 ⊔ p₂.val.1, p₁.val.2 ⊔ p₂.val.2), by
        rw [sup_sup_sup_comm, p₁.prop, p₂.prop, WithBot.coe_sup]⟩
    refine iInf_le_of_le p (le_of_eq ?_)
    dsimp [p]
    rw [map_sup, map_sup, sup_sup_sup_comm]
  · refine le_iInf fun p => ?_
    refine sup_le ?_ ?_
    · let p₁ : Decomposition a₁ :=
        ⟨(p.val.1 ⊓ (a₁ : WithBot A), p.val.2 ⊓ (a₁ : WithBot A)),
          decomposition_proj p a₁ le_sup_left⟩
      exact iInf_le_of_le p₁ (sup_le_sup (supHom_mono (extend f) inf_le_left)
        (supHom_mono (extend g) inf_le_left))
    · let p₂ : Decomposition a₂ :=
        ⟨(p.val.1 ⊓ (a₂ : WithBot A), p.val.2 ⊓ (a₂ : WithBot A)),
          decomposition_proj p a₂ le_sup_right⟩
      exact iInf_le_of_le p₂ (sup_le_sup (supHom_mono (extend f) inf_le_left)
        (supHom_mono (extend g) inf_le_left))

private noncomputable def meet {A B : Type*} [DistribLattice A] [Order.Coframe B]
    (f g : SupHom A B) : SupHom A B where
  toFun := meetValue f g
  map_sup' := meetValue_map_sup f g

theorem proof_main :
    ∀ {A B : Type*} [DistribLattice A] [Order.Coframe B],
      ∃ meetFn : SupHom A B → SupHom A B → SupHom A B,
        (∀ f g a, meetFn f g a = meetValue f g a) ∧
        (∀ f g, IsGreatest (Set.Iic f ∩ Set.Iic g) (meetFn f g)) ∧
        ∀ f g h, h ⊔ meetFn f g = meetFn (h ⊔ f) (h ⊔ g) := by
  intro A B _ _
  refine ⟨meet, fun _ _ _ => rfl, ?_, ?_⟩
  · intro f g
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a
      let p : Decomposition a := ⟨((a : WithBot A), ⊥), sup_bot_eq _⟩
      exact iInf_le_of_le p (by simp [p, extend_coe, extend_bot])
    · intro a
      let p : Decomposition a := ⟨(⊥, (a : WithBot A)), bot_sup_eq _⟩
      exact iInf_le_of_le p (by simp [p, extend_coe, extend_bot])
    · intro k ⟨hkf, hkg⟩ a
      refine le_iInf fun p => ?_
      have hka : k a = extend k p.val.1 ⊔ extend k p.val.2 := by
        rw [← extend_coe k a]
        conv_lhs => rw [← p.prop, map_sup]
      rw [hka]
      exact sup_le_sup (extend_mono hkf p.val.1) (extend_mono hkg p.val.2)
  · intro f g h
    ext a
    change h a ⊔ meetValue f g a = meetValue (h ⊔ f) (h ⊔ g) a
    rw [meetValue, meetValue, sup_iInf_eq]
    refine iInf_congr fun p => ?_
    have hha : h a = extend h p.val.1 ⊔ extend h p.val.2 := by
      rw [← extend_coe h a]
      conv_lhs => rw [← p.prop, map_sup]
    rw [hha, extend_sup_hom, extend_sup_hom, sup_sup_sup_comm]

end MO251385Proof

theorem OMA.solution : type_of% @OMA.S_mo_251385.main := MO251385Proof.proof_main
