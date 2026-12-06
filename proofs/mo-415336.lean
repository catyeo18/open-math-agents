import OMAStatements.S_mo_415336
import Mathlib

namespace OMA.P_mo_415336

open CategoryTheory CategoryTheory.Limits MonoidalCategory

abbrev M := Multiplicative (ZMod 5)

abbrev Ob := SingleObj M

noncomputable abbrev EA : EnrichedCategory (Type) Ob := enrichedCategoryTypeOfCategory Ob

def qf (x : M) : Fin 3 := ![0, 1, 2, 2, 1] (Multiplicative.toAdd x : ZMod 5)

def rep (i : Fin 3) : M := ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2] i

theorem qf_pow (x : M) : qf (x ^ 4) = qf x := by
  revert x; decide

theorem qf_rep (i : Fin 3) : qf (rep i) = i := by
  revert i; decide

theorem rep_qf (x : M) : rep (qf x) = x ∨ rep (qf x) = x ^ 4 := by
  revert x; decide

theorem bad : qf (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) ≠
    qf (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 4) := by
  decide

theorem inj_eqToHom {X Y : Type} (h : X = Y) : Function.Injective (eqToHom h) := by
  subst h
  intro a b hab
  simpa using hab

end OMA.P_mo_415336

open OMA.P_mo_415336 CategoryTheory CategoryTheory.Limits MonoidalCategory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415336.main) := by
  intro H
  let A : EnrichedCategory (Type) Ob := EA
  let f : ∀ X Y : Ob, A.Hom X Y ⟶ A.Hom X Y := fun X Y => 𝟙 _
  let g : ∀ X Y : Ob, A.Hom X Y ⟶ A.Hom X Y := fun X Y =>
    TypeCat.ofHom (fun x : (X ⟶ Y) => (show M from x) ^ 4)
  let Q : Ob → Ob → Type := fun _ _ => Fin 3
  let q : ∀ X Y : Ob, A.Hom X Y ⟶ Q X Y := fun X Y =>
    TypeCat.ofHom (fun x : (X ⟶ Y) => qf (show M from x))
  have hf : OMA.S_mo_415336.PreservesEnrichment A A f := by
    refine ⟨fun X => ?_, fun X Y Z => ?_⟩
    · simp [f]
    · simp [f]
  have hg : OMA.S_mo_415336.PreservesEnrichment A A g := by
    refine ⟨fun X => ?_, fun X Y Z => ?_⟩
    · ext x
      show (show M from (𝟙 X : X ⟶ X)) ^ 4 = 𝟙 X
      rw [SingleObj.id_as_one, one_pow]
    · ext ⟨a, b⟩
      show (show M from (a ≫ b : X ⟶ Z)) ^ 4 =
        ((show M from a) ^ 4 : X ⟶ Y) ≫ ((show M from b) ^ 4 : Y ⟶ Z)
      rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, mul_pow]
  have hq : ∀ X Y : Ob, OMA.S_mo_415336.IsCoequalizer (f X Y) (g X Y) (q X Y) := by
    intro X Y
    refine ⟨?_, ?_⟩
    · ext x
      simp only [f, g, q]
      exact congrArg Fin.val (qf_pow (show M from x)).symm
    · intro Z k hk
      have hk' : ∀ x : M, k x = k (x ^ 4) := by
        intro x
        have := congrArg (fun φ : (A.Hom X Y ⟶ Z) => φ x) hk
        simpa [f, g] using this
      refine ⟨TypeCat.ofHom (fun i : Fin 3 => k (rep i)), ?_, ?_⟩
      · ext x
        show k (rep (qf x)) = k x
        rcases rep_qf x with h | h
        · rw [h]
        · rw [h, ← hk']
      · intro l hl
        ext i
        show l i = k (rep i)
        have := congrArg (fun φ : (A.Hom X Y ⟶ Z) => φ (rep i)) hl
        simp only [q] at this
        rw [← this]
        show l i = l (qf (rep i))
        rw [qf_rep]
  have hfg : ∀ X Y : Ob, f X Y ≫ f X Y = 𝟙 _ := by intro X Y; simp [f]
  obtain ⟨E, e, hE⟩ := H (Type) Ob A A f g f hf hg hf hfg Q q hq
  have hc := hE.2 (SingleObj.star M) (SingleObj.star M) (SingleObj.star M)
  set S := SingleObj.star M
  have key : ∀ a b : M,
      (eqToHom (congrFun (congrFun e S) S).symm) (qf (b * a)) =
        E.comp S S S ((eqToHom (congrFun (congrFun e S) S).symm) (qf a),
          (eqToHom (congrFun (congrFun e S) S).symm) (qf b)) := by
    intro a b
    have := congrArg (fun φ => φ ((a, b) : M × M)) hc
    exact this
  have h1 := key (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have h2 := key (Multiplicative.ofAdd 4) (Multiplicative.ofAdd 1)
  have e14 : qf (Multiplicative.ofAdd 1) = qf (Multiplicative.ofAdd 4) := by decide
  rw [e14] at h1 h2
  exact bad (inj_eqToHom _ (h1.trans h2.symm))
