import OMAStatements.S_mo_83241
import Mathlib

/-!
# Proof of MathOverflow 83241 (α_p vs μ_p as schemes and group schemes in char p)

1. For any field `k` of prime characteristic `p` and any `k`-algebra `R`, `CharP R p` holds, so
   `(x + 1)^p = x^p + 1` and `(y - 1)^p = y^p - 1` by the Frobenius identity. Thus `x ↦ x + 1`
   gives a natural equivalence `Alpha p R ≃ Mu p R`.
2. Over `ZMod 2`, no natural equivalence `E : PointsEquiv (ZMod 2) 2` can satisfy `RespectsLaw E`:
   - Over `A₀ = DualNumber (ZMod 2)`, `RespectsLaw` at `0 = 0 + 0` forces `E.equiv A₀ 0 = 1`, and
     injectivity on `Alpha 2 A₀ = {0, ε}` into `Mu 2 A₀ = {1, 1 + ε}` forces
     `E.equiv A₀ ε = 1 + ε`.
   - Over `R = DualNumber A₀`, applying naturality along the three `ZMod 2`-algebra maps
     `A₀ →ₐ[ZMod 2] R` sending `ε` to `ε₁`, `ε₂`, and `ε₁ + ε₂` respectively yields
     `(E.equiv R ⟨ε₁ + ε₂, _⟩).val = 1 + ε₁ + ε₂`, whereas `RespectsLaw E` gives
     `(1 + ε₁) * (1 + ε₂) = 1 + ε₁ + ε₂ + ε₁ * ε₂`, contradicting `ε₁ * ε₂ ≠ 0`.
-/

namespace OMA.P_mo_83241

open OMA.S_mo_83241

private def dualAlgHom {R : Type} [CommRing R] [Algebra (ZMod 2) R] (d : R) (hd : d * d = 0) :
    DualNumber (ZMod 2) →ₐ[ZMod 2] R where
  toFun x := algebraMap (ZMod 2) R x.fst + algebraMap (ZMod 2) R x.snd * d
  map_one' := by simp
  map_mul' x y := by
    change algebraMap (ZMod 2) R (x.fst * y.fst) +
        algebraMap (ZMod 2) R (x.fst * y.snd + x.snd * y.fst) * d =
      (algebraMap (ZMod 2) R x.fst + algebraMap (ZMod 2) R x.snd * d) *
      (algebraMap (ZMod 2) R y.fst + algebraMap (ZMod 2) R y.snd * d)
    simp only [map_mul, map_add]
    linear_combination -algebraMap (ZMod 2) R x.snd * algebraMap (ZMod 2) R y.snd * hd
  map_zero' := by simp
  map_add' x y := by
    change algebraMap (ZMod 2) R (x.fst + y.fst) + algebraMap (ZMod 2) R (x.snd + y.snd) * d =
      (algebraMap (ZMod 2) R x.fst + algebraMap (ZMod 2) R x.snd * d) +
      (algebraMap (ZMod 2) R y.fst + algebraMap (ZMod 2) R y.snd * d)
    simp only [map_add]
    ring
  commutes' c := by
    change algebraMap (ZMod 2) R c + algebraMap (ZMod 2) R 0 * d = algebraMap (ZMod 2) R c
    simp

theorem proof_main :
    (∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      Nonempty (PointsEquiv k p)) ∧
    ¬ ∃ E : PointsEquiv (ZMod 2) 2, RespectsLaw E := by
  constructor
  · intro k _ p hp hk
    refine ⟨{
      equiv := fun R _ _ =>
        { toFun := fun x => ⟨x.val + 1, by
            rcases subsingleton_or_nontrivial R with hsub | _
            · exact Subsingleton.elim _ _
            · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
              rw [add_pow_char, x.property, one_pow, zero_add]⟩
          invFun := fun y => ⟨y.val - 1, by
            rcases subsingleton_or_nontrivial R with hsub | _
            · exact Subsingleton.elim _ _
            · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
              have hadd : (y.val - 1 + 1) ^ p = (y.val - 1) ^ p + 1 ^ p := add_pow_char (y.val - 1) 1 p
              rw [sub_add_cancel, y.property, one_pow] at hadd
              have h0 : (y.val - 1) ^ p + 1 = 0 + 1 := by rw [← hadd, zero_add]
              exact add_right_cancel h0⟩
          left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val 1)
          right_inv := fun y => Subtype.ext (sub_add_cancel y.val 1) }
      natural := fun R S _ _ _ _ f x => by simp }⟩
  · rintro ⟨E, hE⟩
    let A₀ := DualNumber (ZMod 2)
    let ε₀ : A₀ := ⟨(0 : ZMod 2), (1 : ZMod 2)⟩
    have hε₀_sq : ε₀ ^ 2 = 0 := rfl
    let z0 : Alpha 2 A₀ := ⟨0, by norm_num⟩
    let zε : Alpha 2 A₀ := ⟨ε₀, hε₀_sq⟩
    have h0val : (E.equiv A₀ z0).val = 1 := by
      have hmul := hE A₀ z0 z0 z0 (by simp [z0])
      have hsq : (E.equiv A₀ z0).val * (E.equiv A₀ z0).val = 1 := by
        simpa [sq] using (E.equiv A₀ z0).property
      rw [hmul, hsq]
    have hε_ne : zε ≠ z0 := by
      intro heq
      have := congrArg (fun x : Alpha 2 A₀ => x.val.snd) heq
      simp [zε, z0, ε₀] at this
    have hε_val_ne : (E.equiv A₀ zε).val ≠ 1 := by
      intro h1
      apply hε_ne
      apply (E.equiv A₀).injective
      exact Subtype.ext (h1.trans h0val.symm)
    have hZ2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t => by
      fin_cases t
      · left; rfl
      · right; rfl
    have hA0_cases : ∀ y : A₀, y = 0 ∨ y = ε₀ ∨ y = 1 ∨ y = 1 + ε₀ := fun y => by
      rcases hZ2 y.fst with h1 | h1 <;> rcases hZ2 y.snd with h2 | h2
      · left; exact TrivSqZeroExt.ext h1 h2
      · right; left; exact TrivSqZeroExt.ext h1 h2
      · right; right; left; exact TrivSqZeroExt.ext h1 h2
      · right; right; right; exact TrivSqZeroExt.ext h1 h2
    have hε_val : (E.equiv A₀ zε).val = 1 + ε₀ := by
      have hsq : (E.equiv A₀ zε).val ^ 2 = 1 := (E.equiv A₀ zε).property
      rcases hA0_cases (E.equiv A₀ zε).val with h | h | h | h
      · rw [h] at hsq
        exact absurd (congrArg TrivSqZeroExt.fst hsq) (by decide)
      · rw [h, hε₀_sq] at hsq
        exact absurd (congrArg TrivSqZeroExt.fst hsq) (by decide)
      · exact absurd h hε_val_ne
      · exact h
    let R := DualNumber A₀
    let ε₁ : R := ⟨(0 : A₀), (1 : A₀)⟩
    let ε₂ : R := ⟨ε₀, (0 : A₀)⟩
    have h1_mul : ε₁ * ε₁ = 0 := rfl
    have h2_mul : ε₂ * ε₂ = 0 := rfl
    have h12_mul : (ε₁ + ε₂) * (ε₁ + ε₂) = 0 := by
      have h2R : (2 : R) = 0 := by
        rw [← one_add_one_eq_two, ← map_one (algebraMap (ZMod 2) R), ← map_add,
          show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
      calc (ε₁ + ε₂) * (ε₁ + ε₂)
          = ε₁ * ε₁ + ε₂ * ε₂ + 2 * (ε₁ * ε₂) := by ring
        _ = 0 := by rw [h1_mul, h2_mul, h2R]; ring
    have h1_sq : ε₁ ^ 2 = 0 := by simpa [sq] using h1_mul
    have h2_sq : ε₂ ^ 2 = 0 := by simpa [sq] using h2_mul
    have h12_sq : (ε₁ + ε₂) ^ 2 = 0 := by simpa [sq] using h12_mul
    let f₁ : A₀ →ₐ[ZMod 2] R := dualAlgHom ε₁ h1_mul
    let f₂ : A₀ →ₐ[ZMod 2] R := dualAlgHom ε₂ h2_mul
    let f₁₂ : A₀ →ₐ[ZMod 2] R := dualAlgHom (ε₁ + ε₂) h12_mul
    have hf1_eq : f₁ ε₀ = ε₁ := by simp [f₁, dualAlgHom, ε₀]
    have hf2_eq : f₂ ε₀ = ε₂ := by simp [f₂, dualAlgHom, ε₀]
    have hf12_eq : f₁₂ ε₀ = ε₁ + ε₂ := by simp [f₁₂, dualAlgHom, ε₀]
    let x₁ : Alpha 2 R := ⟨ε₁, h1_sq⟩
    let x₂ : Alpha 2 R := ⟨ε₂, h2_sq⟩
    let x₁₂ : Alpha 2 R := ⟨ε₁ + ε₂, h12_sq⟩
    have hn1 : (E.equiv R x₁).val = 1 + ε₁ := by
      have hnat := E.natural A₀ R f₁ zε
      have hx : (⟨f₁ zε.val, by rw [← map_pow, zε.property, map_zero]⟩ : Alpha 2 R) = x₁ :=
        Subtype.ext hf1_eq
      rw [hx] at hnat
      rw [← hnat, hε_val, map_add, map_one, hf1_eq]
    have hn2 : (E.equiv R x₂).val = 1 + ε₂ := by
      have hnat := E.natural A₀ R f₂ zε
      have hx : (⟨f₂ zε.val, by rw [← map_pow, zε.property, map_zero]⟩ : Alpha 2 R) = x₂ :=
        Subtype.ext hf2_eq
      rw [hx] at hnat
      rw [← hnat, hε_val, map_add, map_one, hf2_eq]
    have hn12 : (E.equiv R x₁₂).val = 1 + (ε₁ + ε₂) := by
      have hnat := E.natural A₀ R f₁₂ zε
      have hx : (⟨f₁₂ zε.val, by rw [← map_pow, zε.property, map_zero]⟩ : Alpha 2 R) = x₁₂ :=
        Subtype.ext hf12_eq
      rw [hx] at hnat
      rw [← hnat, hε_val, map_add, map_one, hf12_eq]
    have hprod := hE R x₁ x₂ x₁₂ rfl
    rw [hn12, hn1, hn2] at hprod
    have hmul0 : ε₁ * ε₂ = 0 := by
      calc ε₁ * ε₂ = (1 + ε₁) * (1 + ε₂) - (1 + (ε₁ + ε₂)) := by ring
        _ = 0 := by rw [← hprod, sub_self]
    have hne0 : (ε₁ * ε₂).snd.snd ≠ 0 := by decide
    exact hne0 (congrArg (fun r : R => r.snd.snd) hmul0)

end OMA.P_mo_83241

theorem OMA.solution : type_of% @OMA.S_mo_83241.main := @OMA.P_mo_83241.proof_main
