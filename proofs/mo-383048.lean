import OMAStatements.S_mo_383048
import Mathlib

open OMA.S_mo_383048

lemma h383_val_neg (x : ℤ_[2]) (hx : x ≠ 0) : (-x).valuation = x.valuation := by
  have h1 : (-1 : ℤ_[2]) ≠ 0 := by norm_num
  have hm1 : (-1 : ℤ_[2]).valuation = 0 := by
    have := PadicInt.valuation_mul h1 h1
    rw [show (-1 : ℤ_[2]) * -1 = 1 by ring, PadicInt.valuation_one] at this
    omega
  rw [show -x = (-1) * x by ring, PadicInt.valuation_mul h1 hx, hm1, zero_add]

lemma h383_two (z k : ℤ_[2]) (hk : k ≠ 0) : z * z ≠ -(2 * (k * k)) := by
  intro h
  have h2 : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  have hkk : k * k ≠ 0 := mul_ne_zero hk hk
  have h2kk : 2 * (k * k) ≠ 0 := mul_ne_zero h2 hkk
  have hz : z ≠ 0 := by
    rintro rfl
    apply h2kk
    rw [zero_mul] at h
    exact neg_eq_zero.mp h.symm
  have hv := congrArg PadicInt.valuation h
  rw [PadicInt.valuation_mul hz hz, h383_val_neg _ h2kk, PadicInt.valuation_mul h2 hkk,
    PadicInt.valuation_mul hk hk] at hv
  have hv2 : (2 : ℤ_[2]).valuation = 1 := by
    have := PadicInt.valuation_p (p := 2)
    exact_mod_cast this
  omega

lemma h383_sqrt : ∃ y : ℤ_[3], y * y = -2 := by
  have hF : ‖(Polynomial.X ^ 2 + 2 : Polynomial ℤ).aeval (1 : ℤ_[3])‖ <
      ‖(Polynomial.derivative (Polynomial.X ^ 2 + 2 : Polynomial ℤ)).aeval (1 : ℤ_[3])‖ ^ 2 := by
    have e1 : (Polynomial.X ^ 2 + 2 : Polynomial ℤ).aeval (1 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) := by
      simp [map_ofNat]; norm_num
    have e2 : (Polynomial.derivative (Polynomial.X ^ 2 + 2 : Polynomial ℤ)).aeval (1 : ℤ_[3])
        = ((2 : ℕ) : ℤ_[3]) := by
      simp [map_ofNat]
    rw [e1, e2, PadicInt.norm_p]
    have : ‖((2 : ℕ) : ℤ_[3])‖ = 1 := by
      rw [PadicInt.norm_natCast_eq_one_iff]
      norm_num
    rw [this]
    norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma hF
  refine ⟨z, ?_⟩
  simp [map_ofNat] at hz
  linear_combination hz

theorem OMA.solution : type_of% @OMA.S_mo_383048.main := by
  rintro ⟨S, hS, _, hG⟩
  have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨e3⟩ := hG 3
  obtain ⟨e2⟩ := hG 2
  obtain ⟨y, hy⟩ := h383_sqrt
  set M3 := (denominators 3).map (Int.castRingHom S) with hM3
  obtain ⟨⟨s, d⟩, hsd⟩ := IsLocalization.mk'_surjective M3 (e3.symm y)
  obtain ⟨k, hk, hkd⟩ := d.2
  dsimp only at hsd
  have hw : (IsLocalization.mk' (Localization M3) s d) * (IsLocalization.mk' _ s d) = -2 := by
    rw [hsd]
    apply e3.injective
    rw [map_mul, RingEquiv.apply_symm_apply, hy, map_neg, map_ofNat]
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul] at hw
  have hw' : algebraMap S (Localization M3) (s * s) =
      algebraMap S (Localization M3) (-2 * ((d : S) * d)) := by
    rw [hw, map_mul (algebraMap S (Localization M3)) (-2), Submonoid.coe_mul]
    simp [map_ofNat]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M3 _).1 hw'
  obtain ⟨c', hc', hcc⟩ := c.2
  let ψ : S →+* ℤ_[2] :=
    e2.toRingHom.comp (algebraMap S (Localization ((denominators 2).map (Int.castRingHom S))))
  have h1 := congrArg ψ hc
  rw [← hcc, ← hkd] at h1
  simp only [map_mul, map_neg, map_ofNat, eq_intCast, map_intCast] at h1
  have hunit : ∀ n : ℤ, n ∈ denominators 3 → (n : ℤ_[2]) ≠ 0 := by
    intro n hn hn0
    have hn' : n = 0 := by exact_mod_cast hn0
    subst hn'
    have : IsUnit ((Int.castRingHom (ZMod 3)) 0) := hn
    simp at this
  have h2 := mul_left_cancel₀ (hunit c' hc') h1
  exact h383_two (ψ s) k (hunit k hk) (by rw [h2]; ring)
