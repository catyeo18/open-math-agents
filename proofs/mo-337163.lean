import OMAStatements.S_mo_337163
import Mathlib

/-!
# Proof for mo-337163: Half-integral weight slash operator via Dedekind eta multiplier

1. For every `m : ℤ`, define the continuous function on `ℍ`:
   `wfun γ τ = ModularForm.eta (γ • τ : ℍ) / (((γ 1 0 : ℂ) * τ + γ 1 1) ^ (1 / 2 : ℂ) * ModularForm.eta τ)`.
   By modularity of `CuspForm.discriminant = ModularForm.eta ^ 24`, `wfun γ τ ^ 24 = 1` for all `τ`.
   Since `ℍ` is preconnected and the 24th roots of unity are finite/discrete, `wfun γ` is constant
   (`= w γ := wfun γ UpperHalfPlane.I`). Taking `v γ := (w γ) ^ (-m)` yields `v γ ^ 24 = 1` and,
   via `ModularForm.eta ((γ * γ') • τ) = ModularForm.eta (γ • (γ' • τ))`, the exact cocycle identity.
2. When `m` is odd and `v` takes values in `{1, -1}`, evaluating `hslash m v` on `f = 1` at
   `γ = γ' = 1` gives `v 1 = 1`, and at `γ = γ' = -1` gives `(-1 : ℂ) ^ (-m) = 1`, contradicting `Odd m`.
-/

namespace OMA.P_mo_337163

open UpperHalfPlane MatrixGroups OMA.S_mo_337163

private noncomputable def cFactor (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

private noncomputable def sFactor (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  cFactor γ τ ^ (1 / 2 : ℂ)

private lemma cFactor_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : cFactor γ τ ≠ 0 := by
  by_cases hc : γ 1 0 = 0
  · have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    simp only [hc] at hdet
    intro h0
    have h11 : ((γ 1 1 : ℤ) : ℂ) = 0 := by simpa [cFactor, hc] using h0
    have h11' : γ 1 1 = 0 := Int.cast_eq_zero.mp h11
    rw [h11', mul_zero] at hdet
    omega
  · intro h0
    have him : (cFactor γ τ).im = (γ 1 0 : ℝ) * τ.im := by
      simp [cFactor, Complex.add_im, Complex.mul_im]
    rw [h0, Complex.zero_im] at him
    have hpos : (0 : ℝ) < τ.im := τ.im_pos
    have hc' : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    exact (mul_ne_zero hc' hpos.ne') him.symm

private lemma sFactor_sq (γ : SL(2, ℤ)) (τ : ℍ) : sFactor γ τ ^ 2 = cFactor γ τ := by
  rw [sFactor, sq, ← Complex.cpow_add _ _ (cFactor_ne_zero γ τ)]
  norm_num

private lemma sFactor_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : sFactor γ τ ≠ 0 := by
  intro h0
  have hsq := sFactor_sq γ τ
  rw [h0, zero_pow (by norm_num)] at hsq
  exact cFactor_ne_zero γ τ hsq.symm

private lemma discriminant_smul_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta (γ • τ : ℍ) ^ 24 = cFactor γ τ ^ 12 * ModularForm.eta (τ : ℂ) ^ 24 := by
  have hsl := SlashInvariantFormClass.slash_action_eq CuspForm.discriminant
    (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
  have hpt := congrFun hsl τ
  rw [ModularForm.slash_apply] at hpt
  have hdet : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) = 1 := by
    simp [Matrix.SpecialLinearGroup.mapGL]
  have hpos : 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) := by rw [hdet]; exact zero_lt_one
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ) = cFactor γ τ := by
    simp [UpperHalfPlane.denom, cFactor, Matrix.SpecialLinearGroup.mapGL]
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ γ) =
      ContinuousAlgEquiv.refl ℝ ℂ := if_pos hpos
  simp only [hσ, ContinuousAlgEquiv.refl_apply, hdet, abs_one, Complex.ofReal_one,
    one_zpow, mul_one, hden] at hpt
  have hdisc1 : (CuspForm.discriminant : ℍ → ℂ) (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) =
      ModularForm.eta (γ • τ : ℍ) ^ 24 := rfl
  have hdisc2 : (CuspForm.discriminant : ℍ → ℂ) τ = ModularForm.eta (τ : ℂ) ^ 24 := rfl
  rw [hdisc1, hdisc2] at hpt
  have hpt2 := congrArg (· * cFactor γ τ ^ ((12 : ℕ) : ℤ)) hpt
  have hcancel : cFactor γ τ ^ (-12 : ℤ) * cFactor γ τ ^ ((12 : ℕ) : ℤ) = 1 := by
    rw [← zpow_add₀ (cFactor_ne_zero γ τ)]
    simp
  calc
    ModularForm.eta (γ • τ : ℍ) ^ 24
        = ModularForm.eta (γ • τ : ℍ) ^ 24 *
            (cFactor γ τ ^ (-12 : ℤ) * cFactor γ τ ^ ((12 : ℕ) : ℤ)) := by
          rw [hcancel, mul_one]
    _ = (ModularForm.eta (γ • τ : ℍ) ^ 24 * cFactor γ τ ^ (-12 : ℤ)) *
          cFactor γ τ ^ ((12 : ℕ) : ℤ) := by
          ring
    _ = ModularForm.eta (τ : ℂ) ^ 24 * cFactor γ τ ^ ((12 : ℕ) : ℤ) := hpt2
    _ = cFactor γ τ ^ 12 * ModularForm.eta (τ : ℂ) ^ 24 := by
          rw [zpow_natCast, mul_comm]

private noncomputable def wfun (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ModularForm.eta (γ • τ : ℍ) / (sFactor γ τ * ModularForm.eta (τ : ℂ))

private lemma wfun_pow_24 (γ : SL(2, ℤ)) (τ : ℍ) : wfun γ τ ^ 24 = 1 := by
  have heta_ne : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2
  have hden_ne : sFactor γ τ * ModularForm.eta (τ : ℂ) ≠ 0 :=
    mul_ne_zero (sFactor_ne_zero γ τ) heta_ne
  have hs24 : sFactor γ τ ^ 24 = cFactor γ τ ^ 12 := by
    rw [show (24 : ℕ) = 2 * 12 by decide, pow_mul, sFactor_sq]
  have hnum : ModularForm.eta (γ • τ : ℍ) ^ 24 =
      (sFactor γ τ * ModularForm.eta (τ : ℂ)) ^ 24 := by
    rw [mul_pow, hs24, discriminant_smul_eq]
  rw [wfun, div_pow, hnum, div_self (pow_ne_zero 24 hden_ne)]

private lemma continuous_smul_uhp (γ : SL(2, ℤ)) : Continuous (fun τ : ℍ => γ • τ) := by
  change Continuous (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ)
  exact continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ)

private lemma continuous_eta_uhp : Continuous (fun τ : ℍ => ModularForm.eta (τ : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  have hd : DifferentiableAt ℂ ModularForm.eta (τ : ℂ) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2
  exact hd.continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt

private lemma continuous_sFactor (γ : SL(2, ℤ)) : Continuous (sFactor γ) := by
  by_cases hc : γ 1 0 = 0
  · have hconst : sFactor γ = fun _ => ((γ 1 1 : ℤ) : ℂ) ^ (1 / 2 : ℂ) := by
      ext τ
      simp [sFactor, cFactor, hc]
    rw [hconst]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro τ
    have hc_cont : ContinuousAt (fun x : ℍ => cFactor γ x) τ := by
      have : Continuous (cFactor γ) := by
        unfold cFactor
        exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
      exact this.continuousAt
    have him : (cFactor γ τ).im ≠ 0 := by
      have h1 : (cFactor γ τ).im = (γ 1 0 : ℝ) * τ.im := by
        simp [cFactor, Complex.add_im, Complex.mul_im]
      rw [h1]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hc) τ.im_pos.ne'
    exact hc_cont.cpow continuousAt_const (Or.inr him)

private lemma continuous_wfun (γ : SL(2, ℤ)) : Continuous (wfun γ) := by
  unfold wfun
  refine (continuous_eta_uhp.comp (continuous_smul_uhp γ)).div
    ((continuous_sFactor γ).mul continuous_eta_uhp) ?_
  intro τ
  exact mul_ne_zero (sFactor_ne_zero γ τ) (ModularForm.eta_ne_zero τ.2)

private noncomputable def w (γ : SL(2, ℤ)) : ℂ :=
  wfun γ UpperHalfPlane.I

private lemma w_pow_24 (γ : SL(2, ℤ)) : w γ ^ 24 = 1 :=
  wfun_pow_24 γ UpperHalfPlane.I

private lemma wfun_const (γ : SL(2, ℤ)) (τ : ℍ) : wfun γ τ = w γ := by
  let roots : Set ℂ := {z : ℂ | z ^ 24 = 1}
  have hfin : roots.Finite := by
    have hsub : roots ⊆ ↑(Polynomial.X ^ 24 - Polynomial.C (1 : ℂ)).roots.toFinset := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by decide) 1)]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      exact sub_eq_zero.mpr hz
    exact (Finset.finite_toSet _).subset hsub
  let z0 := w γ
  let U : Set ℍ := (wfun γ) ⁻¹' {z0}
  let V : Set ℍ := (wfun γ) ⁻¹' (roots \ {z0})
  have hU_closed : IsClosed U := isClosed_singleton.preimage (continuous_wfun γ)
  have hV_closed : IsClosed V := (hfin.subset Set.sdiff_subset).isClosed.preimage (continuous_wfun γ)
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    exact hxV.2 hxU
  have hcov : (Set.univ : Set ℍ) ⊆ U ∪ V := by
    intro x _
    by_cases hx : wfun γ x = z0
    · left; exact hx
    · right; exact ⟨wfun_pow_24 γ x, hx⟩
  have hpre : IsPreconnected (Set.univ : Set ℍ) := isPreconnected_univ
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp hpre
      U V hU_closed hV_closed hcov hdisj with hU_all | hV_all
  · exact hU_all (Set.mem_univ τ)
  · exact absurd rfl (hV_all (Set.mem_univ UpperHalfPlane.I)).2

private lemma eta_smul_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta (γ • τ : ℍ) = w γ * sFactor γ τ * ModularForm.eta (τ : ℂ) := by
  have heq := wfun_const γ τ
  have hden : sFactor γ τ * ModularForm.eta (τ : ℂ) ≠ 0 :=
    mul_ne_zero (sFactor_ne_zero γ τ) (ModularForm.eta_ne_zero τ.2)
  rw [wfun, div_eq_iff hden] at heq
  rw [heq, mul_assoc]

private lemma w_sFactor_cocycle (γ γ' : SL(2, ℤ)) (τ : ℍ) :
    w (γ * γ') * sFactor (γ * γ') τ = (w γ' * sFactor γ' τ) * (w γ * sFactor γ (γ' • τ)) := by
  have h1 := eta_smul_eq (γ * γ') τ
  have h2 := eta_smul_eq γ (γ' • τ)
  have h3 := eta_smul_eq γ' τ
  rw [mul_smul] at h1
  rw [h2, h3] at h1
  have hc : (w (γ * γ') * sFactor (γ * γ') τ) * ModularForm.eta (τ : ℂ) =
      ((w γ' * sFactor γ' τ) * (w γ * sFactor γ (γ' • τ))) * ModularForm.eta (τ : ℂ) := by
    rw [← h1]
    ring
  exact mul_right_cancel₀ (ModularForm.eta_ne_zero τ.2) hc

end OMA.P_mo_337163

/-- Complete proof of `OMA.S_mo_337163.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_337163.main := by
  open UpperHalfPlane MatrixGroups OMA.P_mo_337163 OMA.S_mo_337163 in
  refine ⟨?_, ?_⟩
  · intro m
    let v : SL(2, ℤ) → ℂ := fun γ => w γ ^ (-m)
    refine ⟨v, ?_, ?_⟩
    · intro γ
      dsimp [v]
      calc
        (w γ ^ (-m)) ^ 24 = (w γ ^ (-m)) ^ ((24 : ℕ) : ℤ) := (zpow_natCast _ 24).symm
        _ = w γ ^ (-m * ((24 : ℕ) : ℤ)) := (zpow_mul (w γ) (-m) 24).symm
        _ = w γ ^ (((24 : ℕ) : ℤ) * (-m)) := by rw [mul_comm]
        _ = (w γ ^ ((24 : ℕ) : ℤ)) ^ (-m) := zpow_mul (w γ) 24 (-m)
        _ = (w γ ^ (24 : ℕ)) ^ (-m) := by rw [zpow_natCast]
        _ = (1 : ℂ) ^ (-m) := by rw [w_pow_24]
        _ = 1 := one_zpow (-m)
    · intro f γ γ'
      ext τ
      simp only [hslash]
      have hcoc := congrArg (· ^ (-m)) (w_sFactor_cocycle γ γ' τ)
      simp only [mul_zpow] at hcoc
      change v (γ * γ') * sFactor (γ * γ') τ ^ (-m) =
          (v γ' * sFactor γ' τ ^ (-m)) * (v γ * sFactor γ (γ' • τ) ^ (-m)) at hcoc
      have hs1 : ((((γ * γ') 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((γ * γ') 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
          sFactor (γ * γ') τ := rfl
      have hs2 : (((γ' 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ' 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
          sFactor γ' τ := rfl
      have hs3 : (((γ 1 0 : ℤ) : ℂ) * ((γ' • τ : ℍ) : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
          sFactor γ (γ' • τ) := rfl
      rw [hs1, hs2, hs3]
      rw [mul_smul]
      calc
        v γ' * sFactor γ' τ ^ (-m) * (v γ * sFactor γ (γ' • τ) ^ (-m) * f (γ • (γ' • τ)))
            = ((v γ' * sFactor γ' τ ^ (-m)) * (v γ * sFactor γ (γ' • τ) ^ (-m))) *
                f (γ • (γ' • τ)) := by ring
        _ = (v (γ * γ') * sFactor (γ * γ') τ ^ (-m)) * f (γ • (γ' • τ)) := by rw [← hcoc]
        _ = v (γ * γ') * sFactor (γ * γ') τ ^ (-m) * f (γ • (γ' • τ)) := by ring
  · intro m hm ⟨v, hval, hact⟩
    let f : ℍ → ℂ := fun _ => 1
    have h1 : hslash m v (hslash m v f 1) 1 UpperHalfPlane.I = hslash m v f (1 * 1) UpperHalfPlane.I :=
      congrFun (hact f 1 1) UpperHalfPlane.I
    simp only [hslash, f, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply,
      show (1 : Fin 2) ≠ 0 by decide, if_false, if_true, Int.cast_zero, Int.cast_one,
      zero_mul, zero_add, Complex.one_cpow, one_zpow, mul_one, mul_one] at h1
    have hv1 : v 1 = 1 := by
      rcases hval 1 with hv | hv
      · exact hv
      · rw [hv] at h1; norm_num at h1
    have hm1 : hslash m v (hslash m v f (-1)) (-1) UpperHalfPlane.I =
        hslash m v f ((-1) * (-1)) UpperHalfPlane.I :=
      congrFun (hact f (-1) (-1)) UpperHalfPlane.I
    have hneg1_mul : (-1 : SL(2, ℤ)) * (-1 : SL(2, ℤ)) = 1 := by simp
    rw [hneg1_mul] at hm1
    simp only [hslash, f, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply, show (1 : Fin 2) ≠ 0 by decide, if_false, if_true,
      neg_zero, Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, zero_add,
      Complex.one_cpow, one_zpow, mul_one, hv1] at hm1
    set s : ℂ := (-1 : ℂ) ^ (1 / 2 : ℂ)
    have hs2 : s ^ 2 = -1 := by
      rw [sq, ← Complex.cpow_add _ _ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    have hv_sq : v (-1) ^ 2 = 1 := by
      rcases hval (-1) with hv | hv <;> rw [hv] <;> norm_num
    have hcalc : (v (-1) * s ^ (-m)) * (v (-1) * s ^ (-m)) = 1 := hm1
    have hs_pow : s ^ (-m) * s ^ (-m) = (-1 : ℂ) ^ (-m) := by
      calc
        s ^ (-m) * s ^ (-m) = (s ^ (-m)) ^ ((2 : ℕ) : ℤ) := by rw [zpow_natCast, sq]
        _ = s ^ (-m * ((2 : ℕ) : ℤ)) := (zpow_mul s (-m) 2).symm
        _ = s ^ (((2 : ℕ) : ℤ) * (-m)) := by rw [mul_comm]
        _ = (s ^ ((2 : ℕ) : ℤ)) ^ (-m) := zpow_mul s 2 (-m)
        _ = (s ^ (2 : ℕ)) ^ (-m) := by rw [zpow_natCast]
        _ = (-1 : ℂ) ^ (-m) := by rw [hs2]
    have hpow1 : (-1 : ℂ) ^ (-m) = 1 := by
      calc
        (-1 : ℂ) ^ (-m) = 1 * (-1 : ℂ) ^ (-m) := (one_mul _).symm
        _ = v (-1) ^ 2 * (s ^ (-m) * s ^ (-m)) := by rw [hv_sq, hs_pow]
        _ = (v (-1) * s ^ (-m)) * (v (-1) * s ^ (-m)) := by ring
        _ = 1 := hcalc
    have hodd_pow : (-1 : ℂ) ^ (-m) = -1 := Odd.neg_one_zpow hm.neg
    rw [hodd_pow] at hpow1
    norm_num at hpow1
