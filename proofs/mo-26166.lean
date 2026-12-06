import OMAStatements.S_mo_26166
import Mathlib

/-!
# Regularized maximum-likelihood ranking weights over permutations

Source: https://mathoverflow.net/questions/26166

Given `W : Fin n → Fin n → ℕ` and `λ > 0`, we minimize the negative log-likelihood
plus Dirichlet barrier `-λ ∑ r, log (w r)` over the open probability simplex
`{w | (∀ r, 0 < w r) ∧ ∑ r, w r = 1}`. Because `0 < prob ≤ 1` and `0 < w r ≤ 1`,
every sublevel set `loss ≤ loss uniform` is contained in a compact closed sub-simplex
`w r ≥ eps > 0`, yielding a minimizer `w`. Strict concavity of `Real.log` on `(0, ∞)`
gives strict convexity of `loss` and hence uniqueness of `w`, while each permutation
contributes `1` or `2` to any cyclic triple `(i < j, j < k, k < i)`, yielding
`1 ≤ P_{ij} + P_{jk} + P_{ki} ≤ 2`.
-/

namespace OMA.P_mo_26166

private abbrev Ranking (n : ℕ) := OMA.S_mo_26166.Ranking n
private abbrev Weight (n : ℕ) := OMA.S_mo_26166.Weight n
private abbrev admissible := OMA.S_mo_26166.admissible
private noncomputable abbrev prob := OMA.S_mo_26166.prob
private noncomputable abbrev loss := OMA.S_mo_26166.loss

private lemma prob_add_swap {n : ℕ} (w : Weight n) (hw : admissible n w) (i j : Fin n) :
    prob n w i j + prob n w j i = 1 := by
  by_cases hij : i = j
  · subst hij
    simp [prob, OMA.S_mo_26166.prob]
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [prob, OMA.S_mo_26166.prob, hij, hji, ↓reduceIte]
    have hdisj : Disjoint
        (Finset.univ.filter fun r : Ranking n => r i < r j)
        (Finset.univ.filter fun r : Ranking n => r j < r i) := by
      rw [Finset.disjoint_filter]
      intro r _ h1 h2
      exact lt_asymm h1 h2
    have hunion :
        (Finset.univ.filter fun r : Ranking n => r i < r j) ∪
          (Finset.univ.filter fun r : Ranking n => r j < r i) = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hne : r i ≠ r j := r.injective.ne hij
      exact lt_or_gt_of_ne hne
    rw [← Finset.sum_union hdisj, hunion]
    exact hw.2

private lemma prob_pos_and_lt_one {n : ℕ} (w : Weight n) (hw : admissible n w) (i j : Fin n) :
    0 < prob n w i j ∧ prob n w i j < 1 := by
  have hpos_pair : ∀ a b : Fin n, a ≠ b → 0 < prob n w a b := by
    intro a b hab
    simp only [prob, OMA.S_mo_26166.prob, hab, ↓reduceIte]
    have hne : (Finset.univ.filter fun r : Ranking n => r a < r b).Nonempty := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa using hlt
      · refine ⟨Equiv.swap a b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hgt
    exact Finset.sum_pos (fun r _ => hw.1 r) hne
  by_cases hij : i = j
  · subst hij
    simp [prob, OMA.S_mo_26166.prob]
    norm_num
  · have hp1 : 0 < prob n w i j := hpos_pair i j hij
    have hp2 : 0 < prob n w j i := hpos_pair j i (Ne.symm hij)
    have hsum := prob_add_swap w hw i j
    exact ⟨hp1, by linarith⟩

private lemma triangle_ineq {n : ℕ} (w : Weight n) (hw : admissible n w) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    1 ≤ prob n w i j + prob n w j k + prob n w k i ∧
      prob n w i j + prob n w j k + prob n w k i ≤ 2 := by
  simp only [prob, OMA.S_mo_26166.prob, hij, hjk, hki, ↓reduceIte]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ r : Ranking n,
      w r ≤ (if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
        (if r k < r i then w r else 0) ∧
      (if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
        (if r k < r i then w r else 0) ≤ 2 * w r := by
    intro r
    have h1 : r i ≠ r j := r.injective.ne hij
    have h2 : r j ≠ r k := r.injective.ne hjk
    have h3 : r k ≠ r i := r.injective.ne hki
    have hw_nn : 0 ≤ w r := (hw.1 r).le
    by_cases c1 : r i < r j <;> by_cases c2 : r j < r k <;> by_cases c3 : r k < r i <;>
      simp only [c1, c2, c3, ↓reduceIte]
    · exact absurd (c1.trans (c2.trans c3)) (lt_irrefl _)
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · exfalso
      have d1 : r j < r i := lt_of_le_of_ne (not_lt.mp c1) h1.symm
      have d2 : r k < r j := lt_of_le_of_ne (not_lt.mp c2) h2.symm
      have d3 : r i < r k := lt_of_le_of_ne (not_lt.mp c3) h3.symm
      exact lt_irrefl (r i) (d3.trans (d2.trans d1))
  constructor
  · calc (1 : ℝ) = ∑ r : Ranking n, w r := hw.2.symm
      _ ≤ ∑ r : Ranking n,
            ((if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
              (if r k < r i then w r else 0)) :=
          Finset.sum_le_sum fun r _ => (hterm r).1
  · calc ∑ r : Ranking n,
            ((if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
              (if r k < r i then w r else 0))
        ≤ ∑ r : Ranking n, 2 * w r := Finset.sum_le_sum fun r _ => (hterm r).2
      _ = 2 * ∑ r : Ranking n, w r := by rw [← Finset.mul_sum]
      _ = 2 := by rw [hw.2, mul_one]

private lemma weight_le_one {n : ℕ} (w : Weight n) (hw : admissible n w) (r : Ranking n) :
    w r ≤ 1 := by
  have hsingle : w r ≤ ∑ s : Ranking n, w s :=
    Finset.single_le_sum (fun s _ => (hw.1 s).le) (Finset.mem_univ r)
  linarith [hw.2]

private lemma loss_ge_neg_lambda_log {n : ℕ} (W : Fin n → Fin n → ℕ) (lambda : ℝ)
    (hlambda : 0 < lambda) (w : Weight n) (hw : admissible n w) (r₀ : Ranking n) :
    -lambda * Real.log (w r₀) ≤ loss n W lambda w := by
  have hprob_nn : ∀ i j : Fin n,
      0 ≤ -(if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n w i j)) := by
    intro i j
    split_ifs
    · norm_num
    · have hp := prob_pos_and_lt_one w hw i j
      have hlog : Real.log (prob n w i j) ≤ 0 := Real.log_nonpos hp.1.le hp.2.le
      have hW_nn : (0 : ℝ) ≤ (W i j : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hfirst_nn : 0 ≤ -(∑ i : Fin n, ∑ j : Fin n,
      if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n w i j)) := by
    have hsum_nonpos : (∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n w i j)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      have := hprob_nn i j
      linarith
    linarith
  have hprior_term : ∀ r : Ranking n, 0 ≤ -Real.log (w r) := by
    intro r
    have hle1 : w r ≤ 1 := weight_le_one w hw r
    have hlog : Real.log (w r) ≤ 0 := Real.log_nonpos (hw.1 r).le hle1
    linarith
  have hprior_ge : -Real.log (w r₀) ≤ ∑ r : Ranking n, (-Real.log (w r)) :=
    Finset.single_le_sum (fun r _ => hprior_term r) (Finset.mem_univ r₀)
  have hloss_eq : loss n W lambda w =
      (-(∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n w i j))) +
      lambda * ∑ r : Ranking n, (-Real.log (w r)) := by
    simp only [loss, OMA.S_mo_26166.loss, Finset.sum_neg_distrib]
    ring
  rw [hloss_eq]
  have h2 : -lambda * Real.log (w r₀) = lambda * (-Real.log (w r₀)) := by ring
  linarith [mul_le_mul_of_nonneg_left hprior_ge hlambda.le]

private lemma midpoint_admissible {n : ℕ} (w v : Weight n) (hw : admissible n w)
    (hv : admissible n v) :
    admissible n (fun r => (1 / 2 : ℝ) * w r + (1 / 2 : ℝ) * v r) := by
  refine ⟨fun r => by linarith [hw.1 r, hv.1 r], ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw.2, hv.2]
  ring

private lemma prob_midpoint {n : ℕ} (w v : Weight n) (i j : Fin n) :
    prob n (fun r => (1 / 2 : ℝ) * w r + (1 / 2 : ℝ) * v r) i j =
      (1 / 2 : ℝ) * prob n w i j + (1 / 2 : ℝ) * prob n v i j := by
  by_cases hij : i = j
  · subst hij
    simp [prob, OMA.S_mo_26166.prob]
    ring
  · simp only [prob, OMA.S_mo_26166.prob, hij, ↓reduceIte]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma loss_midpoint_lt {n : ℕ} (W : Fin n → Fin n → ℕ) (lambda : ℝ) (hlambda : 0 < lambda)
    (w v : Weight n) (hw : admissible n w) (hv : admissible n v) (hne : v ≠ w) :
    loss n W lambda (fun r => (1 / 2 : ℝ) * w r + (1 / 2 : ℝ) * v r) <
      (1 / 2 : ℝ) * loss n W lambda w + (1 / 2 : ℝ) * loss n W lambda v := by
  let u : Weight n := fun r => (1 / 2 : ℝ) * w r + (1 / 2 : ℝ) * v r
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn
  have hprob_le : ∀ i j : Fin n,
      (1 / 2 : ℝ) * Real.log (prob n w i j) + (1 / 2 : ℝ) * Real.log (prob n v i j) ≤
        Real.log (prob n u i j) := by
    intro i j
    rw [prob_midpoint]
    have hpw := (prob_pos_and_lt_one w hw i j).1
    have hpv := (prob_pos_and_lt_one v hv i j).1
    simpa [smul_eq_mul] using hconc.2 hpw hpv hhalf_pos.le hhalf_pos.le hhalf_sum
  have hlik_le :
      -(∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n u i j)) ≤
      (1 / 2 : ℝ) * (-(∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n w i j))) +
      (1 / 2 : ℝ) * (-(∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n v i j))) := by
    have hterm : ∀ i j : Fin n,
        (1 / 2 : ℝ) * (if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n w i j)) +
        (1 / 2 : ℝ) * (if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n v i j)) ≤
        (if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n u i j)) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        have hW_nn : (0 : ℝ) ≤ (W i j : ℝ) := Nat.cast_nonneg _
        have hle := mul_le_mul_of_nonneg_left (hprob_le i j) hW_nn
        linarith
    have hsum :
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n w i j)) +
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n v i j)) ≤
        (∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n u i j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hterm i j
    linarith
  have hlog_le : ∀ r : Ranking n,
      (1 / 2 : ℝ) * Real.log (w r) + (1 / 2 : ℝ) * Real.log (v r) ≤ Real.log (u r) := by
    intro r
    simpa [u, smul_eq_mul] using
      hconc.2 (hw.1 r) (hv.1 r) hhalf_pos.le hhalf_pos.le hhalf_sum
  have hex_r0 : ∃ r₀ : Ranking n, w r₀ ≠ v r₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun r => (h r).symm)
  rcases hex_r0 with ⟨r₀, hr₀⟩
  have hlog_lt :
      (1 / 2 : ℝ) * Real.log (w r₀) + (1 / 2 : ℝ) * Real.log (v r₀) < Real.log (u r₀) := by
    simpa [u, smul_eq_mul] using
      strictConcaveOn_log_Ioi.2 (hw.1 r₀) (hv.1 r₀) hr₀ hhalf_pos hhalf_pos hhalf_sum
  have hprior_lt :
      (1 / 2 : ℝ) * ∑ r : Ranking n, Real.log (w r) +
        (1 / 2 : ℝ) * ∑ r : Ranking n, Real.log (v r) <
      ∑ r : Ranking n, Real.log (u r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun r _ => hlog_le r) ⟨r₀, Finset.mem_univ r₀, hlog_lt⟩
  simp only [loss, OMA.S_mo_26166.loss]
  have hmul_lt := mul_lt_mul_of_pos_left hprior_lt hlambda
  linarith

private lemma prove_main : ∀ (n : ℕ) (W : Fin n → Fin n → ℕ) (lambda : ℝ),
    0 < lambda → ∃ w : Weight n,
      admissible n w ∧
      (∀ v : Weight n, admissible n v → loss n W lambda w ≤ loss n W lambda v) ∧
      (∀ v : Weight n, admissible n v → loss n W lambda v = loss n W lambda w → v = w) ∧
      (∀ i j : Fin n, 0 < prob n w i j ∧ prob n w i j < 1 ∧
        prob n w i j + prob n w j i = 1) ∧
      (∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i →
        1 ≤ prob n w i j + prob n w j k + prob n w k i ∧
        prob n w i j + prob n w j k + prob n w k i ≤ 2) := by
  intro n W lambda hlambda
  let N : ℕ := Fintype.card (Ranking n)
  have hN_pos : 0 < N := Fintype.card_pos
  let v₀ : Weight n := fun _ => (N : ℝ)⁻¹
  have hv₀_adm : admissible n v₀ := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [v₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    exact mul_inv_cancel₀ hN_ne
  let B : ℝ := loss n W lambda v₀
  let eps : ℝ := min ((N : ℝ)⁻¹ / 2) (Real.exp (-B / lambda) / 2)
  have heps_pos : 0 < eps := by positivity
  let K : Set (Weight n) := {v | (∀ r, eps ≤ v r) ∧ Finset.univ.sum v = 1}
  have hv₀_mem : v₀ ∈ K := by
    refine ⟨fun r => ?_, hv₀_adm.2⟩
    have h1 : eps ≤ (N : ℝ)⁻¹ / 2 := min_le_left _ _
    have h2 : (N : ℝ)⁻¹ / 2 ≤ (N : ℝ)⁻¹ := half_le_self (by positivity)
    have : 0 ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  have hK_ne : K.Nonempty := ⟨v₀, hv₀_mem⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {v : Weight n | ∀ r, eps ≤ v r} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_Ici.preimage (continuous_apply r)
    have h2 : IsClosed {v : Weight n | Finset.univ.sum v = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun r _ => continuous_apply r) continuous_const
    exact h1.inter h2
  have hK_sub_box : K ⊆ Set.univ.pi (fun _ : Ranking n => Set.Icc 0 1) := by
    intro v hv r _
    have hadm : admissible n v := ⟨fun s => lt_of_lt_of_le heps_pos (hv.1 s), hv.2⟩
    exact ⟨(hadm.1 r).le, weight_le_one v hadm r⟩
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ : Ranking n => isCompact_Icc).of_isClosed_subset hK_closed hK_sub_box
  have hloss_cont : ContinuousOn (loss n W lambda) K := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.neg ?_
      refine continuousOn_finsetSum Finset.univ fun i _ =>
        continuousOn_finsetSum Finset.univ fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
        exact continuousOn_const
      · simp only [hij, ↓reduceIte]
        refine continuousOn_const.mul ?_
        have hprob_cont : Continuous fun v : Weight n => prob n v i j := by
          simp only [prob, OMA.S_mo_26166.prob, hij, ↓reduceIte]
          exact continuous_finsetSum _ fun r _ => continuous_apply r
        refine Real.continuousOn_log.comp hprob_cont.continuousOn fun v hv => ?_
        have hadm : admissible n v := ⟨fun s => lt_of_lt_of_le heps_pos (hv.1 s), hv.2⟩
        exact (prob_pos_and_lt_one v hadm i j).1.ne'
    · refine continuousOn_const.mul ?_
      refine continuousOn_finsetSum Finset.univ fun r _ => ?_
      exact Real.continuousOn_log.comp (continuous_apply r).continuousOn fun v hv =>
        (lt_of_lt_of_le heps_pos (hv.1 r)).ne'
  rcases hK_compact.exists_isMinOn hK_ne hloss_cont with ⟨w, hwK, hw_min⟩
  have hw_adm : admissible n w := ⟨fun r => lt_of_lt_of_le heps_pos (hwK.1 r), hwK.2⟩
  have hw_global : ∀ v : Weight n, admissible n v → loss n W lambda w ≤ loss n W lambda v := by
    intro v hv
    by_cases hvB : loss n W lambda v ≤ B
    · have hvK : v ∈ K := by
        refine ⟨fun r => ?_, hv.2⟩
        have h1 : -lambda * Real.log (v r) ≤ B :=
          (loss_ge_neg_lambda_log W lambda hlambda v hv r).trans hvB
        have h2 : -B / lambda ≤ Real.log (v r) := by
          rw [div_le_iff₀ hlambda]
          linarith
        have hexp : Real.exp (-B / lambda) ≤ v r := by
          calc Real.exp (-B / lambda) ≤ Real.exp (Real.log (v r)) := Real.exp_le_exp.mpr h2
            _ = v r := Real.exp_log (hv.1 r)
        have heps_le : eps ≤ Real.exp (-B / lambda) := by
          have : eps ≤ Real.exp (-B / lambda) / 2 := min_le_right _ _
          linarith [Real.exp_pos (-B / lambda)]
        exact heps_le.trans hexp
      exact hw_min hvK
    · have hv_gt : B < loss n W lambda v := lt_of_not_ge hvB
      exact (hw_min hv₀_mem).trans hv_gt.le
  have hw_uniq : ∀ v : Weight n, admissible n v →
      loss n W lambda v = loss n W lambda w → v = w := by
    intro v hv hveq
    by_contra hne
    let u := fun r => (1 / 2 : ℝ) * w r + (1 / 2 : ℝ) * v r
    have hu_adm : admissible n u := midpoint_admissible w v hw_adm hv
    have hu_lt := loss_midpoint_lt W lambda hlambda w v hw_adm hv hne
    have hle := hw_global u hu_adm
    linarith
  refine ⟨w, hw_adm, hw_global, hw_uniq, ?_, ?_⟩
  · intro i j
    have hp := prob_pos_and_lt_one w hw_adm i j
    exact ⟨hp.1, hp.2, prob_add_swap w hw_adm i j⟩
  · intro i j k hij hjk hki
    exact triangle_ineq w hw_adm i j k hij hjk hki

end OMA.P_mo_26166

/-- Proves existence and uniqueness of the optimal Dirichlet-regularized ranking weights `w`
and verifies that the induced pairwise probabilities satisfy `0 < Pᵢⱼ < 1`, `Pᵢⱼ + Pⱼᵢ = 1`,
and `1 ≤ Pᵢⱼ + Pⱼₖ + Pₖᵢ ≤ 2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_26166.main :=
  OMA.P_mo_26166.prove_main
