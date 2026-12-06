import OMAStatements.S_mo_351318

/-!
# Proof of MathOverflow 351318

Let `E : Matrix (Fin m) (Fin n) ℝ`, `f : Fin m → ℝ`, and `a b : Fin n → ℝ` with `a i > 0`
and nonempty feasible set `{x | Feasible E f x}`.

1. Because `objective a b x = ∑ i, (a i * (x i - b i / a i)^2 - (b i)^2 / a i)` is coercive
   and continuous on the closed feasible set, a global minimizer `x₀` exists by compactness
   of a bounded sublevel slice.
2. Any feasible global minimizer `x` satisfies `Candidate E f a b x`: for every feasible
   face direction `v` (`E *ᵥ v = 0` and `x i = 0 → v i = 0`), small perturbations `x + t • v`
   remain feasible, forcing `linearChange a b x v = 0`.
3. Any two `Candidate` points with the same support `{i | x i ≠ 0}` satisfy
   `linearChange a b x (x - y) = linearChange a b y (x - y) = 0`, whose difference is
   `∑ i, 2 * a i * (x i - y i)^2 = 0`, giving `x = y`. Hence `{x | Candidate E f a b x}` injects
   into `Finset (Fin n)` and is finite.
4. Consequently, global minimizers over `Feasible` coincide with minimizers over `Candidate`.
-/

namespace OMA.S_mo_351318_proof

open scoped BigOperators
open OMA.S_mo_351318

private lemma objective_sub_eq {n : ℕ} (a b x y : Fin n → ℝ) :
    objective a b y - objective a b x =
      linearChange a b x (y - x) + ∑ i, a i * (y i - x i) ^ 2 := by
  simp only [objective, linearChange, Pi.sub_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma feasible_isClosed {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) :
    IsClosed {x : Fin n → ℝ | Feasible E f x} := by
  have h1 : IsClosed {x : Fin n → ℝ | E.mulVec x = f} := by
    have hcont : Continuous (fun x : Fin n → ℝ => E.mulVec x) := by
      rw [continuous_pi_iff]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact isClosed_singleton.preimage hcont
  have h2 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    have heq : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x | 0 ≤ x i} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact h1.inter h2

private lemma exists_feasible_minimizer {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hfeas : ∃ x, Feasible E f x) :
    ∃ x, Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  let M : ℝ := objective a b x₀ + ∑ i, (b i) ^ 2 / a i
  let termBound : Fin n → ℝ := fun i => 1 + max 0 M / a i + |b i / a i|
  have hterm_nonneg : ∀ i, 0 ≤ termBound i := fun i => by
    have h1 : 0 ≤ max 0 M / a i := div_nonneg (le_max_left 0 M) (ha i).le
    have h2 : 0 ≤ |b i / a i| := abs_nonneg _
    dsimp only [termBound]
    linarith
  let C : ℝ := 1 + ∑ i, termBound i
  have hC_pos : 0 ≤ C := by
    have hsum : 0 ≤ ∑ i, termBound i := Finset.sum_nonneg fun i _ => hterm_nonneg i
    linarith
  have hbound : ∀ x : Fin n → ℝ, objective a b x ≤ objective a b x₀ →
      x ∈ Metric.closedBall (0 : Fin n → ℝ) C := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC_pos]
    intro i
    have hsq : ∀ j, a j * (x j - b j / a j) ^ 2 =
        (a j * (x j) ^ 2 - 2 * b j * x j) + (b j) ^ 2 / a j := by
      intro j
      have haj : a j ≠ 0 := (ha j).ne'
      field_simp
      ring
    have hsum_sq : ∑ j, a j * (x j - b j / a j) ^ 2 = objective a b x + ∑ j, (b j) ^ 2 / a j := by
      simp only [hsq, Finset.sum_add_distrib, objective]
    have hterm_le : a i * (x i - b i / a i) ^ 2 ≤ M := by
      have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ a j * (x j - b j / a j) ^ 2 := fun j _ =>
        mul_nonneg (ha j).le (sq_nonneg _)
      have hsingle : a i * (x i - b i / a i) ^ 2 ≤ ∑ j, a j * (x j - b j / a j) ^ 2 :=
        Finset.single_le_sum hnonneg (Finset.mem_univ i)
      linarith [hsingle, hsum_sq]
    have hsq_le : (x i - b i / a i) ^ 2 ≤ max 0 M / a i := by
      rw [le_div_iff₀ (ha i)]
      calc (x i - b i / a i) ^ 2 * a i = a i * (x i - b i / a i) ^ 2 := by ring
        _ ≤ M := hterm_le
        _ ≤ max 0 M := le_max_right 0 M
    have habs_diff : |x i - b i / a i| ≤ 1 + (x i - b i / a i) ^ 2 := by
      nlinarith [abs_nonneg (x i - b i / a i), sq_abs (x i - b i / a i)]
    have hxi : ‖x i‖ ≤ termBound i := by
      rw [Real.norm_eq_abs]
      have htri : |x i| ≤ |x i - b i / a i| + |b i / a i| := by
        simpa [sub_add_cancel] using abs_add_le (x i - b i / a i) (b i / a i)
      dsimp only [termBound]
      linarith
    have hsingle_C : termBound i ≤ ∑ j, termBound j :=
      Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ i)
    linarith
  let K : Set (Fin n → ℝ) := {x | Feasible E f x} ∩ Metric.closedBall (0 : Fin n → ℝ) C
  have hK_compact : IsCompact K := (isCompact_closedBall 0 C).inter_left (feasible_isClosed E f)
  have hK_nonempty : K.Nonempty := ⟨x₀, hx₀, hbound x₀ le_rfl⟩
  have hcont : ContinuousOn (objective a b) K := by
    have h : Continuous (objective a b) := by
      unfold objective
      fun_prop
    exact h.continuousOn
  obtain ⟨x, hxK, hmin⟩ := hK_compact.exists_isMinOn hK_nonempty hcont
  refine ⟨x, hxK.1, fun y hy => ?_⟩
  by_cases hle : objective a b y ≤ objective a b x₀
  · exact hmin ⟨hy, hbound y hle⟩
  · have hxle : objective a b x ≤ objective a b x₀ := hmin ⟨hx₀, hbound x₀ le_rfl⟩
    linarith

private lemma candidate_of_minimizer {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b x : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hmin : Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y) :
    Candidate E f a b x := by
  refine ⟨hmin.1, fun v hv0 hsupp => ?_⟩
  by_contra hL
  let M : ℝ := 1 + ∑ i, if x i = 0 then 0 else |v i| / x i
  have hM_ge1 : 1 ≤ M := by
    have hsum : 0 ≤ ∑ i, if x i = 0 then 0 else |v i| / x i := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs with hxi
      · exact le_rfl
      · exact div_nonneg (abs_nonneg _) (hmin.1.2 i)
    linarith
  have hM_pos : 0 < M := by linarith
  have hstep_le : ∀ i, |v i| ≤ M * x i := by
    intro i
    by_cases hxi : x i = 0
    · rw [hsupp i hxi, hxi, abs_zero, mul_zero]
    · have hxpos : 0 < x i := lt_of_le_of_ne (hmin.1.2 i) (Ne.symm hxi)
      have hterm : (if x i = 0 then 0 else |v i| / x i) ≤
          ∑ j, if x j = 0 then 0 else |v j| / x j :=
        Finset.single_le_sum (f := fun j => if x j = 0 then 0 else |v j| / x j) (fun j _ => by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (abs_nonneg _) (hmin.1.2 j)) (Finset.mem_univ i)
      rw [if_neg hxi] at hterm
      have hdiv : |v i| / x i ≤ M := by linarith
      exact (div_le_iff₀ hxpos).mp hdiv
  let L : ℝ := linearChange a b x v
  let Q : ℝ := ∑ i, a i * (v i) ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
  let D : ℝ := M * |L| + 2 * Q + 1
  have hD_pos : 0 < D := by positivity
  let t : ℝ := -L / D
  have ht_abs : |t| * M ≤ 1 := by
    rw [show t = -L / D from rfl, abs_div, abs_neg]
    have h1 : |L| * M ≤ D := by
      dsimp only [D]
      nlinarith [abs_nonneg L]
    rw [div_mul_eq_mul_div, abs_of_pos hD_pos, div_le_one hD_pos]
    exact h1
  let y : Fin n → ℝ := x + t • v
  have hy_feas : Feasible E f y := by
    refine ⟨?_, fun i => ?_⟩
    · change E.mulVec (x + t • v) = f
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hmin.1.1, hv0, smul_zero, add_zero]
    · change 0 ≤ x i + t * v i
      have htv : |t * v i| ≤ x i := by
        rw [abs_mul]
        calc |t| * |v i| ≤ |t| * (M * x i) := mul_le_mul_of_nonneg_left (hstep_le i) (abs_nonneg t)
          _ = (|t| * M) * x i := by ring
          _ ≤ 1 * x i := mul_le_mul_of_nonneg_right ht_abs (hmin.1.2 i)
          _ = x i := one_mul _
      linarith [neg_abs_le (t * v i)]
  have hobj_ge : 0 ≤ objective a b y - objective a b x := sub_nonneg.mpr (hmin.2 y hy_feas)
  have hdiff : objective a b y - objective a b x = t * L + t ^ 2 * Q := by
    rw [objective_sub_eq]
    have hyx : y - x = t • v := add_sub_cancel_left x (t • v)
    rw [hyx]
    have hyi : ∀ i, y i - x i = t * v i := fun i => by dsimp only [y]; simp
    simp only [L, Q, linearChange, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hyi]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; ring
    · refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hneg_diff : t * L + t ^ 2 * Q < 0 := by
    have heq : t * L + t ^ 2 * Q = (L ^ 2 / D ^ 2) * (Q - D) := by
      dsimp only [t]
      field_simp [hD_pos.ne']
      ring
    rw [heq]
    have hL2 : 0 < L ^ 2 / D ^ 2 := div_pos (sq_pos_of_ne_zero hL) (sq_pos_of_ne_zero hD_pos.ne')
    have hQD : Q - D < 0 := by
      dsimp only [D]
      nlinarith [mul_nonneg hM_pos.le (abs_nonneg L)]
    exact mul_neg_of_pos_of_neg hL2 hQD
  linarith

private lemma candidate_inj_supp {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    Set.InjOn (fun x : Fin n → ℝ => Finset.univ.filter fun i => x i ≠ 0)
      {x | Candidate E f a b x} := by
  intro x hx y hy hsupp
  let v : Fin n → ℝ := x - y
  have hv0 : E.mulVec v = 0 := by
    dsimp only [v]
    rw [Matrix.mulVec_sub, hx.1.1, hy.1.1, sub_self]
  have hvx : ∀ i, x i = 0 → v i = 0 := by
    intro i hxi
    have hyi : y i = 0 := by
      have h := Finset.ext_iff.mp hsupp i
      simpa [hxi] using h
    simp [v, hxi, hyi]
  have hvy : ∀ i, y i = 0 → v i = 0 := by
    intro i hyi
    have hxi : x i = 0 := by
      have h := Finset.ext_iff.mp hsupp i
      simpa [hyi] using h
    simp [v, hxi, hyi]
  have hLx : linearChange a b x v = 0 := hx.2 v hv0 hvx
  have hLy : linearChange a b y v = 0 := hy.2 v hv0 hvy
  have hdiff : ∑ i, 2 * a i * (x i - y i) ^ 2 = 0 := by
    calc ∑ i, 2 * a i * (x i - y i) ^ 2
        = linearChange a b x v - linearChange a b y v := by
            simp only [linearChange, v, Pi.sub_apply, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = 0 := by rw [hLx, hLy, sub_zero]
  have hzero : ∀ i ∈ Finset.univ, 2 * a i * (x i - y i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (by norm_num) (ha i).le) (sq_nonneg _))).mp hdiff
  ext i
  have hi := hzero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h2a | hsq
  · exfalso; linarith [ha i]
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma main_proof : type_of% @OMA.S_mo_351318.main := by
  intro m n E f a b ha hfeas
  obtain ⟨x₀, hx₀_feas, hx₀_min⟩ := exists_feasible_minimizer E f a b ha hfeas
  have hx₀_cand : Candidate E f a b x₀ := candidate_of_minimizer E f a b x₀ ha ⟨hx₀_feas, hx₀_min⟩
  have hfin : {x | Candidate E f a b x}.Finite :=
    Set.Finite.of_finite_image (Set.toFinite _) (candidate_inj_supp E f a b ha)
  refine ⟨⟨x₀, hx₀_cand⟩, hfin, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨candidate_of_minimizer E f a b x ha hx, fun y hy => hx.2 y hy.1⟩
  · intro hx
    refine ⟨hx.1.1, fun y hy => ?_⟩
    exact le_trans (hx.2 x₀ hx₀_cand) (hx₀_min y hy)

end OMA.S_mo_351318_proof

open OMA.S_mo_351318_proof in
theorem OMA.solution : type_of% @OMA.S_mo_351318.main := main_proof
