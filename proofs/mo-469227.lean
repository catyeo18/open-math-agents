import OMAStatements.S_mo_469227
import Mathlib

open Filter Set Metric MeasureTheory MeromorphicOn
open scoped BigOperators Topology

namespace OMA.S_mo_469227

private theorem order_not_top {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hn : F ≠ fun _ => 0) (w : ℂ) :
    analyticOrderAt F w ≠ ⊤ := by
  intro h
  apply hn
  exact (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w hF.analyticAt).mp h

private theorem order_positive {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hn : F ≠ fun _ => 0) {w : ℂ} (hw : F w = 0) :
    0 < analyticOrderNatAt F w := by
  apply ENat.toNat_pos
  · exact (hF.analyticAt w).analyticOrderAt_eq_zero.not.mpr (by simp [hw])
  · exact order_not_top hF hn w

private theorem divisor_is_order {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hn : F ≠ fun _ => 0) {s : Set ℂ} {w : ℂ} (hw : w ∈ s) :
    divisor F s w = (analyticOrderNatAt F w : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hF.analyticAt z) hw]
  have h := Nat.cast_analyticOrderNatAt (order_not_top hF hn w)
  rw [← h]
  simp

private theorem finite_bounded_indices {F : ℂ → ℂ} {z : ℕ → ℂ}
    (hF : Differentiable ℂ F) (hn : F ≠ fun _ => 0) (hz : Function.Injective z)
    (hfz : ∀ n, F (z n) = 0) (R : ℝ) :
    {n | ‖z n‖ ≤ R}.Finite := by
  let D := divisor F (closedBall (0 : ℂ) R)
  refine ((D.finiteSupport (isCompact_closedBall _ _)).preimage hz.injOn).subset ?_
  intro n hn'
  have hb : z n ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall, dist_zero_right] using hn'
  change D (z n) ≠ 0
  rw [show D (z n) = _ from divisor_is_order hF hn hb]
  exact_mod_cast (order_positive hF hn (hfz n)).ne'

/-- Jensen's formula gives a linear bound for the number of zeros counted with order. -/
private theorem weighted_count {F : ℂ → ℂ} {z : ℕ → ℂ}
    (hF : Differentiable ℂ F) (hn : F ≠ fun _ => 0) (hz : Function.Injective z)
    (hbound : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ w, ‖F w‖ ≤ C * Real.exp (A*‖w‖)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 1 ≤ R → ∀ s : Finset ℕ,
      (∀ n ∈ s, ‖z n‖ ≤ R) → ∑ n ∈ s, (analyticOrderNatAt F (z n) : ℝ) ≤ K*R := by
  classical
  obtain ⟨C,A,hC,hA,h⟩ := hbound
  have hNonzero : ∃ w, F w ≠ 0 := by
    by_contra! h'
    exact hn (funext h')
  obtain ⟨c,hc⟩ := hNonzero
  let B := 1 + ‖c‖
  let E := Real.log (C+1) - Real.log ‖F c‖
  have hB : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg c]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1+(|E|+3*A*B)/Real.log 2, by positivity, ?_⟩
  intro R hR s hs
  let r := B*R
  let M := (C+1)*Real.exp (3*A*r)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hB hR
  have hc' : ‖c‖ ≤ r := by
    have hm := le_mul_of_one_le_right (show 0 ≤ B by positivity) hR
    dsimp [B] at hm
    linarith
  have hM : 1 ≤ M := by
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    exact Real.one_le_exp_iff.mpr (by positivity)
  have he : ∀ w ∈ sphere c |2*r|, ‖F w‖ ≤ M := by
    intro w hw
    have hdist : ‖w-c‖ = 2*r := by
      simpa [mem_sphere, dist_eq_norm, abs_of_nonneg (by positivity : 0 ≤ 2*r)] using hw
    have hnorm : ‖w‖ ≤ 3*r := by
      calc
        ‖w‖ = ‖(w-c)+c‖ := by rw [sub_add_cancel]
        _ ≤ ‖w-c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 3*r := by rw [hdist]; linarith
    apply (h w).trans
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le (by linarith)
  let D := divisor F (closedBall c r)
  have hpolys (i : ℕ) (hi : i ∈ s) : D (z i) = (analyticOrderNatAt F (z i) : ℤ) := by
    apply divisor_is_order hF hn
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    apply (norm_sub_le (z i) c).trans
    have hi' := hs i hi
    calc
      ‖z i‖ + ‖c‖ ≤ R + ‖c‖ := by linarith
      _ ≤ r := by dsimp [r,B]; nlinarith [mul_nonneg (norm_nonneg c) (show 0 ≤ R-1 by linarith)]
  have hsum : (∑ i ∈ s, (analyticOrderNatAt F (z i) : ℝ)) ≤
      (∑ᶠ w, D w : ℤ) := by
    have hdf := D.finiteSupport (isCompact_closedBall c r)
    let S := s.image z ∪ hdf.toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · have hi : (∑ i ∈ s, (analyticOrderNatAt F (z i) : ℤ)) ≤ ∑ w ∈ S, D w := by
        calc
          (∑ i ∈ s, (analyticOrderNatAt F (z i) : ℤ)) = ∑ i ∈ s, D (z i) :=
            Finset.sum_congr rfl fun i hi => (hpolys i hi).symm
          _ = ∑ w ∈ s.image z, D w := (Finset.sum_image hz.injOn).symm
          _ ≤ ∑ w ∈ S, D w :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ =>
              (show 0 ≤ D from MeromorphicOn.AnalyticOnNhd.divisor_nonneg (fun x _ => hF.analyticAt x)) w
      exact_mod_cast hi
    · intro w hw
      exact Finset.mem_union_right _ (hdf.mem_toFinset.mpr hw)
  have hj := (show AnalyticOnNhd ℂ F (closedBall c |2*r|) from fun x _ => hF.analyticAt x).sum_divisor_le
    (show 0 < |r| by simpa [abs_of_nonneg (by linarith : 0 ≤ r)] using (show 0 < r by linarith))
    (show |r| < |2*r| by rw [abs_of_nonneg (by linarith : 0≤r),abs_of_nonneg (by linarith : 0≤2*r)]; linarith)
    hM hc he
  rw [abs_of_nonneg (by linarith : 0≤r)] at hj
  have het : (2*r)/r = 2 := by field_simp
  have hlog : Real.log (M / ‖F c‖) = E+3*A*r := by
    rw [Real.log_div (by positivity : M ≠ 0) (norm_ne_zero_iff.mpr hc)]
    dsimp [M,E]
    rw [Real.log_mul (by linarith : C+1 ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [het,hlog] at hj
  apply hsum.trans (hj.trans ?_)
  apply (div_le_iff₀ hL).mpr
  field_simp
  dsimp [r]
  nlinarith [le_abs_self E, mul_nonneg (abs_nonneg E) (show 0≤R-1 by linarith)]

private theorem radius_sqrt {n : ℕ} : Real.sqrt ((4 : ℝ)^n) = (2 : ℝ)^n := by
  rw [show (4 : ℝ)^n = ((2 : ℝ)^n)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    Real.sqrt_sq (by positivity)]

/-- Summing over geometric annuli turns linear zero counting into a summable tail. -/
private theorem summable_weighted_inverse {z : ℕ → ℂ} {m : ℕ → ℝ} {K : ℝ}
    (hK : 0 < K) (hm : ∀ n, 0 ≤ m n)
    (hc : ∀ (R : ℝ), 1 ≤ R → ∀ s : Finset ℕ,
      (∀ n ∈ s, ‖z n‖ ≤ R) → ∑ n ∈ s, m n ≤ K*R) :
    Summable (fun n => m n / (max 1 ‖z n‖ * Real.sqrt (max 1 ‖z n‖))) := by
  classical
  let rad (n : ℕ) := max 1 ‖z n‖
  let cost (n : ℕ) := m n / (rad n*Real.sqrt (rad n))
  have hr (n : ℕ) : 1 ≤ rad n := le_max_left _ _
  have hp (n : ℕ) : 0 < rad n := (zero_lt_one' ℝ).trans_le (hr n)
  have hnon (n) : 0 ≤ cost n := div_nonneg (hm n) (by positivity)
  have norm_le_rad (i : ℕ) : ‖z i‖ ≤ rad i := le_max_right _ _
  change Summable cost
  apply summable_of_sum_le (c := 9*K) hnon
  intro s
  have hseries := hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have htsum : (∑' j : ℕ, (1/2 : ℝ)^j) = 2 := by
    rw [hseries.tsum_eq]
    norm_num
  have coeff_bound : ∀ k : ℕ,
      ∑ i ∈ s.filter (fun n => rad n ≤ (4 : ℝ)^k), cost i
        ≤ K + 4*K*(∑ j ∈ Finset.range k, (1/2 : ℝ)^j) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      calc
        (∑ i ∈ s.filter (fun n => rad n ≤ 1), cost i) =
            ∑ i ∈ s.filter (fun n => rad n ≤ 1), m i := by
          apply Finset.sum_congr rfl
          intro i hi
          have he := le_antisymm (Finset.mem_filter.mp hi).2 (hr i)
          simp [cost, he]
        _ ≤ K := by
          simpa using hc 1 le_rfl _ (fun i hi =>
            (norm_le_rad i).trans (Finset.mem_filter.mp hi).2)
    | succ k ih =>
      let small := s.filter fun i => rad i ≤ (4 : ℝ)^k
      let large := (s.filter fun i => rad i ≤ (4 : ℝ)^(k+1)).filter
        fun i => ¬rad i ≤ (4 : ℝ)^k
      have hle : (4 : ℝ)^k ≤ (4 : ℝ)^(k+1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
      have hsmall : ((s.filter fun n => rad n ≤ (4 : ℝ)^(k+1)).filter
          fun n => rad n ≤ (4 : ℝ)^k) = small := by
        ext i
        simp only [small, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hle⟩,h.2⟩⟩
      have hsplit : (∑ i ∈ s.filter (fun n => rad n ≤ (4 : ℝ)^(k+1)), cost i) =
          (∑ i ∈ small, cost i)+(∑ i ∈ large, cost i) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (s := s.filter fun n => rad n ≤ (4 : ℝ)^(k+1)) (p := fun n => rad n ≤ (4 : ℝ)^k), hsmall]
      have hp4 : 1 ≤ (4 : ℝ)^(k+1) := one_le_pow₀ (by norm_num)
      have hc' : (∑ i ∈ large, m i) ≤ K*(4 : ℝ)^(k+1) := hc _ hp4 _ fun i hi =>
        (norm_le_rad i).trans (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hden : 0 < (4 : ℝ)^k*(2 : ℝ)^k := by positivity
      have hterm (i : ℕ) (hi : i ∈ large) :
          cost i ≤ m i/((4 : ℝ)^k*(2 : ℝ)^k) := by
        have hz' : (4 : ℝ)^k ≤ rad i := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
        have he := Real.sqrt_le_sqrt hz'
        rw [radius_sqrt] at he
        exact div_le_div_of_nonneg_left (hm i) hden
          (mul_le_mul hz' he (by positivity) (hp i).le)
      have hb : (∑ i ∈ large, cost i) ≤ 4*K*(1/2 : ℝ)^k := by
        calc
          (∑ i ∈ large, cost i) ≤ ∑ i ∈ large, m i/((4 : ℝ)^k*(2 : ℝ)^k) :=
            Finset.sum_le_sum hterm
          _ = (∑ i ∈ large, m i)/((4 : ℝ)^k*(2 : ℝ)^k) := by rw [Finset.sum_div]
          _ ≤ (K*(4 : ℝ)^(k+1))/((4 : ℝ)^k*(2 : ℝ)^k) := by gcongr
          _ = _ := by rw [pow_succ, div_pow, one_pow]; field_simp
      rw [hsplit,Finset.sum_range_succ,mul_add,← add_assoc]
      exact add_le_add ih hb
  have hsr (i : ℕ) (hi : i ∈ s) : rad i ≤ ∑ j ∈ s, rad j :=
    Finset.single_le_sum (fun j _ => (hp j).le) hi
  have hh : ∀ᶠ k : ℕ in atTop, (∑ j ∈ s, rad j) < (4 : ℝ)^k :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ)<4)).eventually
      (eventually_gt_atTop _)
  obtain ⟨k,hk⟩ := hh.exists
  have hf : s.filter (fun n => rad n ≤ (4 : ℝ)^k) = s :=
    Finset.filter_true_of_mem fun i hi => (hsr i hi).trans hk.le
  have hk' := coeff_bound k
  rw [hf] at hk'
  have hgs := hseries.summable.sum_le_tsum (Finset.range k) (fun _ _ => by positivity)
  rw [htsum] at hgs
  nlinarith

private theorem eventually_outside {z : ℕ → ℂ} (h : ∀ R : ℝ, {n | ‖z n‖ ≤ R}.Finite)
    (R : ℝ) : ∀ᶠ n in atTop, R < ‖z n‖ := by
  classical
  let s := (h R).toFinset
  refine Filter.eventually_atTop.mpr ⟨s.sup id+1, ?_⟩
  intro n hn
  by_contra! hle
  have hn' : n ∈ s := (h R).mem_toFinset.mpr hle
  have hs : n ≤ s.sup id := Finset.le_sup (f := id) hn'
  omega

private theorem sqrt_le_self_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    Real.sqrt r ≤ r := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ r)
  have hsp := Real.sqrt_nonneg r
  nlinarith [mul_nonneg (show 0≤r-1 by linarith) (show 0≤r by linarith)]

private theorem inverse_square_summable {z : ℕ → ℂ} {m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n)
    (hs : Summable (fun n => m n / (max 1 ‖z n‖*Real.sqrt (max 1 ‖z n‖)))) :
    Summable (fun n => m n / (max 1 ‖z n‖)^2) := by
  apply hs.of_nonneg_of_le (fun n => div_nonneg (hm n) (by positivity))
  intro n
  have hr : 1 ≤ max 1 ‖z n‖ := le_max_left _ _
  have hs : 0 < Real.sqrt (max 1 ‖z n‖) := Real.sqrt_pos.2 (by linarith)
  apply div_le_div_of_nonneg_left (hm n) (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hr) (by positivity)

private theorem shifted_inverse_square_summable {z w : ℕ → ℂ} {m : ℕ → ℝ} {M : ℝ}
    (hm : ∀ n, 0 ≤ m n) (hM : 0 ≤ M) (hw : ∀ n, ‖w n-z n‖ ≤ M)
    (hs : Summable (fun n => m n / (max 1 ‖z n‖)^2)) :
    Summable (fun n => m n / (max 1 ‖w n‖)^2) := by
  refine (hs.mul_left ((1+M)^2)).of_nonneg_of_le (fun n => div_nonneg (hm n) (by positivity)) ?_
  intro n
  let a := max 1 ‖z n‖
  let b := max 1 ‖w n‖
  have h₁ : 1 ≤ b := le_max_left _ _
  have hb : ‖w n‖ ≤ b := le_max_right _ _
  have ha : 0 < a := by positivity
  have ha' : a ≤ (1+M)*b := by
    apply max_le (by nlinarith)
    have ht := norm_sub_le (w n) (w n-z n)
    have hcomp : w n-(w n-z n) = z n := by ring
    rw [hcomp] at ht
    nlinarith [mul_nonneg hM (show 0≤b-1 by linarith), hw n]
  have hsq : a^2 ≤ (1+M)^2*b^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha.le ha' 2
  change m n/b^2 ≤ (1+M)^2*(m n/a^2)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsq (hm n)]

/-- The primary factor is linear at its zero, including when that zero is the origin. -/
private noncomputable def linearFactor (a x : ℂ) : ℂ :=
  if a = 0 then x else 1-x/a

private noncomputable def primaryFactor (a x : ℂ) : ℂ :=
  linearFactor a x * Complex.exp (x/a)

private theorem linear_analytic (a x : ℂ) : AnalyticAt ℂ (linearFactor a) x := by
  unfold linearFactor
  by_cases h : a=0 <;> simp only [h,if_true,if_false] <;> fun_prop

private theorem primary_analytic (a x : ℂ) : AnalyticAt ℂ (primaryFactor a) x :=
  (linear_analytic a x).mul (by fun_prop)

private theorem linear_eq_zero {a x : ℂ} : linearFactor a x = 0 ↔ x=a := by
  by_cases h : a=0
  · simp [linearFactor,h]
  · rw [linearFactor,if_neg h,sub_eq_zero,eq_comm,div_eq_iff h]
    simp

private theorem primary_eq_zero {a x : ℂ} : primaryFactor a x = 0 ↔ x=a := by
  simp only [primaryFactor,mul_eq_zero,Complex.exp_ne_zero,or_false,linear_eq_zero]

private theorem small_primary {a x : ℂ} (ha : a≠0) (hx : ‖x/a‖ ≤ 1) :
    ‖primaryFactor a x - 1‖ ≤ 3 * ‖x/a‖^2 := by
  simp only [primaryFactor,linearFactor,if_neg ha]
  let y := x/a
  have he : (1-y)*Complex.exp y-1 = (Complex.exp y - 1-y) - y*(Complex.exp y-1) := by ring
  change ‖(1-y)*Complex.exp y-1‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖Complex.exp y - 1-y‖+‖y*(Complex.exp y-1)‖ := norm_sub_le _ _
    _ ≤ ‖y‖^2+‖y‖*(2*‖y‖) := by
      rw [norm_mul]
      exact add_le_add (Complex.norm_exp_sub_one_sub_id_le hx)
        (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hx) (norm_nonneg _))
    _ = _ := by ring

private theorem pow_sub_one_estimate (a : ℂ) (m : ℕ) :
    ‖a^m-1‖ ≤ Real.exp ((m : ℝ)*‖a-1‖)-1 := by
  simpa [add_sub_cancel, add_comm] using
    Finset.norm_prod_one_add_sub_one_le (Finset.range m) (fun _ => a-1)

private theorem pow_sub_one_linear {a : ℂ} {m : ℕ} (h : (m : ℝ)*‖a-1‖ ≤ 1) :
    ‖a^m-1‖ ≤ 2*(m : ℝ)*‖a-1‖ := by
  apply (pow_sub_one_estimate a m).trans
  let t := (m : ℝ)*‖a-1‖
  have hp : 0 ≤ t := by positivity
  have habs : ‖(t : ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hp] using h
  have he := Complex.norm_exp_sub_one_le habs
  have hf : ‖Real.exp t-1‖ ≤ 2*‖t‖ := by exact_mod_cast he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp] at hf
  nlinarith [le_abs_self (Real.exp t-1)]

private theorem primary_order (a x : ℂ) :
    analyticOrderAt (primaryFactor a) x = if x=a then 1 else 0 := by
  change analyticOrderAt (linearFactor a * fun y : ℂ => Complex.exp (y/a)) x = _
  rw [analyticOrderAt_mul (linear_analytic a x) (by fun_prop)]
  have he : analyticOrderAt (fun y : ℂ => Complex.exp (y/a)) x = 0 :=
    (show AnalyticAt ℂ (fun y : ℂ => Complex.exp (y/a)) x by fun_prop).analyticOrderAt_eq_zero.mpr
      (Complex.exp_ne_zero _)
  rw [he,add_zero]
  by_cases h : x=a
  · subst x
    rw [if_pos rfl]
    by_cases ha : a=0
    · subst a
      change analyticOrderAt (linearFactor 0) 0 = 1
      have h : linearFactor 0 = (id : ℂ → ℂ) := by
        funext u
        simp [linearFactor]
      rw [h]
      exact analyticOrderAt_id
    · have hfac : linearFactor a = fun y : ℂ => (-a⁻¹)*(y-a) := by
        funext y
        rw [linearFactor,if_neg ha]
        field_simp
        ring
      rw [hfac]
      change analyticOrderAt ((fun _ : ℂ => -a⁻¹) * (fun y : ℂ => y-a)) a = _
      rw [analyticOrderAt_mul (by fun_prop) (by fun_prop)]
      have hzero : analyticOrderAt (fun _ : ℂ => -a⁻¹) a = 0 :=
        analyticAt_const.analyticOrderAt_eq_zero.mpr (by simp [ha])
      rw [hzero,zero_add]
      exact analyticOrderAt_id_sub_const_self
  · rw [if_neg h]
    exact (linear_analytic a x).analyticOrderAt_eq_zero.mpr (linear_eq_zero.not.mpr h)

private noncomputable def zeroProduct (a : ℕ → ℂ) (m : ℕ → ℕ) (x : ℂ) : ℂ :=
  ∏' n, (primaryFactor (a n) x)^(m n)

private theorem eventual_primary_bound {a : ℕ → ℂ} {m : ℕ → ℕ}
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖a n‖)
    (hs : Summable (fun n => (m n : ℝ) / (max 1 ‖a n‖)^2))
    {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℂ) R,
      ‖(primaryFactor (a n) x)^(m n)-1‖ ≤ 6*R^2*((m n : ℝ)/(max 1 ‖a n‖)^2) := by
  have hB : Summable (fun n => 3*R^2*((m n : ℝ)/(max 1 ‖a n‖)^2)) :=
    hs.mul_left (3*R^2)
  have hsmall := hB.tendsto_cofinite_zero.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  rw [Nat.cofinite_eq_atTop] at hsmall
  filter_upwards [hproper R,hsmall] with n hn hsmall' x hx
  have ha : 0 < ‖a n‖ := by linarith
  have hnon : a n ≠ 0 := norm_pos_iff.mp ha
  have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall,dist_zero_right] using hx
  have hq : ‖x/a n‖ ≤ R/‖a n‖ := by rw [norm_div]; gcongr
  have hq₁ : ‖x/a n‖ ≤ 1 := hq.trans ((div_le_one ha).mpr hn.le)
  have hmax : max 1 ‖a n‖ = ‖a n‖ := max_eq_right (by linarith)
  rw [hmax] at hsmall' ⊢
  have hb : ‖primaryFactor (a n) x-1‖ ≤ 3*(R^2/‖a n‖^2) := by
    apply (small_primary hnon hq₁).trans
    rw [← div_pow]
    gcongr
  have hnorm : (m n : ℝ)*‖primaryFactor (a n) x-1‖ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (m n : ℝ))).trans ?_
    convert hsmall' using 1
    ring
  refine (pow_sub_one_linear hnorm).trans ?_
  calc
    _ ≤ (2*(m n : ℝ))*(3*(R^2/‖a n‖^2)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

private theorem zero_product_converges {a : ℕ → ℂ} {m : ℕ → ℕ}
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖a n‖)
    (hs : Summable (fun n => (m n : ℝ)/(max 1 ‖a n‖)^2)) {R : ℝ} (hR : 1 ≤ R) :
    HasProdUniformlyOn (fun n x => primaryFactor (a n) x ^ m n) (zeroProduct a m)
      (closedBall (0 : ℂ) R) := by
  let f (n : ℕ) (x : ℂ) := primaryFactor (a n) x ^ m n-1
  have hu := (hs.mul_left (6*R^2)).hasProdUniformlyOn_nat_one_add
    (isCompact_closedBall (0 : ℂ) R) (eventual_primary_bound hproper hs hR)
    (fun n => (show Differentiable ℂ (f n) from fun x =>
      (((primary_analytic (a n) x).pow (m n)).sub analyticAt_const).differentiableAt).continuous.continuousOn)
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hu ⊢
  unfold zeroProduct
  convert hu using 1 <;> simp [add_comm (1 : ℂ),sub_add_cancel]

private theorem zero_product_differentiable {a : ℕ → ℂ} {m : ℕ → ℕ}
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖a n‖)
    (hs : Summable (fun n => (m n : ℝ)/(max 1 ‖a n‖)^2)) :
    Differentiable ℂ (zeroProduct a m) := by
  intro x
  let R := ‖x‖+1
  have hr : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x]
  have hx : x ∈ ball (0 : ℂ) R := by simp [R,mem_ball,dist_zero_right]
  have hc := (zero_product_converges hproper hs hr).tendstoUniformlyOn_finsetRange
  have hloc := (hc.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hol : DifferentiableOn ℂ (zeroProduct a m) (ball (0 : ℂ) R) :=
    hloc.differentiableOn (Eventually.of_forall fun n =>
      (show Differentiable ℂ (fun y : ℂ => ∏ i ∈ Finset.range n,
        primaryFactor (a i) y^m i) from
        Differentiable.fun_finsetProd fun i _ x =>
          ((primary_analytic (a i) x).pow (m i)).differentiableAt).differentiableOn) isOpen_ball
  exact (hol x hx).differentiableAt (isOpen_ball.mem_nhds hx)

private theorem zero_product_hasProd {a : ℕ → ℂ} {m : ℕ → ℕ}
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖a n‖)
    (hs : Summable (fun n => (m n : ℝ)/(max 1 ‖a n‖)^2)) (x : ℂ) :
    HasProd (fun n => primaryFactor (a n) x^m n) (zeroProduct a m x) := by
  let R := ‖x‖+1
  have hr : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x]
  have hx : x ∈ closedBall (0 : ℂ) R := by simp [R,mem_closedBall,dist_zero_right]
  exact (zero_product_converges hproper hs hr).hasProd hx

private theorem finite_primary_analytic (a : ℕ → ℂ) (m : ℕ → ℕ)
    (s : Finset ℕ) (x : ℂ) :
    AnalyticAt ℂ (fun y => ∏ i ∈ s, primaryFactor (a i) y ^ m i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) x)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((primary_analytic (a i) x).pow (m i)).mul ih

set_option maxHeartbeats 1400000 in
private theorem zero_product_order {a : ℕ → ℂ} {m : ℕ → ℕ}
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖a n‖)
    (hs : Summable (fun n => (m n : ℝ)/(max 1 ‖a n‖)^2)) (x : ℂ) :
    ∃ N : ℕ, (∀ i ≥ N, a i ≠ x) ∧
      analyticOrderAt (zeroProduct a m) x =
        ∑ i ∈ Finset.range N, if x=a i then (m i : ℕ∞) else 0 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hproper ‖x‖)
  have hne (i : ℕ) (hi : N ≤ i) : a i ≠ x := by
    intro he
    have h := hN i hi
    simp [he] at h
  refine ⟨N,hne,?_⟩
  let tail (i : ℕ) := a (i+N)
  let tm (i : ℕ) := m (i+N)
  have htproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖tail n‖ := by
    intro R
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp (hproper R)
    exact Filter.eventually_atTop.mpr ⟨J, fun n hn => hJ (n+N) (by omega)⟩
  have hts : Summable (fun n => (tm n : ℝ)/(max 1 ‖tail n‖)^2) :=
    (summable_nat_add_iff N).2 hs
  have htail : zeroProduct tail tm x ≠ 0 := by
    let f (i : ℕ) := (primaryFactor (tail i) x)^(tm i)-1
    have hf : ∀ i, 1+f i ≠ 0 := by
      intro i
      rw [show 1+f i = (primaryFactor (tail i) x)^(tm i) by dsimp [f]; ring]
      exact pow_ne_zero _ (primary_eq_zero.not.mpr (hne (i+N) (by omega)).symm)
    let R := ‖x‖+1
    have hr : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x]
    have hx : x ∈ closedBall (0 : ℂ) R := by simp [R,mem_closedBall,dist_zero_right]
    have hbs : Summable (fun i => ‖f i‖) := by
      apply (hts.mul_left (6*R^2)).of_norm_bounded_eventually
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventual_primary_bound htproper hts hr] with i hi
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f i))] using hi x hx
    simpa only [zeroProduct,f,add_comm (1 : ℂ),sub_add_cancel] using
      tprod_one_add_ne_zero_of_summable hf hbs
  let pre (y : ℂ) := ∏ i ∈ Finset.range N, (primaryFactor (a i) y)^(m i)
  have hsplit : zeroProduct a m = pre * zeroProduct tail tm := by
    funext y
    have htailprod := (zero_product_hasProd htproper hts y).multipliable
    exact (Multipliable.prod_mul_tprod_nat_mul' (f := fun i => primaryFactor (a i) y^m i)
      (k := N) htailprod).symm
  have hpre : AnalyticAt ℂ pre x := by
    exact finite_primary_analytic a m _ x
  rw [hsplit, analyticOrderAt_mul hpre ((zero_product_differentiable htproper hts).analyticAt x),
    ((zero_product_differentiable htproper hts).analyticAt x).analyticOrderAt_eq_zero.mpr htail,
    add_zero]
  change analyticOrderAt (fun y => ∏ i ∈ Finset.range N, primaryFactor (a i) y^m i) x = _
  classical
  generalize Finset.range N = t
  induction t using Finset.induction_on with
  | empty =>
    simp [analyticOrderAt_eq_zero]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    change analyticOrderAt ((primaryFactor (a i))^(m i) *
      (fun y : ℂ => ∏ j ∈ s, primaryFactor (a j) y^m j)) x = _
    rw [analyticOrderAt_mul ((primary_analytic (a i) x).pow (m i))
      (finite_primary_analytic a m s x),
      ih,analyticOrderAt_pow (primary_analytic (a i) x),primary_order]
    split <;> simp

private theorem zero_product_zero_iff {a : ℕ → ℂ} {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖a n‖)
    (hs : Summable (fun n => (m n : ℝ)/(max 1 ‖a n‖)^2)) (x : ℂ) :
    zeroProduct a m x = 0 ↔ x ∈ Set.range a := by
  classical
  obtain ⟨N,houtside,horder⟩ := zero_product_order hproper hs x
  rw [← (zero_product_differentiable hproper hs).analyticAt x |>.analyticOrderAt_ne_zero,horder]
  constructor
  · intro h
    by_contra! hnot
    apply h
    exact Finset.sum_eq_zero (fun i _ => if_neg (fun h' => hnot ⟨i,h'.symm⟩))
  · rintro ⟨i,rfl⟩ hz
    have hid : i ∈ Finset.range N := Finset.mem_range.mpr
      (lt_of_not_ge (fun hi => houtside i hi rfl))
    have hlt : 0 < (m i : ℕ∞) := by exact_mod_cast hm i
    have ht : (m i : ℕ∞) ≤ ∑ j ∈ Finset.range N, if a i=a j then (m j : ℕ∞) else 0 := by
      simpa using
        (Finset.single_le_sum (f := fun j => if a i=a j then (m j : ℕ∞) else 0)
          (fun _ _ => bot_le) hid)
    exact hlt.not_ge (hz ▸ ht)

private theorem zero_product_order_original {F : ℂ → ℂ} {a : ℕ → ℂ}
    (hF : Differentiable ℂ F) (hn : F ≠ fun _ => 0) (ha : Function.Injective a)
    (hz : Set.range a = {w : ℂ | F w=0})
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖a n‖)
    (hs : Summable (fun n => (analyticOrderNatAt F (a n) : ℝ)/(max 1 ‖a n‖)^2))
    (x : ℂ) :
    analyticOrderAt (zeroProduct a (fun n => analyticOrderNatAt F (a n))) x = analyticOrderAt F x := by
  classical
  obtain ⟨N,houtside,horder⟩ := zero_product_order hproper hs x
  rw [horder]
  by_cases h : x ∈ Set.range a
  · obtain ⟨i,rfl⟩ := h
    have hid : i ∈ Finset.range N := Finset.mem_range.mpr
      (lt_of_not_ge (fun hi => houtside i hi rfl))
    rw [Finset.sum_eq_single_of_mem i hid]
    · rw [if_pos rfl]
      exact Nat.cast_analyticOrderNatAt (order_not_top hF hn _)
    · intro j _ hj
      exact if_neg (fun eq => hj (ha eq).symm)
  · have hx : F x ≠ 0 := by
      intro hx
      apply h
      rw [hz]
      exact hx
    rw [(hF.analyticAt x).analyticOrderAt_eq_zero.mpr hx]
    exact Finset.sum_eq_zero (fun i _ => if_neg (fun he => h ⟨i,he.symm⟩))

private theorem quotient_nonvanishing {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hne : f ≠ fun _ => 0)
    (horders : ∀ x, analyticOrderAt f x = analyticOrderAt g x) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ x, q x ≠ 0) ∧
      ∀ x, g x ≠ 0 → q x = f x/g x := by
  let mer : ℂ → ℂ := f/g
  have hm : MeromorphicOn mer Set.univ := fun x _ =>
    (hf.analyticAt x).meromorphicAt.div (hg.analyticAt x).meromorphicAt
  let q := toMeromorphicNFOn mer Set.univ
  have hn : MeromorphicNFOn q Set.univ := meromorphicNFOn_toMeromorphicNFOn mer Set.univ
  have ho (x : ℂ) : meromorphicOrderAt q x = 0 := by
    have he := meromorphicOrderAt_congr (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (x := x) trivial)
    change meromorphicOrderAt q x = meromorphicOrderAt (f/g) x at he
    rw [he, meromorphicOrderAt_div (hf.analyticAt x).meromorphicAt (hg.analyticAt x).meromorphicAt,
      (hf.analyticAt x).meromorphicOrderAt_eq, (hg.analyticAt x).meromorphicOrderAt_eq, ← horders x]
    have hfin := order_not_top hf hne x
    rw [← Nat.cast_analyticOrderNatAt hfin]
    simp
  refine ⟨q,fun x => ((hn (mem_univ x)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [ho x])).differentiableAt,fun x => (hn (mem_univ x)).meromorphicOrderAt_eq_zero_iff.mp (ho x),?_⟩
  intro x hx
  change toMeromorphicNFOn mer Set.univ x = f x/g x
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm (mem_univ x)]
  have hma : AnalyticAt ℂ mer x := (hf.analyticAt x).div (hg.analyticAt x) hx
  rw [toMeromorphicNFAt_eq_self.mpr hma.meromorphicNFAt]
  rfl

private theorem linear_ratio_sub_one {a b x : ℂ} (ha : a≠0) (hb : b≠0) (hx : x≠a) :
    linearFactor b x / linearFactor a x - 1 = x*(b-a)/(b*(a-x)) := by
  have h₁ : 1-x/a ≠ 0 := by simpa [linearFactor,ha] using
    (linear_eq_zero (a := a) (x := x)).not.mpr hx
  have h₂ : a-x ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [linearFactor,if_neg ha,if_neg hb]
  field_simp
  ring

private theorem inverse_diff_summable {z w : ℕ → ℂ} {m : ℕ → ℕ} {M : ℝ}
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖z n‖)
    (hw : ∀ n, ‖w n-z n‖ ≤ M)
    (hs : Summable (fun n => (m n : ℝ)/(max 1 ‖z n‖)^2)) :
    Summable (fun n => (m n : ℂ)*((w n)⁻¹-(z n)⁻¹)) := by
  have hM := (norm_nonneg (w 0-z 0)).trans (hw 0)
  refine (hs.mul_left (2*M)).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hproper (2*M+1)] with n hn
  have hz' : 0 < ‖z n‖ := by linarith
  have hw' : ‖z n‖/2 ≤ ‖w n‖ := by
    have h := norm_sub_le (w n) (w n-z n)
    rw [show w n-(w n-z n)=z n by ring] at h
    linarith [hw n]
  have hpw : 0 < ‖w n‖ := by linarith
  have hdiff : (w n)⁻¹-(z n)⁻¹ = (z n-w n)/(w n*z n) := by
    field_simp [norm_pos_iff.mp hz',norm_pos_iff.mp hpw]
  rw [hdiff,norm_mul,norm_div,norm_mul, norm_sub_rev, Complex.norm_natCast,
    max_eq_right (by linarith : 1≤‖z n‖)]
  have hden : 0 < ‖w n‖*‖z n‖ := by positivity
  simp only [← mul_div_assoc]
  apply (div_le_div_iff₀ hden (by positivity)).mpr
  have h₁ : (m n : ℝ)*‖w n-z n‖ ≤ (m n : ℝ)*M :=
    mul_le_mul_of_nonneg_left (hw n) (by positivity)
  have h₂ : ‖z n‖^2 ≤ 2*‖w n‖*‖z n‖ := by nlinarith [mul_nonneg hz'.le (show 0≤2*‖w n‖-‖z n‖ by linarith)]
  calc
    _ ≤ ((m n : ℝ)*M) * ‖z n‖^2 := by gcongr
    _ ≤ ((m n : ℝ)*M) * (2*‖w n‖*‖z n‖) := by gcongr
    _ = _ := by ring

private theorem primary_ratio_cancel (a b x : ℂ) (m : ℕ) :
    (primaryFactor b x)^m/(primaryFactor a x)^m *
      Complex.exp (-x*((m : ℂ)*(b⁻¹-a⁻¹))) =
      (linearFactor b x / linearFactor a x)^m := by
  have he : (primaryFactor b x)/(primaryFactor a x) =
      (linearFactor b x/linearFactor a x) * Complex.exp (x/b-x/a) := by
    rw [primaryFactor,primaryFactor,Complex.exp_sub,mul_div_mul_comm]
  rw [← div_pow,he,mul_pow,← Complex.exp_nat_mul,mul_assoc,← Complex.exp_add]
  have hzero : (m : ℂ)*(x/b-x/a) + -x*((m : ℂ)*(b⁻¹-a⁻¹)) = 0 := by
    simp only [div_eq_mul_inv]
    ring
  rw [hzero,Complex.exp_zero,mul_one]

private theorem finite_ratios {a b : ℕ → ℂ} {m : ℕ → ℕ} {x : ℂ} {N : ℕ} :
    (∏ i ∈ Finset.range N, (primaryFactor (b i) x)^m i) /
      (∏ i ∈ Finset.range N, (primaryFactor (a i) x)^m i) *
      Complex.exp (-x*(∑ i ∈ Finset.range N, (m i : ℂ)*((b i)⁻¹-(a i)⁻¹))) =
      ∏ i ∈ Finset.range N, (linearFactor (b i) x / linearFactor (a i) x)^m i := by
  rw [← Finset.prod_div_distrib, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => primary_ratio_cancel (a i) (b i) x (m i))

private theorem shifted_proper {a b : ℕ → ℂ} {M : ℝ}
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖a n‖) (hb : ∀ n, ‖b n-a n‖ ≤ M) :
    ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖b n‖ := by
  intro R
  filter_upwards [hproper (R+M)] with n hn
  have h := norm_sub_le (b n) (b n-a n)
  rw [show b n-(b n-a n)=a n by ring] at h
  linarith [hb n]

/-- Replace the genus-one factors of the given function, then cancel the convergent
linear exponential correction. Away from the old zeros the result is the limit
of replacements by finitely many linear-factor ratios. -/
private theorem perturbation_entire {F : ℂ → ℂ} {z w : ℕ → ℂ} {M : ℝ}
    (hF : Differentiable ℂ F) (hn : F ≠ fun _ => 0)
    (hz : Function.Injective z) (hzero : Set.range z = {x : ℂ | F x=0})
    (hw : ∀ n, ‖w n-z n‖ ≤ M)
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖z n‖)
    (hs : Summable (fun n => (analyticOrderNatAt F (z n) : ℝ)/(max 1 ‖z n‖)^2)) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
     (∀ x, G x = 0 ↔ x ∈ Set.range w) ∧
     ∀ x, (∀ n, x ≠ z n) →
       Tendsto (fun N : ℕ => F x * ∏ i ∈ Finset.range N,
         (linearFactor (w i) x/linearFactor (z i) x)^(analyticOrderNatAt F (z i))) atTop (𝓝 (G x)) := by
  let m (i : ℕ) := analyticOrderNatAt F (z i)
  have hmp (i : ℕ) : 0 < m i := order_positive hF hn (by
    have hx : z i ∈ Set.range z := ⟨i,rfl⟩
    rwa [hzero] at hx)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hw 0)
  have hpw := shifted_proper hproper hw
  have hsw : Summable (fun n => (m n : ℝ)/(max 1 ‖w n‖)^2) :=
    shifted_inverse_square_summable (fun _ => by positivity) hM hw hs
  have hdz := zero_product_differentiable hproper hs
  have hdw := zero_product_differentiable hpw hsw
  obtain ⟨q,hqd,hq,hq_eq⟩ := quotient_nonvanishing hF hdz hn
    (fun x => (zero_product_order_original hF hn hz hzero hproper hs x).symm)
  let u (i : ℕ) : ℂ := (m i : ℂ)*((w i)⁻¹-(z i)⁻¹)
  have hsu : Summable u := inverse_diff_summable hproper hw hs
  let U : ℂ := ∑' i, u i
  let G (x : ℂ) := q x * zeroProduct w m x * Complex.exp (-x*U)
  refine ⟨G, (hqd.mul hdw).mul (by fun_prop), ?_, ?_⟩
  · intro x
    simp only [G,mul_eq_zero,hq x,Complex.exp_ne_zero,false_or,or_false]
    exact zero_product_zero_iff hmp hpw hsw x
  · intro x hx
    have hz_ne : zeroProduct z m x ≠ 0 := by
      rw [ne_eq,zero_product_zero_iff hmp hproper hs]
      rintro ⟨i,hi⟩
      exact hx i hi.symm
    have hf : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, u i) atTop (𝓝 U) :=
      hsu.hasSum.tendsto_sum_nat
    have hfinW := (zero_product_hasProd hpw hsw x).tendsto_prod_nat
    have hfinZ := (zero_product_hasProd hproper hs x).tendsto_prod_nat
    have hexp : Tendsto (fun N : ℕ => Complex.exp (-x*(∑ i ∈ Finset.range N,u i)))
        atTop (𝓝 (Complex.exp (-x*U))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hf)
    have hfin : Tendsto (fun N : ℕ => F x *
        (((∏ i ∈ Finset.range N, primaryFactor (w i) x^m i) /
          (∏ i ∈ Finset.range N, primaryFactor (z i) x^m i)) *
          Complex.exp (-x*(∑ i ∈ Finset.range N,u i)))) atTop
        (𝓝 (F x*((zeroProduct w m x / zeroProduct z m x)*Complex.exp (-x*U)))) :=
      tendsto_const_nhds.mul ((hfinW.div hfinZ hz_ne).mul hexp)
    have hG : F x*((zeroProduct w m x / zeroProduct z m x)*Complex.exp (-x*U)) = G x := by
      simp only [G,hq_eq x hz_ne]
      ring
    rw [hG] at hfin
    apply hfin.congr'
    exact Eventually.of_forall (fun _ => congrArg (F x * ·) finite_ratios)


open scoped ENNReal Interval

noncomputable section

private def logPlus (t : ℝ) : ℝ := Real.log (max 1 t)

private theorem logPlus_nonneg (t : ℝ) : 0 ≤ logPlus t :=
  Real.log_nonneg (le_max_left _ _)

private theorem logPlus_mono : Monotone logPlus := by
  intro u v huv
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le_max le_rfl huv)

private theorem logPlus_eq {t : ℝ} (ht : 0 ≤ t) : logPlus t = max (Real.log t) 0 := by
  by_cases h : 1 ≤ t
  · rw [logPlus, max_eq_right h, max_eq_left (Real.log_nonneg h)]
  · rw [logPlus, max_eq_left (le_of_not_ge h), Real.log_one, max_eq_right]
    exact Real.log_nonpos ht (le_of_not_ge h)

private theorem logPlus_continuous : Continuous logPlus :=
  (continuous_const.max continuous_id).log (fun _ =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

private theorem logPlus_mul_le {u v : ℝ} (_hu : 0 ≤ u) (hv : 0 ≤ v) :
    logPlus (u*v) ≤ logPlus u + logPlus v := by
  change Real.log (max 1 (u*v)) ≤ Real.log (max 1 u) + Real.log (max 1 v)
  have h₁ : 0 < max 1 u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₂ : 0 < max 1 v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← Real.log_mul h₁.ne' h₂.ne']
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact max_le (by
    simpa using mul_le_mul (le_max_left 1 u) (le_max_left 1 v) zero_le_one h₁.le)
    (mul_le_mul (le_max_right 1 u) (le_max_right 1 v) hv h₁.le)

private theorem logPlus_of_le_one_add {t u : ℝ} (ht : 0 ≤ t) (h : u ≤ 1+t) :
    logPlus u ≤ t := by
  refine (logPlus_mono h).trans ?_
  rw [logPlus, max_eq_right (by linarith : 1 ≤ 1+t)]
  simpa using Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)

private theorem logPlus_sqrt_bound {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : u ≤ 1+s+t) : logPlus u ≤ s+2*Real.sqrt t := by
  have hr := Real.sqrt_nonneg t
  have hsq := Real.sq_sqrt ht
  have ha : u ≤ (1+s)*((1+Real.sqrt t)*(1+Real.sqrt t)) := by
    calc
      u ≤ 1+s+t := h
      _ ≤ (1+s)*(1+t) := by nlinarith [mul_nonneg hs ht]
      _ ≤ _ := by gcongr; nlinarith
  refine (logPlus_mono ha).trans ?_
  calc
    _ ≤ logPlus (1+s) + logPlus ((1+Real.sqrt t)*(1+Real.sqrt t)) :=
      logPlus_mul_le (by positivity) (by positivity)
    _ ≤ s+(Real.sqrt t+Real.sqrt t) :=
      add_le_add (logPlus_of_le_one_add hs le_rfl)
        ((logPlus_mul_le (by positivity) (by positivity)).trans
          (add_le_add (logPlus_of_le_one_add hr le_rfl) (logPlus_of_le_one_add hr le_rfl)))
    _ = _ := by ring

private theorem norm_le_exp_logPlus (x : ℂ) : ‖x‖ ≤ Real.exp (logPlus ‖x‖) := by
  rw [logPlus, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact le_max_right _ _

private theorem logPlus_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    logPlus ‖∏ i ∈ s, f i‖ ≤ ∑ i ∈ s, logPlus ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logPlus]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,norm_mul]
    exact (logPlus_mul_le (norm_nonneg _) (norm_nonneg _)).trans (add_le_add_right ih _)

private theorem logPlus_pow_le (z : ℂ) (n : ℕ) :
    logPlus ‖z^n‖ ≤ (n : ℝ) * logPlus ‖z‖ := by
  induction n with
  | zero => simp [logPlus]
  | succ n ih =>
    rw [pow_succ',norm_mul,Nat.cast_succ,add_mul,one_mul]
    exact (logPlus_mul_le (norm_nonneg _) (norm_nonneg _)).trans
      (by simpa [add_comm] using add_le_add_left ih (logPlus ‖z‖))

private def realWeight (x : ℝ) : ℝ := (1+x^2)⁻¹

private def realProfile (x : ℝ) : ℝ := Real.sqrt |x| / (1+x^2)

private theorem realProfile_nonneg (x : ℝ) : 0 ≤ realProfile x := by
  unfold realProfile
  positivity

set_option maxHeartbeats 450000 in
private theorem realProfile_integrable : Integrable realProfile volume := by
  have hc : Continuous realProfile := by
    unfold realProfile
    exact (continuous_abs.sqrt).div (by fun_prop) (fun x => by positivity)
  have hcompact : IntegrableOn realProfile (Ioc 0 1) volume :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn realProfile (Ioi 1) volume := by
    apply (integrableOn_Ioi_rpow_of_lt (a := -(3/2 : ℝ)) (by norm_num)
      (show (0 : ℝ) < 1 by norm_num)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := zero_lt_one.trans hx
    calc
      ‖realProfile x‖ = Real.sqrt x / (1+x^2) := by
        rw [Real.norm_of_nonneg (realProfile_nonneg x),realProfile,abs_of_pos hxp]
      _ ≤ Real.sqrt x / x^2 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
      _ = x ^ (-(3/2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hxp]
        norm_num
  have hright : IntegrableOn realProfile (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact hcompact.union htail
  have hleft : IntegrableOn realProfile (Iic 0) volume := by
    have hright' : IntegrableOn realProfile (Ici 0) volume :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hright
    have hn := (show IntegrableOn realProfile (Ici (-(0 : ℝ))) volume by
      simpa using hright').comp_neg_Iic
    have he : (fun x => realProfile (-x)) = realProfile := by
      funext x
      simp [realProfile]
    rwa [he] at hn
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hleft.union hright

private def rootKernel (x : ℝ) : ℝ := (Real.sqrt |x|)⁻¹

private theorem rootKernel_nonneg (x : ℝ) : 0 ≤ rootKernel x := by
  unfold rootKernel
  positivity

private theorem rootKernel_rpow {x : ℝ} (hx : 0 ≤ x) :
    rootKernel x = x ^ (-(1/2 : ℝ)) := by
  rw [rootKernel,abs_of_nonneg hx,Real.sqrt_eq_rpow,Real.rpow_neg hx]

private theorem rootKernel_even (x : ℝ) : rootKernel x = rootKernel (-x) := by
  simp [rootKernel]

private theorem rootKernel_interval (a b : ℝ) :
    IntervalIntegrable rootKernel volume a b := by
  refine intervalIntegrable_of_even rootKernel_even (fun r hr => ?_)
  apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (r := -(1/2 : ℝ))
    (by norm_num)).congr
  intro x hx
  rw [uIoc_of_le hr.le] at hx
  exact (rootKernel_rpow hx.1.le).symm

private def windowKernel (q r : ℝ) (x : ℝ) : ℝ :=
  (Icc (q-r) (q+r)).indicator (fun y => rootKernel (y-q)) x

private theorem windowKernel_nonneg (q r x : ℝ) : 0 ≤ windowKernel q r x := by
  unfold windowKernel
  exact Set.indicator_nonneg (fun _ _ => rootKernel_nonneg _) x

private theorem windowKernel_integrable {q r : ℝ} (hr : 0 ≤ r) :
    Integrable (windowKernel q r) volume := by
  unfold windowKernel
  rw [integrable_indicator_iff measurableSet_Icc]
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le
    (show q-r ≤ q+r by linarith)).mp
  convert (rootKernel_interval (-r) r).comp_sub_right q using 1 <;> ring

private theorem integral_windowKernel {q r : ℝ} (hr : 0 ≤ r) :
    ∫ x, windowKernel q r x = 4*Real.sqrt r := by
  unfold windowKernel
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show q-r ≤ q+r by linarith),
    intervalIntegral.integral_comp_sub_right]
  have he₁ : (q-r)-q = -r := by ring
  have he₂ : (q+r)-q = r := by ring
  rw [he₁,he₂, ← intervalIntegral.integral_add_adjacent_intervals
    (rootKernel_interval (-r) 0) (rootKernel_interval 0 r)]
  have hp : ∫ x in (0 : ℝ)..r, rootKernel x = 2*Real.sqrt r := by
    calc
      _ = ∫ x in (0 : ℝ)..r, x ^ (-(1/2 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hr] at hx
        exact rootKernel_rpow hx.1
      _ = _ := by
        rw [integral_rpow (Or.inl (by norm_num : -1 < -(1/2 : ℝ)))]
        norm_num [Real.sqrt_eq_rpow]
        ring
  have hn : ∫ x in -r..(0 : ℝ), rootKernel x = 2*Real.sqrt r := by
    calc
      _ = ∫ x in -r..(0 : ℝ), rootKernel (-x) :=
        intervalIntegral.integral_congr (fun x _ => rootKernel_even x)
      _ = _ := by simpa only [intervalIntegral.integral_comp_neg,neg_zero,neg_neg] using hp
  rw [hp,hn]
  ring

private def linearScale (a : ℂ) : ℂ := if a = 0 then 1 else -a⁻¹

private theorem linear_eq_scale (a x : ℂ) : linearFactor a x = linearScale a*(x-a) := by
  by_cases h : a=0
  · simp [linearFactor,linearScale,h]
  · simp only [linearFactor,linearScale,if_neg h]
    field_simp
    ring

private def ratioScore (a b x : ℂ) : ℝ :=
  logPlus ‖linearFactor b x / linearFactor a x‖

private theorem ratioScore_nonneg (a b x : ℂ) : 0 ≤ ratioScore a b x :=
  logPlus_nonneg _

private theorem ratioScore_measurable (a b : ℂ) : Measurable (ratioScore a b) := by
  unfold ratioScore
  have hc (c : ℂ) : Continuous (linearFactor c) :=
    continuous_iff_continuousAt.mpr (fun x => (linear_analytic c x).continuousAt)
  exact logPlus_continuous.measurable.comp
    (((hc b).measurable.div (hc a).measurable).norm)

private theorem norm_ratio_general {a b x : ℂ} {M : ℝ} (hw : ‖b-a‖ ≤ M)
    (hx : x ≠ a) :
    ‖linearFactor b x/linearFactor a x‖ ≤ ‖linearScale b/linearScale a‖*(1+M/‖x-a‖) := by
  have hp : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hn : ‖x-b‖ ≤ ‖x-a‖+M := by
    calc
      _ = ‖(x-a)-(b-a)‖ := by ring_nf
      _ ≤ ‖x-a‖+‖b-a‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [linear_eq_scale,linear_eq_scale,mul_div_mul_comm,norm_mul,norm_div (x-b)]
  gcongr
  calc
    _ ≤ (‖x-a‖+M)/‖x-a‖ := div_le_div_of_nonneg_right hn hp.le
    _ = _ := by rw [add_div,div_self hp.ne']

private theorem norm_ratio_large {a b x : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hr : 2*M+1 ≤ ‖a‖) (hw : ‖b-a‖ ≤ M) (hx : x ≠ a) :
    ‖linearFactor b x/linearFactor a x‖ ≤ 1+2*M*‖x‖/(‖a‖*‖x-a‖) := by
  have ha : 0 < ‖a‖ := by linarith
  have hb : ‖a‖/2 ≤ ‖b‖ := by
    have h := norm_sub_le b (b-a)
    rw [show b-(b-a)=a by ring] at h
    linarith
  have hbp : 0 < ‖b‖ := by linarith
  have hxp : 0 < ‖x-a‖ := by exact norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let v := linearFactor b x/linearFactor a x
  have hd := norm_add_le (v-1) (1 : ℂ)
  rw [sub_add_cancel,norm_one] at hd
  calc
    ‖v‖ ≤ ‖v-1‖+1 := hd
    _ = ‖x‖*‖b-a‖/(‖b‖*‖x-a‖)+1 := by
      dsimp only [v]
      rw [linear_ratio_sub_one (norm_pos_iff.mp ha) (norm_pos_iff.mp hbp) hx,
        norm_div,norm_mul,norm_mul,norm_sub_rev a x]
    _ ≤ ‖x‖*M/((‖a‖/2)*‖x-a‖)+1 := by gcongr
    _ = _ := by ring

private theorem norm_ratio_away {a b x : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hr : 2*M+1 ≤ ‖a‖) (hw : ‖b-a‖ ≤ M) (hx : x ≠ a) :
    ‖linearFactor b x/linearFactor a x‖ ≤ 1+2*M/‖a‖+2*M/‖x-a‖ := by
  have hap : 0 < ‖a‖ := by linarith
  have hxp : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h := norm_add_le (x-a) a
  rw [sub_add_cancel] at h
  apply (norm_ratio_large hM hr hw hx).trans
  calc
    _ ≤ 1+2*M*(‖x-a‖+‖a‖)/(‖a‖*‖x-a‖) := by gcongr
    _ = _ := by field_simp; ring

private theorem norm_sub_ge_abs_re (a x : ℂ) : |x.re-a.re| ≤ ‖x-a‖ := by
  simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x-a)

private theorem logPlus_finite_modification_le {F : ℂ → ℂ} {a b : ℕ → ℂ}
    {m : ℕ → ℕ} (x : ℂ) (N : ℕ) :
    logPlus ‖F x*∏ i ∈ Finset.range N,
      (linearFactor (b i) x/linearFactor (a i) x)^m i‖ ≤
      logPlus ‖F x‖ + ∑ i ∈ Finset.range N, (m i : ℝ)*ratioScore (a i) (b i) x := by
  rw [norm_mul]
  apply (logPlus_mul_le (norm_nonneg _) (norm_nonneg _)).trans
  apply add_le_add_right
  refine (logPlus_prod_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  exact logPlus_pow_le _ _

private theorem finite_modification_norm_le {F : ℂ → ℂ} {a b : ℕ → ℂ}
    {m : ℕ → ℕ} (x : ℂ) (N : ℕ) (T : ℝ)
    (h : ∑ i ∈ Finset.range N, (m i : ℝ)*ratioScore (a i) (b i) x ≤ T) :
    ‖F x * ∏ i ∈ Finset.range N,
      (linearFactor (b i) x/linearFactor (a i) x)^m i‖ ≤ ‖F x‖*Real.exp T := by
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_le_exp_logPlus _).trans
  apply Real.exp_le_exp.mpr
  apply (logPlus_prod_le _ _).trans
  exact (Finset.sum_le_sum fun i _ =>
    logPlus_pow_le (linearFactor (b i) x/linearFactor (a i) x) (m i)).trans h


/-- Linear zero counting supplies a circle at fixed distance from all the zero radii
that can approach the annulus. -/
private theorem clear_circle {z : ℕ → ℂ} {m : ℕ → ℕ} {K R : ℝ}
    (hK : 0 < K) (hR : 1 ≤ R) (hm : ∀ i, 0 < m i)
    (hfinite : {i | ‖z i‖ ≤ 3*R}.Finite)
    (hcount : ∀ s : Finset ℕ, (∀ i ∈ s, ‖z i‖ ≤ 3*R) →
      ∑ i ∈ s, (m i : ℝ) ≤ K*(3*R)) :
    ∃ s : ℝ, R < s ∧ s < 2*R ∧
      ∀ i, ‖z i‖ ≤ 3*R → (8*K+1)⁻¹ ≤ |s-‖z i‖| := by
  classical
  let δ : ℝ := (8*K+1)⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  let t := hfinite.toFinset
  let bad (i : ℕ) := Ioo (‖z i‖-δ) (‖z i‖+δ)
  have ht : (t.card : ℝ) ≤ K*(3*R) := by
    calc
      (t.card : ℝ) = ∑ _i ∈ t, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ t, (m i : ℝ) := Finset.sum_le_sum (fun i _ => by exact_mod_cast hm i)
      _ ≤ _ := hcount t (fun i hi => hfinite.mem_toFinset.mp hi)
  have hmeasure : volume (⋃ i ∈ t, bad i) ≤ ENNReal.ofReal (2*δ*(t.card : ℝ)) := by
    refine (measure_biUnion_finset_le t bad).trans_eq ?_
    simp only [bad, Real.volume_Ioo, show ∀ x : ℝ, x+δ-(x-δ)=2*δ by intro x; ring]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp [mul_comm]
  have hlt : 2*δ*(t.card : ℝ) < R := by
    calc
      _ ≤ 2*δ*(K*(3*R)) := by gcongr
      _ < R := by
        have hd' : 0 < 8*K+1 := by positivity
        have hp : 0 < R := by linarith
        rw [show 2*δ*(K*(3*R)) = (6*K*R)/(8*K+1) by dsimp [δ]; ring]
        apply (div_lt_iff₀ hd').2
        nlinarith [mul_pos hK hp]
  have hnot : ¬ Ioo R (2*R) ⊆ ⋃ i ∈ t, bad i := by
    intro hsub
    have h := (measure_mono hsub).trans hmeasure
    rw [Real.volume_Ioo, show 2*R-R=R by ring] at h
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0<R)).2 hlt).not_ge h
  obtain ⟨s,hs,hn⟩ := Set.not_subset.mp hnot
  refine ⟨s,hs.1,hs.2,fun i hi => ?_⟩
  by_contra! htoo
  apply hn
  refine Set.mem_iUnion₂.mpr ⟨i,hfinite.mem_toFinset.mpr hi,?_⟩
  have h := abs_lt.mp htoo
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem ratioScore_near_circle {a b x : ℂ} {R δ M : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (hd : 0 < δ) (hr : 2*M+1 ≤ ‖a‖)
    (hw : ‖b-a‖ ≤ M) (hx₁ : R ≤ ‖x‖) (hx₂ : ‖x‖ ≤ 2*R)
    (hclear : δ ≤ ‖x-a‖) :
    ratioScore a b x ≤ 8*M+8*M/δ := by
  have hgp : 0 < ‖x-a‖ := hd.trans_le hclear
  have hxa : x ≠ a := sub_ne_zero.mp (norm_pos_iff.mp hgp)
  apply (logPlus_of_le_one_add (by positivity) (norm_ratio_large hM hr hw hxa)).trans
  by_cases h : ‖a‖ ≤ R/2
  · have hlower : R/2 ≤ ‖x-a‖ := by linarith [norm_sub_norm_le x a]
    have ha : 1 ≤ ‖a‖ := by linarith
    calc
      _ ≤ 2*M*(2*R)/(1*(R/2)) := by gcongr
      _ = 8*M := by field_simp; ring
      _ ≤ _ := by linarith [show 0 ≤ 8*M/δ by positivity]
  · have ha : R/2 ≤ ‖a‖ := le_of_not_ge h
    calc
      _ ≤ 2*M*(2*R)/((R/2)*δ) := by gcongr
      _ = 8*M/δ := by field_simp; ring
      _ ≤ _ := by linarith

private theorem ratioScore_far_circle {a b x : ℂ} {R M : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (hr : 2*M+1 ≤ ‖a‖) (hfar : 3*R < ‖a‖)
    (hw : ‖b-a‖ ≤ M) (hx : ‖x‖ ≤ 2*R) :
    ratioScore a b x ≤ 12*M*R/(max 1 ‖a‖)^2 := by
  have ha : 0 < ‖a‖ := by linarith
  have hlower : ‖a‖/3 ≤ ‖x-a‖ := by
    have h := norm_sub_norm_le a x
    rw [norm_sub_rev] at h
    linarith
  have hxa : x ≠ a := sub_ne_zero.mp (norm_pos_iff.mp ((by linarith : 0 < ‖a‖/3).trans_le hlower))
  apply (logPlus_of_le_one_add (by positivity) (norm_ratio_large hM hr hw hxa)).trans
  rw [max_eq_right (show 1 ≤ ‖a‖ by linarith)]
  calc
    _ ≤ 2*M*(2*R)/(‖a‖*(‖a‖/3)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 900000 in
private theorem perturbation_exponential {F G : ℂ → ℂ} {z w : ℕ → ℂ}
    {m : ℕ → ℕ} {M K : ℝ}
    (hG : Differentiable ℂ G)
    (hF : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ x : ℂ, ‖F x‖ ≤ C*Real.exp (A*‖x‖))
    (hm : ∀ i, 0 < m i) (hw : ∀ i, ‖w i-z i‖ ≤ M)
    (hfinite : ∀ R : ℝ, {i | ‖z i‖ ≤ R}.Finite)
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖z n‖)
    (hK : 0 < K) (hcount : ∀ R : ℝ, 1 ≤ R → ∀ s : Finset ℕ,
      (∀ i ∈ s, ‖z i‖ ≤ R) → ∑ i ∈ s, (m i : ℝ) ≤ K*R)
    (hs : Summable (fun i => (m i : ℝ)/(max 1 ‖z i‖)^2))
    (hlim : ∀ x : ℂ, (∀ i, x ≠ z i) →
      Tendsto (fun N : ℕ => F x*∏ i ∈ Finset.range N,
        (linearFactor (w i) x/linearFactor (z i) x)^m i) atTop (𝓝 (G x))) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ x : ℂ, ‖G x‖ ≤ C*Real.exp (A*‖x‖) := by
  classical
  obtain ⟨C,A,hC,hA,hF⟩ := hF
  have hM : 0 ≤ M := (norm_nonneg _).trans (hw 0)
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp (hproper (2*M+1))
  let δ : ℝ := (8*K+1)⁻¹
  have hd : 0 < δ := by dsimp [δ]; positivity
  let D := 8*M+8*M/δ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let v (i : ℕ) := (m i : ℝ)/(max 1 ‖z i‖)^2
  let V := ∑' i, v i
  have hV : 0 ≤ V := tsum_nonneg (fun i => by dsimp [v]; positivity)
  let early (i : ℕ) := (m i : ℝ)*(logPlus ‖linearScale (w i)/linearScale (z i)‖+M)
  have hearly (i : ℕ) : 0 ≤ early i := by
    dsimp [early]
    exact mul_nonneg (by positivity) (add_nonneg (logPlus_nonneg _) hM)
  let E := ∑ i ∈ Finset.range J, early i
  let R₀ := 1+∑ i ∈ Finset.range J, ‖z i‖
  have hR₀ : 1 ≤ R₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg (z i))
  let B := 2*A+3*D*K+12*M*V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAnnulus (R : ℝ) (hR : R₀ ≤ R) :
      ∃ s : ℝ, R < s ∧ ∀ x : ℂ, ‖x‖=s → ‖G x‖ ≤ C*Real.exp (E+B*R) := by
    have hR1 : 1 ≤ R := hR₀.trans hR
    have hRp : 0 < R := by linarith
    obtain ⟨s,hs₁,hs₂,hclear⟩ := clear_circle hK hR1 hm (hfinite (3*R))
      (hcount (3*R) (by linarith))
    refine ⟨s,hs₁,fun x hx => ?_⟩
    have hxa (i : ℕ) : x ≠ z i := by
      intro he
      have hz : ‖z i‖ ≤ 3*R := by rw [← he,hx]; linarith
      have h := hclear i hz
      rw [← he,hx,sub_self,abs_zero] at h
      exact hd.not_ge h
    let near (i : ℕ) : ℝ := if ‖z i‖ ≤ 3*R then (m i : ℝ) else 0
    have hnear (i : ℕ) : 0 ≤ near i := by dsimp [near]; split <;> positivity
    have hper (i : ℕ) : (m i : ℝ)*ratioScore (z i) (w i) x ≤
        (if i<J then early i else 0)+D*near i + (12*M*R)*v i := by
      have hv : 0 ≤ v i := by dsimp [v]; positivity
      have hfac : 0 ≤ (12*M*R)*v i := by positivity
      by_cases hi : i<J
      · have hsmall : ‖z i‖+1 ≤ R := by
          have hsum := Finset.single_le_sum (f := fun j => ‖z j‖)
            (fun j _ => norm_nonneg (z j)) (Finset.mem_range.mpr hi)
          dsimp [R₀] at hR
          linarith
        have hd' : 1 ≤ ‖x-z i‖ := by linarith [norm_sub_norm_le x (z i)]
        have hlog : ratioScore (z i) (w i) x ≤
            logPlus ‖linearScale (w i)/linearScale (z i)‖ + M := by
          have hle := norm_ratio_general (hw i) (hxa i)
          apply (logPlus_mono hle).trans
          apply (logPlus_mul_le (norm_nonneg _) (by positivity)).trans
          apply add_le_add_right
          exact logPlus_of_le_one_add hM (add_le_add_right (div_le_self hM hd') _)
        rw [if_pos hi]
        exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
          (by linarith [mul_nonneg hD (hnear i)])
      · rw [if_neg hi,zero_add]
        have hlarge : 2*M+1 ≤ ‖z i‖ := (hJ i (by omega)).le
        by_cases hn : ‖z i‖ ≤ 3*R
        · have hgap : δ ≤ ‖x-z i‖ := (hclear i hn).trans (by
            rw [← hx]
            exact abs_norm_sub_norm_le _ _)
          have hscore := ratioScore_near_circle hM hRp hd hlarge (hw i)
            (show R ≤ ‖x‖ by rw [hx]; exact hs₁.le) (show ‖x‖ ≤ 2*R by rw [hx]; exact hs₂.le) hgap
          dsimp [near]
          rw [if_pos hn]
          calc
            _ ≤ (m i : ℝ)*D := mul_le_mul_of_nonneg_left hscore (by positivity)
            _ ≤ _ := by nlinarith
        · have hscore := ratioScore_far_circle hM hRp hlarge (lt_of_not_ge hn)
            (hw i) (show ‖x‖ ≤ 2*R by rw [hx]; exact hs₂.le)
          simp only [near,if_neg hn,mul_zero,zero_add]
          calc
            _ ≤ (m i : ℝ)*(12*M*R/(max 1 ‖z i‖)^2) :=
              mul_le_mul_of_nonneg_left hscore (by positivity)
            _ = _ := by dsimp [v]; ring
    have hpartial (N : ℕ) : ∑ i ∈ Finset.range N, (m i : ℝ)*ratioScore (z i) (w i) x ≤
        E+B*R-2*A*R := by
      have h₁ : ∑ i ∈ Finset.range N, (if i<J then early i else 0) ≤ E := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun i _ _ => hearly i)
      have h₂ : ∑ i ∈ Finset.range N, near i ≤ K*(3*R) := by
        dsimp only [near]
        rw [← Finset.sum_filter]
        exact hcount (3*R) (by linarith) _ (fun i hi => (Finset.mem_filter.mp hi).2)
      have h₃ : ∑ i ∈ Finset.range N, v i ≤ V :=
        hs.sum_le_tsum _ (fun i _ => by dsimp [v]; positivity)
      calc
        _ ≤ ∑ i ∈ Finset.range N, ((if i<J then early i else 0)+D*near i + (12*M*R)*v i) :=
          Finset.sum_le_sum (fun i _ => hper i)
        _ ≤ E+D*(K*(3*R))+(12*M*R)*V := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          gcongr
        _ = _ := by dsimp [B]; ring
    apply le_of_tendsto ((continuous_norm.tendsto (G x)).comp (hlim x hxa))
    refine Eventually.of_forall fun N => ?_
    refine (finite_modification_norm_le x N _ (hpartial N)).trans ?_
    calc
      _ ≤ (C*Real.exp (A*(2*R)))*Real.exp (E+B*R-2*A*R) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        refine (hF x).trans ?_
        gcongr
        rw [hx]
        exact hs₂.le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ⟨C*Real.exp (E+B*R₀), B, by positivity, hB, fun x => ?_⟩
  let R := R₀+‖x‖
  have hR : R₀ ≤ R := by dsimp [R]; linarith [norm_nonneg x]
  obtain ⟨s,hs,hcircle⟩ := hAnnulus R hR
  have hsp : 0 < s := by linarith
  have hball : x ∈ Metric.ball (0 : ℂ) s := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R] at hs
    linarith
  have hbound (y : ℂ) (hy : y ∈ frontier (Metric.ball (0 : ℂ) s)) :
      ‖G y‖ ≤ C*Real.exp (E+B*R) := by
    rw [frontier_ball _ hsp.ne', Metric.mem_sphere, dist_zero_right] at hy
    exact hcircle y hy
  refine (Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hG.diffContOnCl hbound (subset_closure hball)).trans_eq ?_
  dsimp [R]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring


private theorem ae_ne_real (q : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ q := by
  rw [ae_iff]
  simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
    (measure_singleton q : volume {q} = 0)

private theorem realWeight_nonneg (x : ℝ) : 0 ≤ realWeight x := by
  unfold realWeight
  positivity

private theorem realWeight_le_one (x : ℝ) : realWeight x ≤ 1 := by
  unfold realWeight
  apply inv_le_one_of_one_le₀
  nlinarith

private def weightedRatio (a b : ℂ) (x : ℝ) : ℝ :=
  ratioScore a b (x : ℂ) * realWeight x

private theorem weightedRatio_nonneg (a b : ℂ) (x : ℝ) : 0 ≤ weightedRatio a b x :=
  mul_nonneg (ratioScore_nonneg a b x) (realWeight_nonneg x)

private theorem weightedRatio_measurable (a b : ℂ) : Measurable (weightedRatio a b) :=
  ((ratioScore_measurable a b).comp Complex.continuous_ofReal.measurable).mul
    (by unfold realWeight; fun_prop)

private theorem rootKernel_away {x r : ℝ} (hr : 0 < r) (hx : r ≤ |x|) :
    rootKernel x ≤ (Real.sqrt r)⁻¹ := by
  apply inv_anti₀ (Real.sqrt_pos.2 hr)
  exact Real.sqrt_le_sqrt hx

private theorem windowKernel_eq {q r x : ℝ} (hx : |x-q| ≤ r) :
    windowKernel q r x = rootKernel (x-q) := by
  have h := abs_le.mp hx
  exact Set.indicator_of_mem (show x ∈ Icc (q-r) (q+r) from
    ⟨by linarith [h.1], by linarith [h.2]⟩) _

private theorem ratioScore_general_real {a b : ℂ} {M x : ℝ} (hw : ‖b-a‖ ≤ M)
    (hx : x ≠ a.re) :
    ratioScore a b (x : ℂ) ≤
      logPlus ‖linearScale b/linearScale a‖ + 2*Real.sqrt M*rootKernel (x-a.re) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hw
  have hxp : 0 < |x-a.re| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hxa : (x : ℂ) ≠ a := by
    intro h
    exact hx (by simpa only [Complex.ofReal_re] using congrArg Complex.re h)
  have hgap : |x-a.re| ≤ ‖(x : ℂ)-a‖ := by simpa using norm_sub_ge_abs_re a (x : ℂ)
  have hb := norm_ratio_general hw hxa
  apply (logPlus_mono hb).trans
  apply (logPlus_mul_le (norm_nonneg _) (by positivity)).trans
  apply add_le_add_right
  have hb' : 1+M/‖(x : ℂ)-a‖ ≤ 1+0+M/|x-a.re| := by
    simp only [add_zero]
    gcongr
  have hs := logPlus_sqrt_bound (show (0 : ℝ) ≤ 0 by rfl)
    (show 0 ≤ M/|x-a.re| by positivity) hb'
  rw [Real.sqrt_div hM] at hs
  simpa only [zero_add,rootKernel,div_eq_mul_inv,mul_assoc] using hs

private theorem weightedRatio_integrable {a b : ℂ} {M : ℝ} (hw : ‖b-a‖ ≤ M) :
    Integrable (weightedRatio a b) volume := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hw
  let A := logPlus ‖linearScale b/linearScale a‖
  let D := 2*Real.sqrt M
  have hA : 0 ≤ A := logPlus_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply ((integrable_inv_one_add_sq.const_mul (A+D)).add
    ((windowKernel_integrable (q := a.re) (r := 1) (by norm_num)).const_mul D)).mono'
    (weightedRatio_measurable a b).aestronglyMeasurable
  filter_upwards [ae_ne_real a.re] with x hx
  rw [Real.norm_of_nonneg (weightedRatio_nonneg a b x)]
  have h := ratioScore_general_real hw hx
  change weightedRatio a b x ≤ (A+D)*realWeight x+D*windowKernel a.re 1 x
  have hW := realWeight_nonneg x
  have hbound := mul_le_mul_of_nonneg_right h hW
  change weightedRatio a b x ≤ _ at hbound
  apply hbound.trans
  by_cases hc : |x-a.re| ≤ 1
  · rw [windowKernel_eq hc]
    change (A+D*rootKernel (x-a.re))*realWeight x ≤ _
    nlinarith [mul_nonneg hD hW, mul_nonneg (mul_nonneg hD (rootKernel_nonneg (x-a.re)))
      (sub_nonneg.mpr (realWeight_le_one x))]
  · have hroot : rootKernel (x-a.re) ≤ 1 := by
      simpa using (rootKernel_away (r := 1) (x := x-a.re) (by norm_num) (le_of_not_ge hc))
    change (A+D*rootKernel (x-a.re))*realWeight x ≤ _
    have hk := mul_nonneg hD (windowKernel_nonneg a.re 1 x)
    have hsmall := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hD) hW
    nlinarith

private theorem realWeight_large {x r : ℝ} (hr : 0 < r) (hx : r/2 ≤ |x|) :
    realWeight x ≤ 4/r^2 := by
  unfold realWeight
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hsq : (r/2)^2 ≤ |x|^2 := by gcongr
  rw [sq_abs] at hsq
  nlinarith

private theorem small_x_weighted_bound {a b : ℂ} {M x : ℝ}
    (hM : 0 ≤ M) (hr : 2*M+1 ≤ ‖a‖) (hw : ‖b-a‖ ≤ M) (hx : |x| ≤ ‖a‖/2) :
    weightedRatio a b x ≤ (8*M/(‖a‖*Real.sqrt ‖a‖))*realProfile x := by
  let r := ‖a‖
  have hp : 0 < r := by dsimp [r]; linarith
  have hnorm : ‖(x : ℂ)‖ = |x| := by simp
  have hgap : r/2 ≤ ‖(x : ℂ)-a‖ := by
    have hd := norm_sub_norm_le a (x : ℂ)
    rw [norm_sub_rev,hnorm] at hd
    dsimp [r]
    linarith
  have hxa : (x : ℂ) ≠ a := sub_ne_zero.mp
    (norm_pos_iff.mp ((by linarith : 0 < r/2).trans_le hgap))
  have ht : 0 ≤ 2*M*‖(x : ℂ)‖/(‖a‖*‖(x : ℂ)-a‖) := by positivity
  have hb := logPlus_of_le_one_add ht (norm_ratio_large hM hr hw hxa)
  have hsqrt' : Real.sqrt |x| ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith [hx])
  have hpos : 0 < Real.sqrt r := Real.sqrt_pos.2 hp
  have hratio : Real.sqrt |x|/Real.sqrt r ≤ 1 := (div_le_one hpos).2 hsqrt'
  have h₂ : ratioScore a b (x : ℂ) ≤ (8*M/(r*Real.sqrt r))*Real.sqrt |x| := by
    calc
      _ ≤ 2*M*‖(x : ℂ)‖/(r*‖(x : ℂ)-a‖) := hb
      _ ≤ 2*M*|x|/(r*(r/2)) := by rw [hnorm]; gcongr
      _ = ((4*M/(r*Real.sqrt r))*Real.sqrt |x|) *
          (Real.sqrt |x|/Real.sqrt r) := by
        field_simp
        rw [Real.sq_sqrt hp.le, Real.sq_sqrt (abs_nonneg x)]
        ring
      _ ≤ ((4*M/(r*Real.sqrt r))*Real.sqrt |x|)*1 := by gcongr
      _ ≤ _ := by
        rw [mul_one]
        gcongr
        linarith
  unfold weightedRatio realProfile
  rw [div_eq_mul_inv (Real.sqrt |x|), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (realWeight_nonneg x)

private theorem large_x_weighted_base {M x r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hx : r/2 ≤ |x|) :
    (4*M/r)*realWeight x ≤ (8*M/(r*Real.sqrt r))*realProfile x := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hle : Real.sqrt r ≤ 2*Real.sqrt |x| := by
    calc
      _ ≤ Real.sqrt (4*|x|) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
        norm_num
  have h : 4*M/r ≤ (8*M/(r*Real.sqrt r))*Real.sqrt |x| := by
    calc
      _ = (4*M/(r*Real.sqrt r))*Real.sqrt r := by field_simp
      _ ≤ (4*M/(r*Real.sqrt r))*(2*Real.sqrt |x|) := by gcongr
      _ = _ := by ring
  unfold realProfile
  rw [div_eq_mul_inv (Real.sqrt |x|), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (realWeight_nonneg x)

/- Close to the real projection the logarithmic loss is bounded by an integrable
inverse square root on a window. Away from it, one fixed integrable profile suffices. -/
set_option maxHeartbeats 700000 in
private theorem weightedRatio_large_bound {a b : ℂ} {M x : ℝ}
    (hM : 0 ≤ M) (hr : 2*M+1 ≤ ‖a‖) (hw : ‖b-a‖ ≤ M) (hx : x ≠ a.re) :
    weightedRatio a b x ≤
      (8*M/(‖a‖*Real.sqrt ‖a‖))*realProfile x +
      (8*Real.sqrt (2*M)/‖a‖^2)*windowKernel a.re ‖a‖ x := by
  let r := ‖a‖
  have hp : 0 < r := by dsimp [r]; linarith
  let D := 8*Real.sqrt (2*M)/r^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk := mul_nonneg hD (windowKernel_nonneg a.re r x)
  change weightedRatio a b x ≤ _ + D*windowKernel a.re r x
  by_cases hc : |x| ≤ r/2
  · exact (small_x_weighted_bound hM hr hw hc).trans (le_add_of_nonneg_right hk)
  have hc' : r/2 ≤ |x| := le_of_not_ge hc
  have hbase := large_x_weighted_base hM hp hc'
  have hxp : 0 < |x-a.re| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hxa : (x : ℂ) ≠ a := by
    intro h
    exact hx (by simpa only [Complex.ofReal_re] using congrArg Complex.re h)
  have hgap : |x-a.re| ≤ ‖(x : ℂ)-a‖ := by simpa using norm_sub_ge_abs_re a (x : ℂ)
  have hnorm : ‖linearFactor b (x : ℂ)/linearFactor a (x : ℂ)‖ ≤
      1+2*M/r+2*M/|x-a.re| :=
    (norm_ratio_away hM hr hw hxa).trans (by gcongr)
  by_cases hnear : |x-a.re| ≤ r
  · have hs := logPlus_sqrt_bound (show 0 ≤ 2*M/r by positivity)
      (show 0 ≤ 2*M/|x-a.re| by positivity) hnorm
    rw [Real.sqrt_div (show 0 ≤ 2*M by positivity)] at hs
    have hscore : ratioScore a b (x : ℂ) ≤ 2*M/r+2*Real.sqrt (2*M)*rootKernel (x-a.re) := by
      simpa only [ratioScore,rootKernel,div_eq_mul_inv,mul_assoc] using hs
    have hh := mul_le_mul_of_nonneg_right hscore (realWeight_nonneg x)
    change weightedRatio a b x ≤ _ at hh
    rw [windowKernel_eq hnear]
    refine hh.trans ?_
    rw [add_mul]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (by gcongr; norm_num) (realWeight_nonneg x)).trans hbase
    · calc
        _ ≤ (2*Real.sqrt (2*M)*rootKernel (x-a.re))*(4/r^2) := by
          exact mul_le_mul_of_nonneg_left (realWeight_large hp hc')
            (mul_nonneg (by positivity) (rootKernel_nonneg _))
        _ = _ := by dsimp [D]; ring
  · have hfar : r ≤ |x-a.re| := le_of_not_ge hnear
    have hl : ‖linearFactor b (x : ℂ)/linearFactor a (x : ℂ)‖ ≤ 1+4*M/r := by
      refine hnorm.trans ?_
      have hs : 2*M/|x-a.re| ≤ 2*M/r := by gcongr
      calc
        _ ≤ 1+2*M/r+2*M/r := add_le_add_right hs _
        _ = _ := by ring
    have hh := mul_le_mul_of_nonneg_right
      (logPlus_of_le_one_add (by positivity) hl) (realWeight_nonneg x)
    change weightedRatio a b x ≤ _ at hh
    exact hh.trans (hbase.trans (le_add_of_nonneg_right hk))

private theorem integral_weightedRatio_bound {a b : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hr : 2*M+1 ≤ ‖a‖) (hw : ‖b-a‖ ≤ M) :
    (∫ x, weightedRatio a b x) ≤
      (8*M*(∫ x, realProfile x)+32*Real.sqrt (2*M))/(‖a‖*Real.sqrt ‖a‖) := by
  let r := ‖a‖
  have hp : 0 < r := by dsimp [r]; linarith
  let A := 8*M/(r*Real.sqrt r)
  let D := 8*Real.sqrt (2*M)/r^2
  have hi := ((realProfile_integrable.const_mul A).add
    ((windowKernel_integrable (q := a.re) (r := r) hp.le).const_mul D))
  calc
    _ ≤ ∫ x, A*realProfile x + D*windowKernel a.re r x :=
      integral_mono_ae (weightedRatio_integrable hw) hi (by
        filter_upwards [ae_ne_real a.re] with x hx
        exact weightedRatio_large_bound hM hr hw hx)
    _ = _ := by
      rw [integral_add (realProfile_integrable.const_mul A)
        ((windowKernel_integrable hp.le).const_mul D),
        integral_const_mul, integral_const_mul,integral_windowKernel hp.le]
      dsimp only [A,D]
      change 8*M/(r*Real.sqrt r)*(∫ x, realProfile x) +
        8*Real.sqrt (2*M)/r^2*(4*Real.sqrt r) =
        (8*M*(∫ x, realProfile x)+32*Real.sqrt (2*M))/(r*Real.sqrt r)
      have hsimp : Real.sqrt r/r^2 = 1/(r*Real.sqrt r) := by
        apply (div_eq_div_iff (by positivity) (by positivity)).2
        calc
          _ = r*(Real.sqrt r)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hp.le]; ring
      calc
        _ = 8*M*(∫ x, realProfile x)/(r*Real.sqrt r) +
            32*Real.sqrt (2*M)*(Real.sqrt r/r^2) := by ring
        _ = _ := by rw [hsimp]; ring

private def realLogIntegralFunction (F : ℂ → ℂ) (x : ℝ) : ℝ :=
  logPlus ‖F (x : ℂ)‖ * realWeight x

private theorem realLogIntegralFunction_nonneg (F : ℂ → ℂ) (x : ℝ) :
    0 ≤ realLogIntegralFunction F x :=
  mul_nonneg (logPlus_nonneg _) (realWeight_nonneg x)

private theorem realLogIntegralFunction_eq (F : ℂ → ℂ) :
    realLogIntegralFunction F =
      (fun x : ℝ => max (Real.log ‖F (x : ℂ)‖) 0 / (1+x^2)) := by
  funext x
  rw [realLogIntegralFunction,logPlus_eq (norm_nonneg _),realWeight,div_eq_mul_inv]

private theorem realLogIntegralFunction_measurable {F : ℂ → ℂ} (hF : Continuous F) :
    Measurable (realLogIntegralFunction F) := by
  unfold realLogIntegralFunction
  exact (logPlus_continuous.measurable.comp
    (((hF.comp Complex.continuous_ofReal).norm).measurable)).mul
      (by unfold realWeight; fun_prop)

set_option maxHeartbeats 950000 in
private theorem perturbation_integrable {F G : ℂ → ℂ} {z w : ℕ → ℂ}
    {m : ℕ → ℕ} {M : ℝ}
    (hG : Continuous G) (hF : Integrable (realLogIntegralFunction F) volume)
    (hw : ∀ i, ‖w i-z i‖ ≤ M)
    (hproper : ∀ R : ℝ, ∀ᶠ n in atTop, R < ‖z n‖)
    (hs : Summable (fun i => (m i : ℝ)/(max 1 ‖z i‖*Real.sqrt (max 1 ‖z i‖))))
    (hlim : ∀ x : ℂ, (∀ i, x ≠ z i) →
      Tendsto (fun N : ℕ => F x*∏ i ∈ Finset.range N,
        (linearFactor (w i) x/linearFactor (z i) x)^m i) atTop (𝓝 (G x))) :
    Integrable (realLogIntegralFunction G) volume := by
  let u (i : ℕ) (x : ℝ) := (m i : ℝ)*weightedRatio (z i) (w i) x
  have hup (i : ℕ) (x : ℝ) : 0 ≤ u i x :=
    mul_nonneg (by positivity) (weightedRatio_nonneg _ _ _)
  have hui (i : ℕ) : Integrable (u i) volume :=
    (weightedRatio_integrable (hw i)).const_mul _
  have hM : 0 ≤ M := (norm_nonneg _).trans (hw 0)
  let D := 8*M*(∫ x, realProfile x)+32*Real.sqrt (2*M)
  have hD : 0 ≤ D := by
    have h : 0 ≤ (∫ x, realProfile x) := integral_nonneg realProfile_nonneg
    dsimp [D]
    positivity
  have hsum : Summable (fun i => ∫ x, u i x) := by
    apply (hs.mul_left D).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hproper (2*M+1)] with i hi
    rw [Real.norm_of_nonneg (integral_nonneg (hup i))]
    dsimp only [u]
    rw [integral_const_mul, max_eq_right (by linarith : 1≤‖z i‖)]
    calc
      _ ≤ (m i : ℝ)*(D/(‖z i‖*Real.sqrt ‖z i‖)) :=
        mul_le_mul_of_nonneg_left (integral_weightedRatio_bound hM hi.le (hw i)) (by positivity)
      _ = _ := by ring
  let B (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (realLogIntegralFunction F x) +
      ∑' i, ENNReal.ofReal (u i x)
  have hB : (∫⁻ x, B x) < ⊤ := by
    unfold B
    rw [lintegral_add_left' hF.aemeasurable.ennreal_ofReal,
      lintegral_tsum (fun i => (hui i).aemeasurable.ennreal_ofReal)]
    have huf (i : ℕ) : ∫⁻ x, ENNReal.ofReal (u i x) = ENNReal.ofReal (∫ x, u i x) :=
      (ofReal_integral_eq_lintegral_ofReal (hui i) (Filter.Eventually.of_forall (hup i))).symm
    simp_rw [huf]
    exact ENNReal.add_lt_top.mpr ⟨
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
        (realLogIntegralFunction_nonneg F))).mp hF.2, hsum.tsum_ofReal_lt_top⟩
  refine ⟨(realLogIntegralFunction_measurable hG).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (realLogIntegralFunction_nonneg G))]
  apply (lintegral_mono_ae ?_).trans_lt hB
  filter_upwards [eventually_countable_forall.2 (fun i : ℕ => ae_ne_real (z i).re)] with x hx
  have hxa (i : ℕ) : (x : ℂ) ≠ z i := by
    intro h
    exact hx i (by simpa only [Complex.ofReal_re] using congrArg Complex.re h)
  have hcont : Continuous (fun y : ℂ => ENNReal.ofReal (logPlus ‖y‖*realWeight x)) :=
    ENNReal.continuous_ofReal.comp ((logPlus_continuous.comp continuous_norm).mul continuous_const)
  apply le_of_tendsto ((hcont.tendsto (G (x : ℂ))).comp (hlim (x : ℂ) hxa))
  refine Eventually.of_forall fun N => ?_
  have hb := mul_le_mul_of_nonneg_right (logPlus_finite_modification_le
    (F := F) (a := z) (b := w) (m := m) (x : ℂ) N) (realWeight_nonneg x)
  rw [add_mul, Finset.sum_mul] at hb
  simp_rw [mul_assoc] at hb
  change _ ≤ realLogIntegralFunction F x+∑ i ∈ Finset.range N, u i x at hb
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  unfold B
  rw [ENNReal.ofReal_add (realLogIntegralFunction_nonneg F x)
    (Finset.sum_nonneg fun i _ => hup i x),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hup i x)]
  exact add_le_add le_rfl (ENNReal.summable.sum_le_tsum _ (fun _ _ => bot_le))

end

end OMA.S_mo_469227

open OMA.S_mo_469227 in
/-- Bounded shifts of the zeros of a Cartwright entire function again form a Cartwright
zero set. The construction uses the original orders and adds them when shifts coincide. -/
theorem OMA.solution : type_of% @OMA.S_mo_469227.main := by
  intro F z p hF hz hzrange hp
  obtain ⟨hFn,hFd,hFe,hFi⟩ := hF
  obtain ⟨M,hM⟩ := hp
  let m (i : ℕ) := analyticOrderNatAt F (z i)
  let w (i : ℕ) := z i+p i
  have hw (i : ℕ) : ‖w i-z i‖ ≤ M := by simpa [w] using hM i
  have hzF (i : ℕ) : F (z i) = 0 := by
    have h : z i ∈ Set.range z := ⟨i,rfl⟩
    rwa [hzrange] at h
  have hm (i : ℕ) : 0 < m i := order_positive hFd hFn (hzF i)
  have hfinite := finite_bounded_indices hFd hFn hz hzF
  have hproper := eventually_outside hfinite
  obtain ⟨K,hK,hcount⟩ := weighted_count hFd hFn hz hFe
  have hseries := summable_weighted_inverse hK (fun i => show 0 ≤ (m i : ℝ) by positivity) hcount
  have hsquare := inverse_square_summable (fun i => show 0 ≤ (m i : ℝ) by positivity) hseries
  obtain ⟨G,hGd,hGzero,hGlim⟩ := perturbation_entire hFd hFn hz hzrange hw hproper hsquare
  have hGn : G ≠ fun _ => 0 := by
    obtain ⟨x,hx⟩ := (eventually_countable_forall.2 (fun i : ℕ => ae_ne_real (w i).re)).exists
    intro h
    have hg : G (x : ℂ) = 0 := by rw [h]
    obtain ⟨i,hi⟩ := (hGzero (x : ℂ)).mp hg
    exact hx i (by simpa only [Complex.ofReal_re] using congrArg Complex.re hi.symm)
  have hGe := perturbation_exponential hGd hFe hm hw hfinite hproper hK hcount hsquare hGlim
  have hGi := perturbation_integrable hGd.continuous
    (by rwa [realLogIntegralFunction_eq]) hw hproper hseries hGlim
  rw [realLogIntegralFunction_eq] at hGi
  exact ⟨G,⟨hGn,hGd,hGe,hGi⟩,Set.ext (fun x => (hGzero x).symm)⟩
