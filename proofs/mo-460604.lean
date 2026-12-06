import OMAStatements.S_mo_460604
open OMA.S_mo_460604
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace OMA460604

noncomputable def p (n : ℕ) : ℝ≥0∞ := (1 / 2) ^ n * (1 / 8)

def a (n : ℕ) : ℝ := 2 ^ n

lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a
  positivity

lemma p_le (n : ℕ) : p n ≤ 1 / 8 := by
  unfold p
  calc
    (1 / 2 : ℝ≥0∞) ^ n * (1 / 8) ≤ 1 * (1 / 8) := by
      gcongr
      exact pow_le_one₀ (by positivity) (by norm_num)
    _ = _ := one_mul _

lemma pp_le (n : ℕ) : p n + p n ≤ 1 := by
  calc
    p n + p n ≤ 1 / 8 + 1 / 8 := add_le_add (p_le n) (p_le n)
    _ ≤ 1 := by
      have hf : (1 / 8 : ℝ≥0∞) ≠ ⊤ := by norm_num
      apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hf, hf⟩) (by norm_num)).1
      rw [ENNReal.toReal_add hf hf]
      norm_num [ENNReal.toReal_div]

noncomputable def marginal (n : ℕ) : Measure ℝ :=
  (1 - (p n + p n)) • Measure.dirac 0 +
    (p n • Measure.dirac (a n) + p n • Measure.dirac (-a n))

instance marginalProb (n : ℕ) : IsProbabilityMeasure (marginal n) where
  measure_univ := by
    simpa [marginal] using tsub_add_cancel_of_le (pp_le n)

noncomputable def P : Measure (ℕ → ℝ) := Measure.infinitePi marginal

instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

def X (n : ℕ) (ω : ℕ → ℝ) : ℝ := ω n

lemma xm (n : ℕ) : Measurable (X n) := measurable_pi_apply n

lemma xp (n : ℕ) : MeasurePreserving (X n) P (marginal n) :=
  measurePreserving_eval_infinitePi marginal n

lemma xi : iIndepFun X P := by
  exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

lemma marginal_int (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (marginal n) := by
  unfold marginal
  have hd (x : ℝ) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  have hp : p n ≠ ⊤ := ne_of_lt ((p_le n).trans_lt (by norm_num))
  have hz : 1 - (p n + p n) ≠ ⊤ :=
    ne_of_lt ((tsub_le_self : (1 : ℝ≥0∞) - (p n + p n) ≤ 1).trans_lt (by norm_num))
  exact ((hd 0).smul_measure hz).add_measure
    (((hd (a n)).smul_measure hp).add_measure ((hd (-a n)).smul_measure hp))

lemma marginal_formula (n : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂marginal n =
      (1 - (p n + p n)).toReal * f 0 + ((p n).toReal * f (a n) + (p n).toReal * f (-a n)) := by
  have hd (x : ℝ) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  have hp : p n ≠ ⊤ := ne_of_lt ((p_le n).trans_lt (by norm_num))
  have hz : 1 - (p n + p n) ≠ ⊤ :=
    ne_of_lt ((tsub_le_self : (1 : ℝ≥0∞) - (p n + p n) ≤ 1).trans_lt (by norm_num))
  unfold marginal
  rw [integral_add_measure ((hd 0).smul_measure hz)
    (((hd (a n)).smul_measure hp).add_measure ((hd (-a n)).smul_measure hp))]
  rw [integral_add_measure ((hd (a n)).smul_measure hp) ((hd (-a n)).smul_measure hp)]
  simp [integral_smul_measure, smul_eq_mul]

lemma xint (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun ω => f (X n ω)) P :=
  ((xp n).integrable_comp hf.aestronglyMeasurable).2 (marginal_int n f)

lemma xformula (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω, f (X n ω) ∂P =
      (1 - (p n + p n)).toReal * f 0 + ((p n).toReal * f (a n) + (p n).toReal * f (-a n)) := by
  rw [← marginal_formula n f, ← (xp n).map_eq, integral_map (xm n).aemeasurable]
  exact hf.aestronglyMeasurable

lemma xmean (n : ℕ) : ∫ ω, X n ω ∂P = 0 := by
  simpa using xformula n id measurable_id

lemma xsq (n : ℕ) : ∫ ω, X n ω ^ 2 ∂P = 2 ^ n / 4 := by
  rw [xformula n (fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, neg_sq]
  simp [p, a, ENNReal.toReal_mul, ENNReal.toReal_pow]
  field_simp
  ring

lemma xprod (i j : ℕ) : Integrable (fun ω => X i ω * X j ω) P := by
  by_cases h : i = j
  · subst j
    have hs : Integrable (fun ω => X i ω ^ 2) P := xint i (fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)
    simpa only [pow_two] using hs
  · exact (xi.indepFun h).integrable_mul (xint i id measurable_id) (xint j id measurable_id)

lemma s2_eq (n : ℕ) : s2 P X n = ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i / 4) := by
  unfold s2 S
  simp only [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => xprod i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => xprod i j), Finset.sum_eq_single i]
  · simpa only [pow_two] using xsq i
  · intro j _ hj
    change ∫ ω, (X i * X j) ω ∂P = 0
    rw [(xi.indepFun hj.symm).integral_mul_eq_mul_integral
      (xm i).aestronglyMeasurable (xm j).aestronglyMeasurable, xmean, zero_mul]
  · exact fun h => (h hi).elim

lemma diverges : Tendsto (fun n => s P X n) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n / 4) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) (b * 4)] with n hn
    exact (le_div_iff₀ (by norm_num)).2 hn
  have h : Tendsto (fun n => s2 P X (n + 1)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (Eventually.of_forall ?_) hpow
    intro n
    change (2 : ℝ) ^ n / 4 ≤ s2 P X (n + 1)
    rw [s2_eq]
    exact Finset.single_le_sum (f := fun i : ℕ => (2 : ℝ) ^ i / 4)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  exact Real.tendsto_sqrt_atTop.comp ((tendsto_add_atTop_iff_nat 1).1 h)

def bad (n : ℕ) : Set (ℕ → ℝ) := (X n) ⁻¹' ({0} : Set ℝ)ᶜ

lemma bad_measurable (n : ℕ) : MeasurableSet (bad n) :=
  (measurableSet_singleton (0 : ℝ)).compl.preimage (xm n)

lemma bad_measure (n : ℕ) : P (bad n) = p n + p n := by
  unfold bad
  rw [(xp n).measure_preimage (measurableSet_singleton (0 : ℝ)).compl.nullMeasurableSet]
  simp [marginal, Measure.dirac_apply', (a_pos n).ne']

lemma total_bad : (∑' n, P (bad n)) = 1 / 2 := by
  simp only [bad_measure, p, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  norm_num
  have hf : (8 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have hm : (2 : ℝ≥0∞) * 8⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hf
  have ha : (2 : ℝ≥0∞) * 8⁻¹ + 2 * 8⁻¹ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hm, hm⟩
  have hb : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have hh : ((2 : ℝ≥0∞) * 8⁻¹ + 2 * 8⁻¹).toReal = ((2 : ℝ≥0∞)⁻¹).toReal := by
    rw [ENNReal.toReal_add hm hm]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  simpa only [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb] using congrArg ENNReal.ofReal hh

lemma eventual_zero : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = 0 := by
  have hb := ae_eventually_notMem (μ := P) (s := bad) (by rw [total_bad]; norm_num)
  simpa [bad] using hb

lemma zero_set_measure : P (⋃ n, bad n) < 1 := by
  calc
    P (⋃ n, bad n) ≤ ∑' n, P (bad n) := measure_iUnion_le _
    _ < 1 := by rw [total_bad]; norm_num

lemma R_zero (ω : ℕ → ℝ) (h : ω ∉ ⋃ n, bad n) (n : ℕ) : R X n ω = 0 := by
  have hh (i : ℕ) : X i ω = 0 := by
    simpa [bad] using (fun hi : ω ∈ bad i => h (mem_iUnion.2 ⟨i, hi⟩))
  simp [R, S, hh]

end OMA460604

open OMA460604 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460604.main) := by
  intro h
  have he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω| ≤ M P X n := by
    filter_upwards [eventual_zero] with ω hω
    filter_upwards [hω] with n hn
    rw [hn, abs_zero]
    unfold M s
    positivity
  have hc := h (ℕ → ℝ) P X xm xi
    (fun n => ⟨xint n id measurable_id, xmean n⟩)
    (fun n => xint n (fun x : ℝ => x ^ 2) (measurable_id.pow_const 2)) diverges he
  rw [ae_iff] at hc
  have hz : P ((⋃ n, bad n)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hc
    change ¬ limsup (fun n => R X n ω) atTop = 1
    have hr : (fun n => R X n ω) = fun _ => 0 := funext (R_zero ω hω)
    rw [hr, limsup_const]
    norm_num
  rw [measure_compl (MeasurableSet.iUnion bad_measurable) (measure_ne_top P _),
    measure_univ] at hz
  exact (tsub_pos_of_lt zero_set_measure).ne' hz
