import OMAStatements.S_mo_301487
import Mathlib

-- Proof of mo-301487: integral elements of Q_p[[X]] over Z_p[[X]] have coefficients
-- bounded by C * p^(r n). Take a minimal-degree polynomial with geometrically bounded
-- coefficients vanishing at F, so F is a simple root; shift F = F0 + X^(m+1) G by a
-- truncation (Newton/Tougeron), giving G = c + X * sum E_j G^j, and bound the coefficient
-- recursion using the ultrametric inequality.

namespace OMA.P301487

open PowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- weighted coefficient bound -/
def Wb (M l : ℝ) (G : PowerSeries ℚ_[p]) : Prop := ∀ n, ‖coeff n G‖ ≤ M * l ^ n

/-- coefficients grow at most geometrically -/
def Tame (G : PowerSeries ℚ_[p]) : Prop := ∃ M l : ℝ, 0 ≤ M ∧ 1 ≤ l ∧ Wb M l G

lemma norm_sum_le' {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Padic.nonarchimedean _ _)
      (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma Wb.nonneg {M l : ℝ} {G : PowerSeries ℚ_[p]} (h : Wb M l G) : 0 ≤ M := by
  have := h 0
  simp only [pow_zero, mul_one] at this
  exact le_trans (norm_nonneg _) this

lemma Wb.mono {M l M' l' : ℝ} {G : PowerSeries ℚ_[p]} (h : Wb M l G) (hM : M ≤ M')
    (hl : l ≤ l') (hl0 : 0 ≤ l) : Wb M' l' G := by
  intro n
  have hM0 := h.nonneg
  calc ‖coeff n G‖ ≤ M * l ^ n := h n
    _ ≤ M' * l' ^ n := by
      apply mul_le_mul hM (pow_le_pow_left₀ hl0 hl n) (by positivity) (by linarith)

lemma Wb.add {M l : ℝ} {A B : PowerSeries ℚ_[p]} (hA : Wb M l A) (hB : Wb M l B) :
    Wb M l (A + B) := by
  intro n
  rw [map_add]
  exact le_trans (Padic.nonarchimedean _ _) (max_le (hA n) (hB n))

lemma Wb.neg {M l : ℝ} {A : PowerSeries ℚ_[p]} (hA : Wb M l A) : Wb M l (-A) := by
  intro n
  rw [map_neg, norm_neg]
  exact hA n

lemma Wb.zero {M l : ℝ} (hM : 0 ≤ M) (hl : 0 ≤ l) : Wb M l (0 : PowerSeries ℚ_[p]) := by
  intro n
  simp only [map_zero, norm_zero]
  positivity

lemma Wb.mul {M1 M2 l : ℝ} {A B : PowerSeries ℚ_[p]} (hA : Wb M1 l A) (hB : Wb M2 l B)
    (hl : 0 ≤ l) : Wb (M1 * M2) l (A * B) := by
  intro n
  have h1 := hA.nonneg
  have h2 := hB.nonneg
  rw [coeff_mul]
  apply norm_sum_le' _ _ _ (by positivity)
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul]
  calc ‖coeff x.1 A‖ * ‖coeff x.2 B‖ ≤ (M1 * l ^ x.1) * (M2 * l ^ x.2) :=
        mul_le_mul (hA _) (hB _) (norm_nonneg _) (by positivity)
    _ = M1 * M2 * l ^ n := by rw [← hx, pow_add]; ring

lemma Wb.one {l : ℝ} (hl : 0 ≤ l) : Wb 1 l (1 : PowerSeries ℚ_[p]) := by
  intro n
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp only [norm_zero, one_mul]; positivity

lemma Wb.pow {M l : ℝ} {A : PowerSeries ℚ_[p]} (hA : Wb M l A) (hl : 0 ≤ l) :
    ∀ j : ℕ, Wb (M ^ j) l (A ^ j) := by
  intro j
  induction j with
  | zero => simpa using Wb.one hl
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul hA hl

lemma Wb.C (a : ℚ_[p]) {l : ℝ} (hl : 0 ≤ l) : Wb ‖a‖ l (PowerSeries.C a) := by
  intro n
  rw [coeff_C]
  split_ifs with h
  · subst h; simp
  · simp only [norm_zero]; positivity

lemma Wb.X_pow_mul {M l : ℝ} {B : PowerSeries ℚ_[p]} (hB : Wb M l B) (hl : 1 ≤ l) (k : ℕ) :
    Wb M l (X ^ k * B) := by
  intro n
  have hM := hB.nonneg
  rw [coeff_X_pow_mul']
  split_ifs with h
  · calc ‖coeff (n - k) B‖ ≤ M * l ^ (n - k) := hB _
      _ ≤ M * l ^ n := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact pow_le_pow_right₀ hl (Nat.sub_le n k)
  · simp only [norm_zero]; positivity

lemma Wb.of_X_pow_mul {M l : ℝ} {B : PowerSeries ℚ_[p]} (k : ℕ) (hB : Wb M l (X ^ k * B))
    (hl : 0 ≤ l) : Wb (M * l ^ k) l B := by
  intro n
  have := hB (n + k)
  rw [coeff_X_pow_mul] at this
  calc ‖coeff n B‖ ≤ M * l ^ (n + k) := this
    _ = M * l ^ k * l ^ n := by rw [pow_add]; ring

lemma Tame.add {A B : PowerSeries ℚ_[p]} (hA : Tame A) (hB : Tame B) : Tame (A + B) := by
  obtain ⟨M1, l1, h1, k1, w1⟩ := hA
  obtain ⟨M2, l2, h2, k2, w2⟩ := hB
  refine ⟨max M1 M2, max l1 l2, le_trans h1 (le_max_left _ _), le_trans k1 (le_max_left _ _), ?_⟩
  exact (w1.mono (le_max_left _ _) (le_max_left _ _) (by linarith)).add
    (w2.mono (le_max_right _ _) (le_max_right _ _) (by linarith))

lemma Tame.neg {A : PowerSeries ℚ_[p]} (hA : Tame A) : Tame (-A) := by
  obtain ⟨M, l, h, k, w⟩ := hA
  exact ⟨M, l, h, k, w.neg⟩

lemma Tame.sub {A B : PowerSeries ℚ_[p]} (hA : Tame A) (hB : Tame B) : Tame (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

lemma Tame.mul {A B : PowerSeries ℚ_[p]} (hA : Tame A) (hB : Tame B) : Tame (A * B) := by
  obtain ⟨M1, l1, h1, k1, w1⟩ := hA
  obtain ⟨M2, l2, h2, k2, w2⟩ := hB
  refine ⟨M1 * M2, max l1 l2, by positivity, le_trans k1 (le_max_left _ _), ?_⟩
  exact (w1.mono le_rfl (le_max_left _ _) (by linarith)).mul
    (w2.mono le_rfl (le_max_right _ _) (by linarith)) (by positivity)

lemma Tame.pow {A : PowerSeries ℚ_[p]} (hA : Tame A) (j : ℕ) : Tame (A ^ j) := by
  obtain ⟨M, l, h, k, w⟩ := hA
  exact ⟨M ^ j, l, by positivity, k, w.pow (by linarith) j⟩

lemma Tame.zero : Tame (0 : PowerSeries ℚ_[p]) := ⟨0, 1, le_rfl, le_rfl, Wb.zero le_rfl zero_le_one⟩

lemma Tame.C (a : ℚ_[p]) : Tame (PowerSeries.C a) :=
  ⟨‖a‖, 1, norm_nonneg _, le_rfl, Wb.C a zero_le_one⟩

lemma Tame.X_pow_mul {B : PowerSeries ℚ_[p]} (hB : Tame B) (k : ℕ) : Tame (X ^ k * B) := by
  obtain ⟨M, l, h, k', w⟩ := hB
  exact ⟨M, l, h, k', w.X_pow_mul k' k⟩

lemma Tame.X_pow (k : ℕ) : Tame (X ^ k : PowerSeries ℚ_[p]) := by
  have := (Tame.C (1 : ℚ_[p])).X_pow_mul k
  simpa using this

lemma Tame.of_X_pow_mul {B : PowerSeries ℚ_[p]} (k : ℕ) (hB : Tame (X ^ k * B)) : Tame B := by
  obtain ⟨M, l, h, k', w⟩ := hB
  exact ⟨M * l ^ k, l, by positivity, k', w.of_X_pow_mul k (by linarith)⟩

lemma Tame.sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ_[p]) (h : ∀ i ∈ s, Tame (f i)) :
    Tame (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma Tame.natCast_mul {A : PowerSeries ℚ_[p]} (hA : Tame A) (n : ℕ) :
    Tame ((n : PowerSeries ℚ_[p]) * A) := by
  have : (n : PowerSeries ℚ_[p]) = PowerSeries.C (n : ℚ_[p]) := by simp
  rw [this]; exact (Tame.C _).mul hA

lemma Tame.coe_poly (P : Polynomial ℚ_[p]) : Tame (P : PowerSeries ℚ_[p]) := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, 1,
    Finset.sum_nonneg (fun i _ => norm_nonneg _), le_rfl, ?_⟩
  intro n
  rw [Polynomial.coeff_coe, one_pow, mul_one]
  by_cases hn : n ≤ P.natDegree
  · exact Finset.single_le_sum (f := fun i => ‖P.coeff i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact Finset.sum_nonneg (fun i _ => norm_nonneg _)

lemma Tame.eval (Q : Polynomial (PowerSeries ℚ_[p])) (hQ : ∀ i, Tame (Q.coeff i))
    {x : PowerSeries ℚ_[p]} (hx : Tame x) : Tame (Q.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Tame.sum _ _ fun i _ => (hQ i).mul (hx.pow i)

lemma Tame.map (a : PowerSeries ℤ_[p]) :
    Tame (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) a) := by
  refine ⟨1, 1, zero_le_one, le_rfl, fun n => ?_⟩
  rw [coeff_map, one_pow, mul_one]
  exact (coeff n a).norm_le_one

lemma common_bound (E : ℕ → PowerSeries ℚ_[p]) :
    ∀ N : ℕ, (∀ j ≤ N, Tame (E j)) →
      ∃ M l : ℝ, 0 ≤ M ∧ 1 ≤ l ∧ ∀ j ≤ N, Wb M l (E j) := by
  intro N
  induction N with
  | zero =>
    intro h
    obtain ⟨M, l, hM, hl, w⟩ := h 0 le_rfl
    exact ⟨M, l, hM, hl, fun j hj => by
      obtain rfl : j = 0 := by omega
      exact w⟩
  | succ N ih =>
    intro h
    obtain ⟨M1, l1, h1, k1, w1⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨M2, l2, h2, k2, w2⟩ := h (N + 1) le_rfl
    refine ⟨max M1 M2, max l1 l2, le_trans h1 (le_max_left _ _), le_trans k1 (le_max_left _ _),
      fun j hj => ?_⟩
    by_cases hjN : j ≤ N
    · exact (w1 j hjN).mono (le_max_left _ _) (le_max_left _ _) (by linarith)
    · obtain rfl : j = N + 1 := by omega
      exact w2.mono (le_max_right _ _) (le_max_right _ _) (by linarith)

lemma coeff_eq_of_dvd {A B : PowerSeries ℚ_[p]} (n : ℕ) (h : X ^ (n + 1) ∣ A - B) :
    coeff n A = coeff n B := by
  have := PowerSeries.X_pow_dvd_iff.mp h n (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- coefficient recursion bound -/
theorem recursion_bound (c : PowerSeries ℚ_[p]) (E : ℕ → PowerSeries ℚ_[p]) (N : ℕ)
    (G : PowerSeries ℚ_[p]) (Mc ME l0 : ℝ) (hl0 : 1 ≤ l0) (hc : Wb Mc l0 c)
    (hE : ∀ j ≤ N, Wb ME l0 (E j))
    (hG : G = c + X * ∑ j ∈ Finset.range (N + 1), E j * G ^ j) : Tame G := by
  have hMc := hc.nonneg
  set M := max 1 Mc with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hME : 0 ≤ ME := (hE 0 (Nat.zero_le _)).nonneg
  set l := max l0 (ME * M ^ N) with hldef
  have hl0l : l0 ≤ l := le_max_left _ _
  have hl1 : 1 ≤ l := le_trans hl0 hl0l
  have hcl : ∀ n, ‖coeff n c‖ ≤ M * l ^ n := fun n =>
    (hc.mono (le_max_right _ _) hl0l (by linarith)) n
  have key : ∀ n, ∀ i ≤ n, ‖coeff i G‖ ≤ M * l ^ i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [hG, map_add, coeff_zero_eq_constantCoeff_apply (X * _), map_mul, constantCoeff_X,
        zero_mul, add_zero]
      exact hcl 0
    | succ n ih =>
      intro i hi
      by_cases hin : i ≤ n
      · exact ih i hin
      obtain rfl : i = n + 1 := by omega
      set G' : PowerSeries ℚ_[p] := (trunc (n + 1) G : PowerSeries ℚ_[p]) with hG'
      have wG' : Wb M l G' := by
        intro k
        rw [hG', Polynomial.coeff_coe, coeff_trunc]
        split_ifs with hk
        · exact ih k (by omega)
        · simp only [norm_zero]; positivity
      have hdiff : X ^ (n + 1) ∣ G - G' := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro k hk
        rw [map_sub, hG', Polynomial.coeff_coe, coeff_trunc, if_pos hk, sub_self]
      have hterm : ∀ j ∈ Finset.range (N + 1),
          ‖coeff n (E j * G ^ j)‖ ≤ M * l ^ (n + 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hcoe : coeff n (E j * G ^ j) = coeff n (E j * G' ^ j) := by
          apply coeff_eq_of_dvd
          rw [← mul_sub]
          exact Dvd.dvd.mul_left (dvd_trans hdiff (sub_dvd_pow_sub_pow _ _ _)) _
        rw [hcoe]
        have w := ((hE j (by omega)).mono le_rfl hl0l (by linarith)).mul
          (wG'.pow (by linarith) j) (by linarith)
        calc ‖coeff n (E j * G' ^ j)‖ ≤ ME * M ^ j * l ^ n := w n
          _ ≤ ME * M ^ N * l ^ n := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ hME
            exact pow_le_pow_right₀ hM1 (by omega)
          _ ≤ l * l ^ n := by
            apply mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ ≤ M * l ^ (n + 1) := by
            rw [pow_succ]
            have : 0 ≤ l ^ n * l := by positivity
            calc l * l ^ n = 1 * (l ^ n * l) := by ring
              _ ≤ M * (l ^ n * l) := mul_le_mul_of_nonneg_right hM1 this
      rw [hG, map_add, coeff_succ_X_mul, map_sum]
      exact le_trans (Padic.nonarchimedean _ _)
        (max_le (hcl _) (norm_sum_le' _ _ _ (by positivity) hterm))
  exact ⟨M, l, by linarith, hl1, fun n => key n n le_rfl⟩


theorem recursion_tame (c : PowerSeries ℚ_[p]) (E : ℕ → PowerSeries ℚ_[p]) (N : ℕ)
    (G : PowerSeries ℚ_[p]) (hc : Tame c) (hE : ∀ j ≤ N, Tame (E j))
    (hG : G = c + X * ∑ j ∈ Finset.range (N + 1), E j * G ^ j) : Tame G := by
  obtain ⟨Mc, lc, hMc, hlc, wc⟩ := hc
  obtain ⟨ME, lE, hME, hlE, wE⟩ := common_bound E N hE
  exact recursion_bound c E N G Mc ME (max lc lE) (le_trans hlc (le_max_left _ _))
    (wc.mono le_rfl (le_max_left _ _) (by linarith))
    (fun j hj => (wE j hj).mono le_rfl (le_max_right _ _) (by linarith)) hG

lemma Tame.inv (u : PowerSeries ℚ_[p]) (hu : Tame u) (h0 : constantCoeff u ≠ 0) :
    Tame u⁻¹ := by
  set a := constantCoeff u with ha
  obtain ⟨w, hw⟩ : X ∣ u - PowerSeries.C a := by
    rw [PowerSeries.X_dvd_iff]; simp [a]
  have hwT : Tame w := Tame.of_X_pow_mul 1 (by rw [pow_one, ← hw]; exact hu.sub (Tame.C a))
  have hV : u⁻¹ * u = 1 := PowerSeries.inv_mul_cancel u h0
  have hCa : PowerSeries.C a⁻¹ * PowerSeries.C a = (1 : PowerSeries ℚ_[p]) := by
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  have hu' : u = PowerSeries.C a + X * w := by rw [← hw]; ring
  apply recursion_tame (PowerSeries.C a⁻¹)
    (fun j => if j = 1 then -(PowerSeries.C a⁻¹ * w) else 0) 1 _ (Tame.C _)
  · intro j _
    split_ifs
    · exact ((Tame.C _).mul hwT).neg
    · exact Tame.zero
  · have hV2 : u⁻¹ * (PowerSeries.C a + X * w) = 1 := by rw [← hu']; exact hV
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [if_neg zero_ne_one, ↓reduceIte, zero_mul, zero_add, pow_one]
    linear_combination (PowerSeries.C a⁻¹) * hV2 - u⁻¹ * hCa

theorem tame_of_integral (F : PowerSeries ℚ_[p])
    (hF : (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])).IsIntegralElem F) : Tame F := by
  classical
  obtain ⟨P, hPm, hP⟩ := hF
  have hex : ∃ d, ∃ Q : Polynomial (PowerSeries ℚ_[p]), Q ≠ 0 ∧ Q.natDegree = d ∧
      Q.eval F = 0 ∧ ∀ i, Tame (Q.coeff i) := by
    refine ⟨_, P.map (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])), (hPm.map _).ne_zero, rfl, ?_, ?_⟩
    · rw [Polynomial.eval_map]; exact hP
    · intro i; rw [Polynomial.coeff_map]; exact Tame.map _
  obtain ⟨Q, hQ0, hQd, hQF, hQt⟩ := Nat.find_spec hex
  have hdt : ∀ i, Tame (Q.derivative.coeff i) := by
    intro i
    rw [Polynomial.coeff_derivative]
    have := (hQt (i + 1)).natCast_mul (i + 1)
    convert this using 1
    push_cast; ring
  have hdeg : Q.natDegree ≠ 0 := by
    intro h0
    have hQC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hQC, Polynomial.eval_C] at hQF
    apply hQ0
    rw [hQC, hQF, map_zero]
  have hD : Q.derivative.eval F ≠ 0 := by
    intro hz
    have hlt := Polynomial.natDegree_derivative_lt hdeg
    have hne : Q.derivative ≠ 0 := by
      intro h
      have h2 := congrArg (fun R => R.coeff (Q.natDegree - 1)) h
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h2
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hdeg)] at h2
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact hQ0 (Polynomial.leadingCoeff_eq_zero.mp h3)
      · have h4 := congrArg (constantCoeff (R := ℚ_[p])) h3
        rw [map_add, map_natCast, map_one, map_zero] at h4
        norm_cast at h4
    exact Nat.find_min hex (hQd ▸ hlt) ⟨_, hne, rfl, hz, hdt⟩
  set D := Q.derivative.eval F with hDdef
  have hexm : ∃ n, coeff n D ≠ 0 := by
    by_contra h
    push Not at h
    apply hD
    ext n
    simp [h n]
  set m := Nat.find hexm with hmdef
  have hm : coeff m D ≠ 0 := Nat.find_spec hexm
  have hlt : ∀ i < m, coeff i D = 0 := fun i hi => by
    have := Nat.find_min hexm hi
    push Not at this
    exact this
  set F0 : PowerSeries ℚ_[p] := (trunc (m + 1) F : PowerSeries ℚ_[p]) with hF0
  have hF0t : Tame F0 := Tame.coe_poly _
  obtain ⟨G, hG⟩ : X ^ (m + 1) ∣ F - F0 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, hF0, Polynomial.coeff_coe, coeff_trunc, if_pos hk, sub_self]
  set D1 := Q.derivative.eval F0 with hD1def
  have hD1t : Tame D1 := Tame.eval _ hdt hF0t
  have hDD1 : X ^ (m + 1) ∣ D - D1 := by
    have := Polynomial.sub_dvd_eval_sub F F0 Q.derivative
    rw [hG] at this
    exact dvd_trans (dvd_mul_right _ _) this
  have hcoD1 : ∀ i ≤ m, coeff i D1 = coeff i D := fun i hi =>
    (coeff_eq_of_dvd i (dvd_trans (pow_dvd_pow X (by omega)) hDD1)).symm
  obtain ⟨u0, hu0⟩ : X ^ m ∣ D1 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [hcoD1 i hi.le]
    exact hlt i hi
  have hu0c : constantCoeff u0 ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have h1 : coeff (0 + m) (X ^ m * u0) = coeff 0 u0 := coeff_X_pow_mul _ _ _
    rw [← hu0, zero_add, hcoD1 m le_rfl] at h1
    rw [← h1]
    exact hm
  have hu0t : Tame u0 := Tame.of_X_pow_mul m (hu0 ▸ hD1t)
  set T := Polynomial.taylor F0 Q with hTdef
  have hTt : ∀ j, Tame (T.coeff j) := by
    intro j
    rw [hTdef, Polynomial.taylor_coeff]
    apply Tame.eval _ _ hF0t
    intro i
    rw [Polynomial.hasseDeriv_coeff]
    exact (hQt _).natCast_mul _
  have hTdeg : T.natDegree = Q.natDegree := Polynomial.natDegree_taylor _ _
  obtain ⟨N', hN'⟩ : ∃ N', Q.natDegree = N' + 1 := ⟨Q.natDegree - 1, by omega⟩
  have hF' : F = X ^ (m + 1) * G + F0 := by rw [← hG]; ring
  have hzero : T.eval (X ^ (m + 1) * G) = 0 := by
    rw [hTdef, Polynomial.taylor_eval, ← hF']
    exact hQF
  rw [Polynomial.eval_eq_sum_range, hTdeg, hN', Finset.sum_range_succ',
    Finset.sum_range_succ'] at hzero
  have hT1 : T.coeff 1 = X ^ m * u0 := by rw [hTdef, Polynomial.taylor_coeff_one, ← hu0]
  set S := ∑ j ∈ Finset.range N', T.coeff (j + 2) * X ^ ((m + 1) * j) * G ^ (j + 2) with hS
  have hsum : ∑ j ∈ Finset.range N', T.coeff (j + 1 + 1) * (X ^ (m + 1) * G) ^ (j + 1 + 1) =
      X ^ (2 * m + 1) * X * S := by
    rw [hS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, ← pow_mul, show (m + 1) * (j + 1 + 1) = (2 * m + 1) + 1 + (m + 1) * j by ring,
      pow_add, pow_add, pow_one]
    ring
  rw [hsum, zero_add, hT1] at hzero
  set b := -(u0 * G + X * S) with hb
  have hT0 : T.coeff 0 = X ^ (2 * m + 1) * b := by
    rw [hb]
    have e : X ^ (2 * m + 1) = (X ^ m * X ^ (m + 1) : PowerSeries ℚ_[p]) := by
      rw [← pow_add]; congr 1; ring
    rw [e]
    linear_combination hzero
  have hbt : Tame b := Tame.of_X_pow_mul (2 * m + 1) (hT0 ▸ hTt 0)
  have hV : u0⁻¹ * u0 = 1 := PowerSeries.inv_mul_cancel u0 hu0c
  have hVt : Tame u0⁻¹ := Tame.inv u0 hu0t hu0c
  have hGt : Tame G := by
    apply recursion_tame (-(u0⁻¹ * b))
      (fun j => if 2 ≤ j then -(u0⁻¹ * T.coeff j * X ^ ((m + 1) * (j - 2))) else 0) (N' + 1) G
      (hVt.mul hbt).neg
    · intro j _
      split_ifs
      · exact ((hVt.mul (hTt j)).mul (Tame.X_pow _)).neg
      · exact Tame.zero
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel,
        show ¬ (2 ≤ 0 + 1) by omega, show ¬ (2 ≤ 0) by omega, if_false, zero_mul, add_zero]
      have hsum2 : ∑ j ∈ Finset.range N',
          -(u0⁻¹ * T.coeff (j + 1 + 1) * X ^ ((m + 1) * (j + 1 + 1 - 2))) *
          G ^ (j + 1 + 1) = -(u0⁻¹ * S) := by
        rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [show j + 1 + 1 - 2 = j by omega]
        ring
      rw [hsum2]
      linear_combination (-1 : PowerSeries ℚ_[p]) * G * hV + u0⁻¹ * hb
  rw [hF']
  exact (hGt.X_pow_mul _).add hF0t

end OMA.P301487

theorem OMA.solution : type_of% @OMA.S_mo_301487.main := by
  intro p _ F hF
  obtain ⟨M, l, hM, hl, w⟩ := OMA.P301487.tame_of_integral F hF
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt l hp1
  refine ⟨r, M, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  have hp0 : (0 : ℝ) < p := by linarith
  rw [zpow_neg, show ((r : ℤ) * n) = ((r * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    inv_mul_le_iff₀ (by positivity)]
  calc ‖PowerSeries.coeff n F‖ ≤ M * l ^ n := w n
    _ ≤ M * ((p : ℝ) ^ r) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr.le n) hM
    _ = (p : ℝ) ^ (r * n) * M := by rw [← pow_mul]; ring
