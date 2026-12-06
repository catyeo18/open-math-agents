import OMAReductions.R_OpenQuantumProblem35_ame_12_10_open_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.BigOperators

-- Credit: @webtrading111

namespace OMA.H2Sol


/-! Proof of H2: general qudit Heisenberg–Weyl character criterion. -/

open scoped BigOperators
open OpenQuantumProblem35

private lemma sum_exp_mul_eq_zero {d : ℕ} (hd : 0 < d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    ∑ c : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((c.1 * k : ℕ) : ℂ) / (d : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ))
  have hζ_ne : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hm' : (((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      convert hm using 1 <;> push_cast <;> ring
    have him := congrArg Complex.im hm'
    simp only [Complex.mul_I_im, Complex.ofReal_re] at him
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 : (k : ℝ) = (m : ℝ) * d := by
      have h2 : 2 * Real.pi * (k : ℝ) / (d : ℝ) = (m : ℝ) * (2 * Real.pi) := him
      field_simp [hd_pos.ne'] at h2
      linarith
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk0
    have hk_lt : (k : ℝ) < d := by exact_mod_cast hkd
    have hm_pos : (0 : ℝ) < m := by nlinarith
    have hm_ge : (1 : ℤ) ≤ m := Int.cast_pos.mp (by exact_mod_cast hm_pos)
    have : (d : ℝ) ≤ (m : ℝ) * d := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge
      nlinarith
    linarith
  have hζ_pow : ζ ^ d = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hexp : (d : ℂ) * (2 * ↑Real.pi * Complex.I * ↑k / ↑d) = ↑k * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hd0]
    rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hsum : ∑ c : Fin d, ζ ^ c.1 = ∑ c ∈ Finset.range d, ζ ^ c := by
    rw [Fin.sum_univ_eq_sum_range (fun c => ζ ^ c)]
  have hgeom : (∑ c ∈ Finset.range d, ζ ^ c) * (ζ - 1) = ζ ^ d - 1 := geom_sum_mul ζ d
  rw [hζ_pow, sub_self] at hgeom
  have hzero : ∑ c : Fin d, ζ ^ c.1 = 0 := by
    rw [hsum]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
  convert hzero using 2 with c
  dsimp [ζ]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma exp_sub_mul_eq_mod {d : ℕ} (hd : 0 < d) (c x y : Fin d) :
    Complex.exp (-2 * Real.pi * Complex.I * ((c.1 * y.1 : ℕ) : ℂ) / (d : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((c.1 * x.1 : ℕ) : ℂ) / (d : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * ((c.1 * ((x.1 + (d - y.1)) % d) : ℕ) : ℂ) / (d : ℂ)) := by
  rw [← Complex.exp_add]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let k := (x.1 + (d - y.1)) % d
  let q := (x.1 + (d - y.1)) / d
  have hdiv : x.1 + (d - y.1) = d * q + k := (Nat.div_add_mod _ _).symm
  have hxy : (x.1 : ℤ) - (y.1 : ℤ) = (d : ℤ) * ((q : ℤ) - 1) + (k : ℤ) := by
    have hy : y.1 ≤ d := y.2.le
    have hdivZ : (x.1 : ℤ) + ((d : ℤ) - (y.1 : ℤ)) = (d : ℤ) * (q : ℤ) + (k : ℤ) := by
      exact_mod_cast (by omega : x.1 + (d - y.1) = d * q + k)
    linarith
  have hexp :
      -2 * Real.pi * Complex.I * ((c.1 * y.1 : ℕ) : ℂ) / (d : ℂ) +
        2 * Real.pi * Complex.I * ((c.1 * x.1 : ℕ) : ℂ) / (d : ℂ) =
      2 * Real.pi * Complex.I * ((c.1 * k : ℕ) : ℂ) / (d : ℂ) +
        (((c.1 : ℤ) * ((q : ℤ) - 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hxyC : ((x.1 : ℂ) - (y.1 : ℂ)) = (d : ℂ) * ((q : ℂ) - 1) + (k : ℂ) := by
      exact_mod_cast hxy
    push_cast
    calc
      -2 * ↑Real.pi * Complex.I * (↑c.1 * ↑y.1) / ↑d +
          2 * ↑Real.pi * Complex.I * (↑c.1 * ↑x.1) / ↑d
          = 2 * ↑Real.pi * Complex.I * ↑c.1 * ((x.1 : ℂ) - (y.1 : ℂ)) / ↑d := by ring
      _ = 2 * ↑Real.pi * Complex.I * ↑c.1 * ((d : ℂ) * ((q : ℂ) - 1) + (k : ℂ)) / ↑d := by
          rw [hxyC]
      _ = 2 * ↑Real.pi * Complex.I * (↑c.1 * ↑k) / ↑d +
          (↑c.1 * (↑q - 1)) * (2 * ↑Real.pi * Complex.I) := by
          field_simp [hd0]
          ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_prod_exp_eq_ite {m d : ℕ} (hd : 0 < d) (u' u : Config m d) :
    (∑ b : Config m d,
      (∏ i : Fin m,
        Complex.exp (-2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
      (∏ i : Fin m,
        Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u' i).1 : ℕ) : ℂ) / (d : ℂ)))) =
    if u' = u then (d : ℂ) ^ m else 0 := by
  have hprod :
      ∀ b : Config m d,
        (∏ i : Fin m,
          Complex.exp (-2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u' i).1 : ℕ) : ℂ) / (d : ℂ))) =
        ∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i).1 * (((u' i).1 + (d - (u i).1)) % d) : ℕ) : ℂ) / (d : ℂ)) := by
    intro b
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact exp_sub_mul_eq_mod hd (b i) (u' i) (u i)
  have hsum_eq :
      (∑ b : Config m d,
        (∏ i : Fin m,
          Complex.exp (-2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u' i).1 : ℕ) : ℂ) / (d : ℂ)))) =
      ∑ b : Config m d,
        ∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i).1 * (((u' i).1 + (d - (u i).1)) % d) : ℕ) : ℂ) / (d : ℂ)) :=
    Finset.sum_congr rfl fun b _ => hprod b
  rw [hsum_eq]
  have hps := Fintype.prod_sum (fun i (c : Fin d) =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((c.1 * (((u' i).1 + (d - (u i).1)) % d) : ℕ) : ℂ) / (d : ℂ)))
  rw [← hps]
  by_cases hu : u' = u
  · subst hu
    have hterm : ∀ i : Fin m,
        (∑ c : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          ((c.1 * (((u' i).1 + (d - (u' i).1)) % d) : ℕ) : ℂ) / (d : ℂ))) = d := by
      intro i
      simp [Nat.add_sub_cancel' (u' i).2.le]
    simp
  · simp only [hu, ↓reduceIte]
    have hex : ∃ i : Fin m, u' i ≠ u i := by
      by_contra h
      push Not at h
      exact hu (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hk_pos : 0 < ((u' i₀).1 + (d - (u i₀).1)) % d := by
      by_contra h0
      have hmod0 : ((u' i₀).1 + (d - (u i₀).1)) % d = 0 := by omega
      have hdvd : d ∣ (u' i₀).1 + (d - (u i₀).1) := Nat.dvd_of_mod_eq_zero hmod0
      obtain ⟨q, hq⟩ := hdvd
      have h1 := (u' i₀).2
      have h2 := (u i₀).2
      have hq1 : q = 1 := by
        rcases q with _ | _ | q
        · omega
        · rfl
        · rw [mul_add, mul_add, mul_one] at hq
          have : d * q ≥ 0 := Nat.zero_le _
          omega
      subst hq1
      exact hi₀ (Fin.ext (by omega))
    exact sum_exp_mul_eq_zero hd hk_pos (Nat.mod_lt _ hd)

private lemma combineFirst_equiv {n d m : ℕ} (hm : m ≤ n) :
    Function.Bijective (fun p : Config m d × Config (n - m) d => combineFirst (n := n) (d := d) m hm p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h
    ext i
    · exact congrArg Fin.val (by simpa using congrFun h (leftIndex hm i))
    · exact congrArg Fin.val (by simpa using congrFun h (rightIndex hm i))
  · intro x
    refine ⟨(fun i => x (leftIndex hm i), fun i => x (rightIndex hm i)), ?_⟩
    funext j
    simp only [combineFirst]
    split_ifs with hj
    · rfl
    · congr 1
      ext
      simp only [rightIndex]
      omega

theorem H2_proof :
  ∀ (n d m : ℕ) (hd : 2 ≤ d) (hm : m ≤ n) (ψ : StateVector n d),
    IsNormalized ψ →
    (∀ (a b : Config m d),
      (∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0) →
      ∑ x : Config n d,
        star (ψ x) *
          (∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I *
              (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
          ψ (fun j =>
            if hj : j.1 < m then
              ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ (by omega)⟩
            else x j) = 0) →
    HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ := by
  intro n d m hd hm ψ hnorm hweyl
  have hd_pos : 0 < d := by omega
  ext v u
  simp only [maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  let a : Config m d := fun i => ⟨((v i).1 + (d - (u i).1)) % d, Nat.mod_lt _ hd_pos⟩
  have ha_add : ∀ (u' : Config m d) (i : Fin m),
      u' = u → ⟨((u' i).1 + (a i).1) % d, Nat.mod_lt _ hd_pos⟩ = v i := by
    intro u' i hu'
    subst hu'
    ext
    dsimp [a]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 := (u' i).2
    have h2 := (v i).2
    have hsum : (u' i).1 + ((v i).1 + (d - (u' i).1)) = (v i).1 + d := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  let T (b : Config m d) : ℂ :=
    (∏ i : Fin m,
      Complex.exp (-2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
    ∑ x : Config n d,
      star (ψ x) *
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
        ψ (fun j =>
          if hj : j.1 < m then
            ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd_pos⟩
          else x j)
  have hLHS : ∑ b : Config m d, T b = if v = u then 1 else 0 := by
    by_cases hvu : v = u
    · subst hvu
      have ha0 : ∀ i : Fin m, (a i).1 = 0 := by
        intro i
        dsimp [a]
        rw [Nat.add_sub_cancel' (v i).2.le, Nat.mod_self]
      have hT0 : T (fun _ => ⟨0, hd_pos⟩) = 1 := by
        dsimp [T]
        simp only [zero_mul, CharP.cast_eq_zero,
          mul_zero, zero_div, Complex.exp_zero, Finset.prod_const_one, one_mul]
        have hψ0 : ∀ x : Config n d,
            (fun j : Fin n =>
              if hj : j.1 < m then
                ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd_pos⟩
              else x j) = x := by
          intro x
          funext j
          split_ifs with hj
          · apply Fin.ext
            simp [ha0 ⟨j.1, hj⟩, Nat.mod_eq_of_lt (x j).2]
          · rfl
        simp_rw [hψ0]
        rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq] at hnorm
        have hsq : ∑ x : Config n d, star (ψ x) * ψ x = 1 := by
          have : ∑ x : Config n d, star (ψ x) * ψ x = ∑ x : Config n d, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [this, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
        simpa [mul_one] using hsq
      have hTne : ∀ b : Config m d, b ≠ (fun _ => ⟨0, hd_pos⟩) → T b = 0 := by
        intro b hb
        have hne : ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
          by_contra h
          push Not at h
          apply hb
          funext i
          exact Fin.ext (h i).2
        simp only [T, hweyl a b hne, mul_zero]
      rw [Finset.sum_eq_single (fun _ => ⟨0, hd_pos⟩) (fun b _ hb => hTne b hb) (fun h => absurd (Finset.mem_univ _) h)]
      simp [hT0]
    · simp only [hvu, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have ha_ne : ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
        have hex : ∃ i : Fin m, v i ≠ u i := by
          by_contra h
          push Not at h
          exact hvu (funext h)
        obtain ⟨i, hi⟩ := hex
        refine ⟨i, Or.inl ?_⟩
        dsimp [a]
        intro h0
        have hdvd : d ∣ (v i).1 + (d - (u i).1) := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨q, hq⟩ := hdvd
        have h1 := (v i).2
        have h2 := (u i).2
        have hq1 : q = 1 := by
          rcases q with _ | _ | q
          · omega
          · rfl
          · rw [mul_add, mul_add, mul_one] at hq
            have : d * q ≥ 0 := Nat.zero_le _
            omega
        subst hq1
        exact hi (Fin.ext (by omega))
      simp only [T, hweyl a b ha_ne, mul_zero]
  have hRHS : ∑ b : Config m d, T b = (d : ℂ) ^ m * reducedDensityFirst m hm ψ v u := by
    have hsplit : ∀ b : Config m d,
        (∑ x : Config n d,
          star (ψ x) *
            (∏ i : Fin m,
              Complex.exp (2 * Real.pi * Complex.I *
                (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
            ψ (fun j =>
              if hj : j.1 < m then
                ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd_pos⟩
              else x j)) =
        ∑ u' : Config m d,
          (∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u' i).1 : ℕ) : ℂ) / (d : ℂ))) *
          ∑ z : Config (n - m) d,
            ψ (combineFirst m hm (fun i => ⟨((u' i).1 + (a i).1) % d, Nat.mod_lt _ hd_pos⟩) z) *
              star (ψ (combineFirst m hm u' z)) := by
      intro b
      rw [← Fintype.sum_bijective _ (combineFirst_equiv (n := n) (d := d) hm) _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [combineFirst_leftIndex]
      have hcomb :
          (fun j : Fin n =>
            if hj : j.1 < m then
              ⟨((combineFirst m hm u' z j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd_pos⟩
            else combineFirst m hm u' z j) =
          combineFirst m hm (fun i => ⟨((u' i).1 + (a i).1) % d, Nat.mod_lt _ hd_pos⟩) z := by
        funext j
        simp only [combineFirst]
        split_ifs with hj <;> rfl
      rw [hcomb]
      ring
    simp_rw [T, hsplit]
    have hswap :
        (∑ b : Config m d,
          (∏ i : Fin m, Complex.exp (-2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
          ∑ u' : Config m d,
            (∏ i : Fin m, Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u' i).1 : ℕ) : ℂ) / (d : ℂ))) *
            ∑ z : Config (n - m) d,
              ψ (combineFirst m hm (fun i => ⟨((u' i).1 + (a i).1) % d, Nat.mod_lt _ hd_pos⟩) z) *
                star (ψ (combineFirst m hm u' z))) =
        ∑ u' : Config m d,
          (∑ b : Config m d,
            (∏ i : Fin m, Complex.exp (-2 * Real.pi * Complex.I * (((b i).1 * (u i).1 : ℕ) : ℂ) / (d : ℂ))) *
            (∏ i : Fin m, Complex.exp (2 * Real.pi * Complex.I * (((b i).1 * (u' i).1 : ℕ) : ℂ) / (d : ℂ)))) *
          ∑ z : Config (n - m) d,
            ψ (combineFirst m hm (fun i => ⟨((u' i).1 + (a i).1) % d, Nat.mod_lt _ hd_pos⟩) z) *
              star (ψ (combineFirst m hm u' z)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hswap]
    simp_rw [sum_prod_exp_eq_ite hd_pos _ u]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]
      have ha_u : (fun i => ⟨((u i).1 + (a i).1) % d, Nat.mod_lt _ hd_pos⟩) = v :=
        funext fun i => ha_add u i rfl
      rw [ha_u]
      rfl
    · intro u' _ hu'
      simp [hu']
    · intro h
      exact absurd (Finset.mem_univ u) h
  have hd_pow_ne : (d : ℂ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hd_pos.ne')
  have heq : (d : ℂ) ^ m * reducedDensityFirst m hm ψ v u = if v = u then 1 else 0 :=
    hRHS.symm.trans hLHS
  have hcard : (Fintype.card (Config m d) : ℂ) = (d : ℂ) ^ m := by
    simp [Config]
  rw [hcard]
  by_cases hvu : v = u
  · simp only [hvu, ↓reduceIte] at heq ⊢
    exact eq_inv_of_mul_eq_one_right heq
  · simp only [hvu, ↓reduceIte] at heq ⊢
    exact (mul_eq_zero.mp heq).resolve_left hd_pow_ne

end OMA.H2Sol

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_12_10_open_R1.H2 :=
  OMA.H2Sol.H2_proof
