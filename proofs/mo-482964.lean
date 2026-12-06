import OMAStatements.S_mo_482964
import Mathlib

namespace OMA.P482964

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def Ny (p : A → ℝ) (W : A → B → ℝ) (y : B) (s : ℝ) : ℝ :=
  ∑ x, p x * W x y ^ s⁻¹

noncomputable def Mf (p : A → ℝ) (W : A → B → ℝ) (s : ℝ) : ℝ :=
  ∑ y, Ny p W y s ^ s

theorem log_wpow {w s : ℝ} (hw : 0 ≤ w) (hs : 0 < s) : Real.log (w ^ s⁻¹) = Real.log w * s⁻¹ := by
  rcases lt_or_eq_of_le hw with h | h
  · rw [Real.log_rpow h, mul_comm]
  · subst h
    rw [Real.zero_rpow (inv_ne_zero hs.ne'), Real.log_zero, zero_mul]

theorem hasDerivAt_wpow {w s : ℝ} (hw : 0 ≤ w) (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => w ^ s⁻¹) (w ^ s⁻¹ * Real.log w * (-(s ^ 2)⁻¹)) s := by
  rcases lt_or_eq_of_le hw with h | h
  · have := (hasDerivAt_inv hs.ne').const_rpow h
    convert this using 1
    ring
  · subst h
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds s] (fun t : ℝ => (0 : ℝ) ^ t⁻¹) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      rw [Real.zero_rpow (inv_ne_zero (ne_of_gt ht))]
    have := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev.symm
    rw [Real.zero_rpow (inv_ne_zero hs.ne'), zero_mul, zero_mul]
    exact this

noncomputable def Dy (p : A → ℝ) (W : A → B → ℝ) (y : B) (s : ℝ) : ℝ :=
  ∑ x, p x * (W x y ^ s⁻¹ * Real.log (W x y) * (-(s ^ 2)⁻¹))

theorem hasDerivAt_Ny (p : A → ℝ) (W : A → B → ℝ) (hW : ∀ x y, 0 ≤ W x y) (y : B) {s : ℝ}
    (hs : 0 < s) : HasDerivAt (Ny p W y) (Dy p W y s) s := by
  unfold Ny Dy
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun x t => p x * W x y ^ t⁻¹)
    (fun x _ => (hasDerivAt_wpow (hW x y) hs).const_mul (p x))

/-- the key two-sided bound on the logarithmic derivative -/
theorem kappa_bounds (p : A → ℝ) (W : A → B → ℝ) (hW : ∀ x y, 0 ≤ W x y) (m : ℝ) (hm : 0 < m)
    (hpm : ∀ x, m ≤ p x) (hp1 : ∑ x, p x = 1) (y : B) {s : ℝ} (hs : 0 < s)
    (hN : 0 < Ny p W y s) :
    -Real.log (1 / m) ≤ s * Dy p W y s / Ny p W y s + Real.log (Ny p W y s) ∧
      s * Dy p W y s / Ny p W y s + Real.log (Ny p W y s) ≤ 0 := by
  set N := Ny p W y s with hNdef
  set r : A → ℝ := fun x => W x y ^ s⁻¹ with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x => Real.rpow_nonneg (hW x y) _
  have hp0 : ∀ x, 0 < p x := fun x => lt_of_lt_of_le hm (hpm x)
  have hNsum : N = ∑ x, p x * r x := rfl
  have hsD : s * Dy p W y s = -∑ x, p x * (r x * Real.log (r x)) := by
    unfold Dy
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hr]
    simp only
    rw [log_wpow (hW x y) hs]
    field_simp
  have hkey : s * Dy p W y s / N + Real.log N =
      -(∑ x, p x * (r x * (Real.log (r x) - Real.log N))) / N := by
    rw [hsD]
    have : ∑ x, p x * (r x * (Real.log (r x) - Real.log N)) =
        ∑ x, p x * (r x * Real.log (r x)) - N * Real.log N := by
      rw [hNsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [this]
    field_simp
    ring
  rw [hkey]
  constructor
  · -- lower bound
    have hle : ∑ x, p x * (r x * (Real.log (r x) - Real.log N)) ≤ Real.log (1 / m) * N := by
      refine le_trans (Finset.sum_le_sum (g := fun x => Real.log (1 / m) * (p x * r x))
        fun x _ => ?_) (by rw [← Finset.mul_sum, ← hNsum])
      rcases lt_or_eq_of_le (hr0 x) with h | h
      · have hpr : p x * r x ≤ N := by
          rw [hNsum]
          exact Finset.single_le_sum (f := fun x => p x * r x)
            (fun i _ => mul_nonneg (hp0 i).le (hr0 i)) (Finset.mem_univ x)
        have h1 : r x / N ≤ 1 / m := by
          rw [div_le_div_iff₀ hN hm]
          have := mul_le_mul_of_nonneg_left (hpm x) h.le
          nlinarith
        have h2 : Real.log (r x) - Real.log N ≤ Real.log (1 / m) := by
          rw [← Real.log_div h.ne' hN.ne']
          exact Real.log_le_log (div_pos h hN) h1
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hp0 x).le h.le)
        have e : p x * (r x * (Real.log (r x) - Real.log N)) =
          p x * r x * (Real.log (r x) - Real.log N) := by ring
        rw [e]; linarith
      · rw [← h]; simp
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hN]
    exact hle
  · -- upper bound
    have hge : 0 ≤ ∑ x, p x * (r x * (Real.log (r x) - Real.log N)) := by
      have h1 : ∀ x, p x * (r x - N) ≤ p x * (r x * (Real.log (r x) - Real.log N)) := by
        intro x
        apply mul_le_mul_of_nonneg_left _ (hp0 x).le
        rcases lt_or_eq_of_le (hr0 x) with h | h
        · have := Real.one_sub_inv_le_log_of_pos (div_pos h hN)
          rw [Real.log_div h.ne' hN.ne', inv_div] at this
          have h3 : r x * (1 - N / r x) = r x - N := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left this h.le]
        · rw [← h]; simp; linarith
      have h2 : ∑ x, p x * (r x - N) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, ← hNsum]
        ring
      calc (0 : ℝ) = ∑ x, p x * (r x - N) := h2.symm
        _ ≤ _ := Finset.sum_le_sum fun x _ => h1 x
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg hge hN.le)

theorem Ny_nonneg (p : A → ℝ) (W : A → B → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hp : ∀ x, 0 ≤ p x)
    (y : B) (s : ℝ) : 0 ≤ Ny p W y s :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (Real.rpow_nonneg (hW x y) _)

theorem hasDerivAt_G (p : A → ℝ) (W : A → B → ℝ) (hW : ∀ x y, 0 ≤ W x y) (m : ℝ) (hm : 0 < m)
    (hpm : ∀ x, m ≤ p x) (hp1 : ∑ x, p x = 1) (y : B) {s : ℝ} (hs : 0 < s) :
    ∃ κ, -Real.log (1 / m) ≤ κ ∧ κ ≤ 0 ∧
      HasDerivAt (fun t => Ny p W y t ^ t) (Ny p W y s ^ s * κ) s := by
  have hp0 : ∀ x, 0 < p x := fun x => lt_of_lt_of_le hm (hpm x)
  rcases lt_or_eq_of_le (Ny_nonneg p W hW (fun x => (hp0 x).le) y s) with hN | hN
  · obtain ⟨k1, k2⟩ := kappa_bounds p W hW m hm hpm hp1 y hs hN
    refine ⟨_, k1, k2, ?_⟩
    have := (hasDerivAt_Ny p W hW y hs).rpow (hasDerivAt_id' s) hN
    convert this using 1
    rw [Real.rpow_sub_one hN.ne']
    field_simp
  · refine ⟨0, ?_, le_rfl, ?_⟩
    · rw [one_div, Real.log_inv, neg_neg]
      have : m ≤ 1 := by
        obtain ⟨x0⟩ : Nonempty A := by
          by_contra h
          rw [not_nonempty_iff] at h
          simp at hp1
        have := Finset.single_le_sum (f := p) (fun i _ => (hp0 i).le) (Finset.mem_univ x0)
        linarith [hpm x0]
      exact Real.log_nonpos hm.le this
    · have hz : ∀ x, W x y = 0 := by
        intro x
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp0 i).le
          (Real.rpow_nonneg (hW i y) s⁻¹))).1 hN.symm x (Finset.mem_univ x)
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h (hp0 x).ne'
        · exact ((Real.rpow_eq_zero_iff_of_nonneg (hW x y)).1 h).1
      have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds s] (fun t => Ny p W y t ^ t) := by
        filter_upwards [Ioi_mem_nhds hs] with t ht
        have : Ny p W y t = 0 := by
          unfold Ny
          simp [hz, Real.zero_rpow (inv_ne_zero (ne_of_gt ht))]
        rw [this, Real.zero_rpow (ne_of_gt ht)]
      rw [mul_zero]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev.symm

noncomputable def mx [Nonempty A] (W : A → B → ℝ) (y : B) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => W x y)

theorem Mf_bounds [Nonempty A] (p : A → ℝ) (W : A → B → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hW1 : ∀ x, ∑ y, W x y = 1) (m : ℝ) (hm : 0 < m) (hpm : ∀ x, m ≤ p x) (hp1 : ∑ x, p x = 1)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    1 ≤ Mf p W s ∧ Mf p W s ≤ ∑ y, mx W y ∧ m ^ s * ∑ y, mx W y ≤ Mf p W s := by
  have hp0 : ∀ x, 0 < p x := fun x => lt_of_lt_of_le hm (hpm x)
  have hmx0 : ∀ y, 0 ≤ mx W y := fun y =>
    le_trans (hW (Classical.arbitrary A) y) (Finset.le_sup' (fun x => W x y) (Finset.mem_univ _))
  have hNn := Ny_nonneg p W hW (fun x => (hp0 x).le)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ y, ∑ x, p x * W x y ≤ Ny p W y s ^ s := by
      intro y
      have hj := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ) p (fun x => W x y)
        (fun i _ => (hp0 i).le) hp1 (fun i _ => hW i y) (p := s⁻¹) (one_le_inv₀ hs |>.2 hs1)
      have h0 : 0 ≤ ∑ x, p x * W x y := Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i).le (hW i y)
      calc ∑ x, p x * W x y = ((∑ x, p x * W x y) ^ s⁻¹) ^ s := by
            rw [Real.rpow_inv_rpow h0 hs.ne']
        _ ≤ Ny p W y s ^ s := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hj hs.le
    have h2 : ∑ y, ∑ x, p x * W x y = 1 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hW1, mul_one, hp1]
    calc (1 : ℝ) = ∑ y, ∑ x, p x * W x y := h2.symm
      _ ≤ Mf p W s := Finset.sum_le_sum fun y _ => h1 y
  · refine Finset.sum_le_sum fun y _ => ?_
    have h1 : Ny p W y s ≤ mx W y ^ s⁻¹ := by
      calc Ny p W y s ≤ ∑ x, p x * mx W y ^ s⁻¹ := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hW x y)
              (Finset.le_sup' (fun x => W x y) (Finset.mem_univ x)) (inv_nonneg.2 hs.le))
              (hp0 x).le
        _ = mx W y ^ s⁻¹ := by rw [← Finset.sum_mul, hp1, one_mul]
    calc Ny p W y s ^ s ≤ (mx W y ^ s⁻¹) ^ s := Real.rpow_le_rpow (hNn y s) h1 hs.le
      _ = mx W y := Real.rpow_inv_rpow (hmx0 y) hs.ne'
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x => W x y)
    have hmxe : mx W y = W x0 y := hx0
    have h1 : m * mx W y ^ s⁻¹ ≤ Ny p W y s := by
      rw [hmxe]
      calc m * W x0 y ^ s⁻¹ ≤ p x0 * W x0 y ^ s⁻¹ :=
            mul_le_mul_of_nonneg_right (hpm x0) (Real.rpow_nonneg (hW x0 y) _)
        _ ≤ Ny p W y s := Finset.single_le_sum (f := fun x => p x * W x y ^ s⁻¹)
            (fun i _ => mul_nonneg (hp0 i).le (Real.rpow_nonneg (hW i y) _)) (Finset.mem_univ x0)
    calc m ^ s * mx W y = (m * mx W y ^ s⁻¹) ^ s := by
          rw [Real.mul_rpow hm.le (Real.rpow_nonneg (hmx0 y) _), Real.rpow_inv_rpow (hmx0 y) hs.ne']
      _ ≤ Ny p W y s ^ s := Real.rpow_le_rpow (mul_nonneg hm.le (Real.rpow_nonneg (hmx0 y) _)) h1 hs.le

noncomputable def fv (p : A → ℝ) (W : A → B → ℝ) (s : ℝ) : ℝ :=
  Real.log (Mf p W s) / (1 - s) - Real.log (1 - s) / 2

theorem deriv_bound [Nonempty A] (p : A → ℝ) (W : A → B → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hW1 : ∀ x, ∑ y, W x y = 1) (m : ℝ) (hm : 0 < m) (hpm : ∀ x, m ≤ p x) (hp1 : ∑ x, p x = 1)
    (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1 - η) :
    ∃ d, HasDerivAt (fv p W) d s ∧
      |d| ≤ (2 * η)⁻¹ + Real.log (1 / m) / η + Real.log (∑ y, mx W y) / η ^ 2 := by
  have hp0 : ∀ x, 0 < p x := fun x => lt_of_lt_of_le hm (hpm x)
  choose κ hκ1 hκ2 hκd using fun y => hasDerivAt_G p W hW m hm hpm hp1 y hs
  have hM : HasDerivAt (Mf p W) (∑ y, Ny p W y s ^ s * κ y) s := by
    unfold Mf
    exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun y t => Ny p W y t ^ t)
      (fun y _ => hκd y)
  obtain ⟨hM1, hM2, -⟩ := Mf_bounds p W hW hW1 m hm hpm hp1 hs (by linarith)
  set M := Mf p W s with hMdef
  set M' := ∑ y, Ny p W y s ^ s * κ y with hM'def
  set ℓ := Real.log (1 / m) with hℓ
  have hG : ∀ y, 0 ≤ Ny p W y s ^ s := fun y =>
    Real.rpow_nonneg (Ny_nonneg p W hW (fun x => (hp0 x).le) y s) _
  have hMsum : M = ∑ y, Ny p W y s ^ s := rfl
  have hM'lo : -ℓ * M ≤ M' := by
    rw [hMsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by nlinarith [hG y, hκ1 y]
  have hM'hi : M' ≤ 0 :=
    Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hG y) (hκ2 y)
  have hMpos : 0 < M := by linarith
  have hu : 0 < 1 - s := by linarith
  have hlog := hM.log hMpos.ne'
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
  have h3 := hlog.div h2 hu.ne'
  have h4 := (h2.log hu.ne').div_const 2
  have h5 := h3.sub h4
  refine ⟨_, h5, ?_⟩
  set u := 1 - s with hudef
  set a := M' / M with hadef
  set c := Real.log M with hcdef
  have ha1 : -ℓ ≤ a := by rw [hadef, le_div_iff₀ hMpos]; linarith
  have ha2 : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hM'hi hMpos.le
  have hc1 : 0 ≤ c := Real.log_nonneg hM1
  have hc2 : c ≤ Real.log (∑ y, mx W y) := Real.log_le_log hMpos hM2
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ, one_div, Real.log_inv, neg_nonneg]
    have : m ≤ 1 := by
      have := Finset.single_le_sum (f := p) (fun i _ => (hp0 i).le)
        (Finset.mem_univ (Classical.arbitrary A))
      linarith [hpm (Classical.arbitrary A)]
    exact Real.log_nonpos hm.le this
  set iu := u⁻¹ with hiu
  have hiu0 : 0 < iu := inv_pos.2 hu
  have hiu1 : iu ≤ η⁻¹ := inv_anti₀ hη (by linarith)
  have hd : (a * u - c * -1) / u ^ 2 - -1 / u / 2 = a * iu + c * iu ^ 2 + iu / 2 := by
    rw [hiu]; field_simp; ring
  rw [hd]
  have e1 : c * iu ^ 2 ≤ Real.log (∑ y, mx W y) * (η⁻¹) ^ 2 :=
    mul_le_mul hc2 (pow_le_pow_left₀ hiu0.le hiu1 2) (by positivity) (le_trans hc1 hc2)
  have e2 : -ℓ * η⁻¹ ≤ a * iu := by nlinarith
  have e3 : a * iu ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha2 hiu0.le
  have e4 : 0 ≤ c * iu ^ 2 := by positivity
  have hL1 : (2 * η)⁻¹ = η⁻¹ / 2 := by field_simp
  have hL2 : ℓ / η = ℓ * η⁻¹ := by field_simp
  have hL3 : Real.log (∑ y, mx W y) / η ^ 2 = Real.log (∑ y, mx W y) * (η⁻¹) ^ 2 := by
    field_simp
  rw [hL1, hL2, hL3, abs_le]
  have : 0 ≤ ℓ * η⁻¹ := by positivity
  constructor <;> nlinarith

theorem bound0 [Nonempty A] (p : A → ℝ) (W : A → B → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hW1 : ∀ x, ∑ y, W x y = 1) (m : ℝ) (hm : 0 < m) (hpm : ∀ x, m ≤ p x) (hp1 : ∑ x, p x = 1)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1 - η) :
    |fv p W t - Real.log (∑ y, mx W y)| ≤
      ((2 * η)⁻¹ + Real.log (1 / m) / η + Real.log (∑ y, mx W y) / η ^ 2) * t := by
  have hp0 : ∀ x, 0 < p x := fun x => lt_of_lt_of_le hm (hpm x)
  obtain ⟨hM1, hM2, hM3⟩ := Mf_bounds p W hW hW1 m hm hpm hp1 ht (by linarith)
  set M := Mf p W t
  set bb := ∑ y, mx W y with hbb
  have hbpos : 0 < bb := by linarith
  set ℓ := Real.log (1 / m) with hℓ
  have hℓm : Real.log m = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ, one_div, Real.log_inv, neg_nonneg]
    have : m ≤ 1 := by
      have := Finset.single_le_sum (f := p) (fun i _ => (hp0 i).le)
        (Finset.mem_univ (Classical.arbitrary A))
      linarith [hpm (Classical.arbitrary A)]
    exact Real.log_nonpos hm.le this
  have hMpos : 0 < M := by linarith
  have hlM1 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlM2 : Real.log M ≤ Real.log bb := Real.log_le_log hMpos hM2
  have hlM3 : Real.log bb - t * ℓ ≤ Real.log M := by
    have h := Real.log_le_log (by positivity) hM3
    rw [Real.log_mul (by positivity) hbpos.ne', Real.log_rpow hm, hℓm] at h
    linarith
  have hlb0 : 0 ≤ Real.log bb := le_trans hlM1 hlM2
  set u := 1 - t with hudef
  have hu : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  set iu := u⁻¹ with hiu
  have hiu1 : 1 ≤ iu := one_le_inv₀ hu |>.2 hu1
  have hiu2 : iu ≤ η⁻¹ := inv_anti₀ hη (by linarith)
  have hiut : iu - 1 = t * iu := by
    have h1 : u * iu = 1 := mul_inv_cancel₀ hu.ne'
    linear_combination h1 - iu * hudef
  have hlu1 : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hlu2 : 1 - iu ≤ Real.log u := Real.one_sub_inv_le_log_of_pos hu
  have hfv : fv p W t = Real.log M * iu - Real.log u / 2 := by
    unfold fv; rw [div_eq_mul_inv]
  rw [hfv, abs_le]
  have hη2 : η⁻¹ ≤ (η⁻¹) ^ 2 := by
    have : 1 ≤ η⁻¹ := one_le_inv₀ hη |>.2 hη1
    nlinarith
  have hL1 : (2 * η)⁻¹ = η⁻¹ / 2 := by field_simp
  have hL2 : ℓ / η = ℓ * η⁻¹ := by field_simp
  have hL3 : Real.log bb / η ^ 2 = Real.log bb * (η⁻¹) ^ 2 := by field_simp
  rw [hL1, hL2, hL3]
  have hηi : 1 ≤ η⁻¹ := one_le_inv₀ hη |>.2 hη1
  have k1 : 0 ≤ Real.log M * (iu - 1) := mul_nonneg hlM1 (by linarith)
  have k2 : Real.log M * (iu - 1) ≤ Real.log bb * (t * η⁻¹) := by
    rw [hiut]
    exact mul_le_mul hlM2 (mul_le_mul_of_nonneg_left hiu2 ht.le) (by positivity) hlb0
  have k3 : t * iu ≤ t * η⁻¹ := mul_le_mul_of_nonneg_left hiu2 ht.le
  have k4 : Real.log bb * (t * η⁻¹) ≤ Real.log bb * (t * (η⁻¹) ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη2 ht.le) hlb0
  have k5 : t * ℓ ≤ t * (ℓ * η⁻¹) := by
    apply mul_le_mul_of_nonneg_left _ ht.le
    nlinarith
  have k6 : 0 ≤ t * (η⁻¹ / 2) := by positivity
  have k7 : 0 ≤ t * (Real.log bb * (η⁻¹) ^ 2) := by positivity
  have k8 : 0 ≤ t * (ℓ * η⁻¹) := by positivity
  have hsplit : Real.log M * iu - Real.log u / 2 - Real.log bb =
      (Real.log M - Real.log bb) + Real.log M * (iu - 1) - Real.log u / 2 := by ring
  rw [hsplit]
  constructor
  · nlinarith
  · have : -Real.log u / 2 ≤ t * iu / 2 := by linarith
    nlinarith

theorem lip_pos [Nonempty A] (p : A → ℝ) (W : A → B → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hW1 : ∀ x, ∑ y, W x y = 1) (m : ℝ) (hm : 0 < m) (hpm : ∀ x, m ≤ p x) (hp1 : ∑ x, p x = 1)
    (η : ℝ) (hη : 0 < η) (s t : ℝ) (hs : s ∈ Set.Ioc 0 (1 - η)) (ht : t ∈ Set.Ioc 0 (1 - η)) :
    |fv p W s - fv p W t| ≤
      ((2 * η)⁻¹ + Real.log (1 / m) / η + Real.log (∑ y, mx W y) / η ^ 2) * |s - t| := by
  classical
  let f' : ℝ → ℝ := fun x => if h : x ∈ Set.Ioc 0 (1 - η) then
    Classical.choose (deriv_bound p W hW hW1 m hm hpm hp1 η hη x h.1 h.2) else 0
  have hf' : ∀ x ∈ Set.Ioc 0 (1 - η), HasDerivAt (fv p W) (f' x) x ∧
      |f' x| ≤ (2 * η)⁻¹ + Real.log (1 / m) / η + Real.log (∑ y, mx W y) / η ^ 2 := by
    intro x hx
    simp only [f', dif_pos hx]
    exact Classical.choose_spec (deriv_bound p W hW hW1 m hm hpm hp1 η hη x hx.1 hx.2)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fv p W) (f' := f')
    (s := Set.Ioc 0 (1 - η)) (fun x hx => (hf' x hx).1.hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact (hf' x hx).2) (convex_Ioc 0 (1 - η)) ht hs
  simpa [Real.norm_eq_abs] using this

end OMA.P482964

open OMA.P482964 in
theorem OMA.solution : type_of% @OMA.S_mo_482964.main := by
  intro A B _ _ _ p W m hp hW hm hpm
  obtain ⟨-, hp1⟩ := hp
  have hW0 : ∀ x y, 0 ≤ W x y := fun x y => (hW x).1 y
  have hW1 : ∀ x, ∑ y, W x y = 1 := fun x => (hW x).2
  have hb : OMA.S_mo_482964.infinityBound W = ∑ y, mx W y := rfl
  have hb1 : 1 ≤ ∑ y, mx W y := by
    have x0 := Classical.arbitrary A
    calc (1 : ℝ) = ∑ y, W x0 y := (hW1 x0).symm
      _ ≤ _ := Finset.sum_le_sum fun y _ => Finset.le_sup' (fun x => W x y) (Finset.mem_univ x0)
  have hval : ∀ s, OMA.S_mo_482964.logObjective p W s =
      if s = 0 then Real.log (∑ y, mx W y) else fv p W s := by
    intro s
    unfold OMA.S_mo_482964.logObjective fv Mf Ny
    rfl
  intro limitBound η L value
  have hηdef : η = (2 * (∑ y, mx W y) ^ 2)⁻¹ := rfl
  have hLdef : L = (2 * η)⁻¹ + Real.log (1 / m) / η + Real.log (∑ y, mx W y) / η ^ 2 := rfl
  have hvdef : ∀ s, value s = if s = 0 then Real.log (∑ y, mx W y) else fv p W s := hval
  have hη : 0 < η := by rw [hηdef]; positivity
  have hη2 : η ≤ 1 / 2 := by
    rw [hηdef, one_div]
    apply inv_anti₀ (by norm_num)
    nlinarith
  have hη1 : η ≤ 1 := by linarith
  have hp0 : ∀ x, 0 < p x := fun x => lt_of_lt_of_le hm (hpm x)
  have hℓ0 : 0 ≤ Real.log (1 / m) := by
    rw [one_div, Real.log_inv, neg_nonneg]
    have : m ≤ 1 := by
      have := Finset.single_le_sum (f := p) (fun i _ => (hp0 i).le)
        (Finset.mem_univ (Classical.arbitrary A))
      linarith [hpm (Classical.arbitrary A)]
    exact Real.log_nonpos hm.le this
  have hlb : 0 ≤ Real.log (∑ y, mx W y) := Real.log_nonneg hb1
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have hlip : ∀ s t : ℝ, s ∈ Set.Icc 0 (1 - η) → t ∈ Set.Icc 0 (1 - η) →
      |value s - value t| ≤ L * |s - t| := by
    intro s t hs ht
    rw [hvdef, hvdef]
    rcases eq_or_lt_of_le hs.1 with h0 | hsp <;> rcases eq_or_lt_of_le ht.1 with h1 | htp
    · subst h0; subst h1; simp
    · subst h0
      rw [if_pos rfl, if_neg htp.ne', abs_sub_comm, zero_sub, abs_neg, abs_of_pos htp]
      exact bound0 p W hW0 hW1 m hm hpm hp1 η hη hη1 t htp ht.2
    · subst h1
      rw [if_neg hsp.ne', if_pos rfl, sub_zero, abs_of_pos hsp]
      exact bound0 p W hW0 hW1 m hm hpm hp1 η hη hη1 s hsp hs.2
    · rw [if_neg hsp.ne', if_neg htp.ne']
      exact lip_pos p W hW0 hW1 m hm hpm hp1 η hη s t ⟨hsp, hs.2⟩ ⟨htp, ht.2⟩
  refine ⟨?_, hlip, ?_⟩
  · intro α hα
    have hα0 : α ≠ 0 := by intro h; rw [h] at hα; linarith
    have hα1 : α - 1 ≠ 0 := by intro h; linarith
    show OMA.S_mo_482964.logObjective p W α⁻¹ =
      Real.log (Real.sqrt (α / (α - 1)) * Real.exp (OMA.S_mo_482964.sibson p W α))
    rw [hval, if_neg (inv_ne_zero hα0)]
    unfold fv Mf Ny OMA.S_mo_482964.sibson
    rw [inv_inv]
    have hpos : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
    rw [Real.log_mul (Real.sqrt_pos.2 hpos).ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_sqrt hpos.le]
    have e1 : 1 - α⁻¹ = (α / (α - 1))⁻¹ := by field_simp
    rw [e1, Real.log_inv, div_inv_eq_mul]
    ring
  · have hcont : ContinuousOn value (Set.Icc 0 (1 - η)) := by
      have : LipschitzOnWith (Real.toNNReal L) value (Set.Icc 0 (1 - η)) :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
          exact hlip x y hx hy
      exact this.continuousOn
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 (by linarith)) hcont
    have hmin' : ∀ s ∈ Set.Icc (0 : ℝ) (1 - η), value s₀ ≤ value s := fun s hs => hmin hs
    have hv0 : value s₀ ≤ Real.log (∑ y, mx W y) := by
      have := hmin' 0 ⟨le_rfl, by linarith⟩
      rw [hvdef 0, if_pos rfl] at this
      exact this
    refine ⟨s₀, hs₀, hmin', ?_, ?_, ?_⟩
    · intro s hs
      by_cases hsl : s ≤ 1 - η
      · exact hmin' s ⟨hs.1.le, hsl⟩
      · push Not at hsl
        rw [hvdef s, if_neg hs.1.ne']
        obtain ⟨hM1, -, -⟩ := Mf_bounds p W hW0 hW1 m hm hpm hp1 hs.1 hs.2.le
        unfold fv
        have hu : 0 < 1 - s := by linarith [hs.2]
        have h1 : 0 ≤ Real.log (Mf p W s) / (1 - s) := div_nonneg (Real.log_nonneg hM1) hu.le
        have h2 : Real.log (1 - s) < Real.log η := Real.log_lt_log hu (by linarith)
        have h3 : Real.log η = -(Real.log 2 + 2 * Real.log (∑ y, mx W y)) := by
          rw [hηdef, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring
        have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith
    · intro ε hε
      set δ := min (1 - η) (ε / (L + 1)) with hδ
      have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
      have hδ1 : δ ≤ 1 - η := min_le_left _ _
      have hδ2 : δ ≤ ε / (L + 1) := min_le_right _ _
      refine ⟨max s₀ δ, ⟨lt_of_lt_of_le hδ0 (le_max_right _ _), ?_⟩, ?_⟩
      · exact lt_of_le_of_lt (max_le hs₀.2 hδ1) (by linarith)
      · have hmem : max s₀ δ ∈ Set.Icc (0 : ℝ) (1 - η) :=
          ⟨le_trans hδ0.le (le_max_right _ _), max_le hs₀.2 hδ1⟩
        have h1 := hlip (max s₀ δ) s₀ hmem hs₀
        have h2 : |max s₀ δ - s₀| ≤ ε / (L + 1) := by
          rw [abs_le]; constructor
          · have := le_max_left s₀ δ
            have : 0 ≤ ε / (L + 1) := by positivity
            linarith
          · rcases le_total s₀ δ with h | h
            · rw [max_eq_right h]; linarith [hs₀.1]
            · rw [max_eq_left h]; simp; positivity
        have h3 : L * (ε / (L + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left h2 hL0
        have h5 := (abs_le.1 h1).2
        linarith
    · intro N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hη' : 0 < 1 - η := by linarith
      set a := s₀ * N / (1 - η) with ha
      have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (mul_nonneg hs₀.1 hNr.le) hη'.le
      have haN : a ≤ N := by
        rw [ha, div_le_iff₀ hη']
        nlinarith [hs₀.2]
      have hjN : ⌊a⌋₊ < N + 1 := by
        rw [Nat.floor_lt ha0]; push_cast; linarith
      refine ⟨⟨⌊a⌋₊, hjN⟩, ?_⟩
      simp only
      have hf1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha0
      have hf2 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
      set σ := (⌊a⌋₊ : ℝ) * (1 - η) / N with hσ
      have hσ1 : σ ≤ s₀ := by
        rw [hσ, div_le_iff₀ hNr]
        have : (⌊a⌋₊ : ℝ) * (1 - η) ≤ a * (1 - η) := mul_le_mul_of_nonneg_right hf1 hη'.le
        rw [ha, div_mul_cancel₀ _ hη'.ne'] at this
        linarith
      have hσ2 : s₀ - σ ≤ (1 - η) / N := by
        have : a * (1 - η) < ((⌊a⌋₊ : ℝ) + 1) * (1 - η) := mul_lt_mul_of_pos_right hf2 hη'
        rw [ha, div_mul_cancel₀ _ hη'.ne'] at this
        rw [hσ, ← sub_nonneg]
        have e : (1 - η) / N - (s₀ - (⌊a⌋₊ : ℝ) * (1 - η) / N) =
            ((1 - η) - s₀ * N + (⌊a⌋₊ : ℝ) * (1 - η)) / N := by field_simp; ring
        rw [e]
        apply div_nonneg _ hNr.le
        linarith
      have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
      have hmem : σ ∈ Set.Icc (0 : ℝ) (1 - η) := ⟨hσ0, le_trans hσ1 hs₀.2⟩
      have h1 := hlip σ s₀ hmem hs₀
      have h2 : |σ - s₀| ≤ 1 / N := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        refine le_trans hσ2 (div_le_div_of_nonneg_right (by linarith) hNr.le)
      have h3 := mul_le_mul_of_nonneg_left h2 hL0
      have h4 := (abs_le.1 h1).2
      have h5 : L * (1 / N) = L / N := by ring
      linarith
