import OMAStatements.S_mo_363924
import Mathlib

/-!
F(M+N,p,x) - F(M,p,x) = N, so F is uniformly elliptic with constants 1 and 1.
With m = max 0 (x + 1/4), the function u has derivative m^2/4 and second derivative m/2
(the kink at m = 0 is handled by hasDerivAt_of_hasDerivAt_of_ne'), so u is C^2 and
F(u'', u', x) = m/2 - sqrt(m^2/4) = 0. Finally u(1/2) = ε + 9/256 and u(-1/2) = ε,
and ε (K + 1) = 9/256 makes the ratio exceed K.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363924.main := by
  constructor
  · refine ⟨1, 1, one_pos, le_rfl, fun M p x N _ => ?_⟩
    simp only [OMA.S_mo_363924.F]
    constructor <;> linarith
  · intro K hK
    have hK1 : 0 < K + 1 := by linarith
    obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (K + 1) = 9 / 256 :=
      ⟨9 / 256 / (K + 1), div_pos (by norm_num) hK1, div_mul_cancel₀ _ hK1.ne'⟩
    have hP3 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (max 0 t) ^ 3) (3 * (max 0 y) ^ 2) y := by
      intro y
      refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun y => 3 * (max 0 y) ^ 2)
        ?_ ?_ ?_ y
      · intro z hz
        show HasDerivAt (fun t : ℝ => (max 0 t) ^ 3) (3 * (max 0 z) ^ 2) z
        rcases lt_or_gt_of_ne hz with hz | hz
        · have e : (fun t : ℝ => (max 0 t) ^ 3) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hz] with t ht
            simp [max_eq_left (Set.mem_Iio.1 ht).le]
          rw [max_eq_left hz.le]
          have h0 : (3 : ℝ) * 0 ^ 2 = 0 := by norm_num
          rw [h0]
          exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq e
        · have e : (fun t : ℝ => (max 0 t) ^ 3) =ᶠ[nhds z] fun t => t ^ 3 := by
            filter_upwards [Ioi_mem_nhds hz] with t ht
            rw [max_eq_right ht.le]
          rw [max_eq_right hz.le]
          have h := hasDerivAt_pow 3 z
          norm_num at h
          exact h.congr_of_eventuallyEq e
      · exact ((continuous_const.max continuous_id).pow 3).continuousAt
      · exact (continuous_const.mul ((continuous_const.max continuous_id).pow 2)).continuousAt
    have hP2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 y) y := by
      intro y
      refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun y => 2 * max 0 y)
        ?_ ?_ ?_ y
      · intro z hz
        show HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 z) z
        rcases lt_or_gt_of_ne hz with hz | hz
        · have e : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hz] with t ht
            simp [max_eq_left (Set.mem_Iio.1 ht).le]
          rw [max_eq_left hz.le]
          have h0 : (2 : ℝ) * 0 = 0 := by norm_num
          rw [h0]
          exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq e
        · have e : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[nhds z] fun t => t ^ 2 := by
            filter_upwards [Ioi_mem_nhds hz] with t ht
            rw [max_eq_right ht.le]
          rw [max_eq_right hz.le]
          have h := hasDerivAt_pow 2 z
          norm_num at h
          exact h.congr_of_eventuallyEq e
      · exact ((continuous_const.max continuous_id).pow 2).continuousAt
      · exact (continuous_const.mul (continuous_const.max continuous_id)).continuousAt
    have d1 : ∀ x : ℝ, HasDerivAt (OMA.S_mo_363924.u ε (1 / 4)) ((max 0 (x + 1 / 4)) ^ 2 / 4) x := by
      intro x
      have h := (((hP3 (x + 1 / 4)).comp_add_const x (1 / 4)).div_const 12).const_add ε
      have e : (max 0 (x + 1 / 4)) ^ 2 / 4 = 3 * (max 0 (x + 1 / 4)) ^ 2 / 12 := by ring
      rw [e]
      exact h
    have d2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (max 0 (x + 1 / 4)) ^ 2 / 4)
        (max 0 (x + 1 / 4) / 2) x := by
      intro x
      have h := ((hP2 (x + 1 / 4)).comp_add_const x (1 / 4)).div_const 4
      have e : max 0 (x + 1 / 4) / 2 = 2 * max 0 (x + 1 / 4) / 4 := by ring
      rw [e]
      exact h
    have hd1 : deriv (OMA.S_mo_363924.u ε (1 / 4)) = fun x : ℝ => (max 0 (x + 1 / 4)) ^ 2 / 4 :=
      funext fun x => (d1 x).deriv
    have hd2 : deriv (fun x : ℝ => (max 0 (x + 1 / 4)) ^ 2 / 4) = fun x : ℝ => max 0 (x + 1 / 4) / 2 :=
      funext fun x => (d2 x).deriv
    refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
    · rw [show (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun x => (d1 x).differentiableAt, fun h => absurd h WithTop.one_ne_top, ?_⟩
      rw [contDiff_one_iff_deriv, hd1, hd2]
      exact ⟨fun x => (d2 x).differentiableAt,
        (continuous_const.max (continuous_id.add continuous_const)).div_const 2⟩
    · intro x _
      show 0 < ε + (max 0 (x + 1 / 4)) ^ 3 / 12
      have h1 := pow_nonneg (le_max_left 0 (x + 1 / 4)) 3
      linarith
    · intro x
      rw [hd1, hd2]
      simp only [OMA.S_mo_363924.F]
      have hm := le_max_left 0 (x + 1 / 4)
      rw [abs_of_nonneg (by positivity), show (max 0 (x + 1 / 4)) ^ 2 / 4 = (max 0 (x + 1 / 4) / 2) ^ 2 by ring,
        Real.sqrt_sq (by linarith), sub_self]
    · have hu1 : OMA.S_mo_363924.u ε (1 / 4) (1 / 2) = ε + 9 / 256 := by
        simp only [OMA.S_mo_363924.u]
        rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2 + 1 / 4)]
        norm_num
      have hu2 : OMA.S_mo_363924.u ε (1 / 4) (-1 / 2) = ε := by
        simp only [OMA.S_mo_363924.u]
        rw [max_eq_left (by norm_num : (-1 / 2 : ℝ) + 1 / 4 ≤ 0)]
        norm_num
      rw [hu1, hu2, lt_div_iff₀ hε]
      nlinarith
