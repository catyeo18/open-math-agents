import OMAStatements.S_mo_104924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_104924.main := by
  rintro ⟨v, E, hv, hE, hvI, heq⟩
  have coord0 : ∀ z : ℂ, z * v z 0 + v z 1 = E z * v z 0 := by
    intro z
    have h := congrFun (heq z) 0
    simpa [OMA.S_mo_104924.H, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail] using h
  have coord1 : ∀ z : ℂ, v z 0 + (-z) * v z 1 = E z * v z 1 := by
    intro z
    have h := congrFun (heq z) 1
    simpa [OMA.S_mo_104924.H, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail] using h
  have hv0_ne_of_vne : ∀ z : ℂ, v z ≠ 0 → v z 0 ≠ 0 := by
    intro z hz h0
    apply hz
    funext j
    fin_cases j
    · exact h0
    · have h := coord0 z
      rw [h0] at h
      simpa using h
  have hrel : ∀ z : ℂ, (E z ^ 2 - z ^ 2 - 1) * v z 0 = 0 := by
    intro z
    have hA : v z 1 = (E z - z) * v z 0 := by
      have h := coord0 z
      linear_combination h
    have hB : v z 0 = (E z + z) * v z 1 := by
      have h := coord1 z
      linear_combination h
    have hmul : v z 0 = (E z ^ 2 - z ^ 2) * v z 0 := by
      calc
        v z 0 = (E z + z) * v z 1 := hB
        _ = (E z + z) * ((E z - z) * v z 0) := by rw [hA]
        _ = (E z ^ 2 - z ^ 2) * v z 0 := by ring
    calc
      (E z ^ 2 - z ^ 2 - 1) * v z 0
          = (E z ^ 2 - z ^ 2) * v z 0 - v z 0 := by ring
      _ = v z 0 - v z 0 := by rw [← hmul]
      _ = 0 := by ring
  have hI2 : Complex.I ^ 2 = -1 := by
    rw [pow_two, Complex.I_mul_I]
  have hE_I : E Complex.I = 0 := by
    have hv0I : v Complex.I 0 ≠ 0 := hv0_ne_of_vne Complex.I hvI
    have hrelI := hrel Complex.I
    rw [hI2] at hrelI
    ring_nf at hrelI
    have hrelI' : E Complex.I ^ 2 * v Complex.I 0 = 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hrelI
    have hsq : E Complex.I ^ 2 = 0 :=
      (mul_eq_zero.mp hrelI').resolve_right hv0I
    have hsq' : E Complex.I * E Complex.I = 0 := by
      simpa [pow_two] using hsq
    exact mul_self_eq_zero.mp hsq'
  have hv_event : Filter.Eventually (fun z : ℂ => v z ≠ 0) (nhds Complex.I) :=
    hv.continuous.continuousAt.eventually_ne hvI
  have hEeq_event : Filter.Eventually (fun z : ℂ => E z ^ 2 = z ^ 2 + 1) (nhds Complex.I) := by
    filter_upwards [hv_event] with z hz
    have hv0z : v z 0 ≠ 0 := hv0_ne_of_vne z hz
    have hrelz := hrel z
    have hzero : E z ^ 2 - z ^ 2 - 1 = 0 :=
      (mul_eq_zero.mp hrelz).resolve_right hv0z
    have h1 : E z ^ 2 - z ^ 2 = 1 := sub_eq_zero.mp hzero
    calc
      E z ^ 2 = (E z ^ 2 - z ^ 2) + z ^ 2 := by ring
      _ = 1 + z ^ 2 := by rw [h1]
      _ = z ^ 2 + 1 := by ring
  have hEat : HasDerivAt E (deriv E Complex.I) Complex.I :=
    (hE Complex.I).hasDerivAt
  have hE2 : HasDerivAt (fun z : ℂ => E z ^ 2) 0 Complex.I := by
    have hmul : HasDerivAt (fun z : ℂ => E z * E z)
        (deriv E Complex.I * E Complex.I + E Complex.I * deriv E Complex.I) Complex.I :=
      hEat.mul hEat
    have hval : deriv E Complex.I * E Complex.I + E Complex.I * deriv E Complex.I = 0 := by
      rw [hE_I]
      ring
    have hsq0 : HasDerivAt (fun z : ℂ => E z * E z) 0 Complex.I := by
      simpa [hval] using hmul
    simpa [pow_two] using hsq0
  have hz2 : HasDerivAt (fun z : ℂ => z ^ 2 + 1) ((2 : ℂ) * Complex.I) Complex.I := by
    have hz : HasDerivAt (fun z : ℂ => z ^ 2) ((2 : ℂ) * Complex.I) Complex.I := by
      simpa using (hasDerivAt_pow 2 Complex.I)
    exact hz.add_const 1
  have hF_deriv : HasDerivAt (fun z : ℂ => E z ^ 2 - (z ^ 2 + 1))
      (0 - ((2 : ℂ) * Complex.I)) Complex.I :=
    hE2.sub hz2
  have hF_zero : HasDerivAt (fun z : ℂ => E z ^ 2 - (z ^ 2 + 1)) 0 Complex.I := by
    have hconst : HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 Complex.I :=
      hasDerivAt_const Complex.I 0
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [hEeq_event] with z hz
    rw [hz]
    ring
  have hderiv_zero : (0 - ((2 : ℂ) * Complex.I)) = 0 :=
    hF_deriv.unique hF_zero
  have hneg : -((2 : ℂ) * Complex.I) = 0 := by
    simpa using hderiv_zero
  have h2I : ((2 : ℂ) * Complex.I) = 0 := neg_eq_zero.mp hneg
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hI0 : Complex.I = 0 :=
    (mul_eq_zero.mp h2I).resolve_left h2ne
  exact Complex.I_ne_zero hI0
