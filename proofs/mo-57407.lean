import OMAStatements.S_mo_57407
import Mathlib

open OMA.S_mo_57407
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_57407.main := by
  classical
  intro Ω mΩ P hP m n hm hn X hX b d K hb hd hK R hR
  let Y (i : Obs m n) (ω : Ω) : ℝ := w i * X ω i
  let T (ω : Ω) : ℝ := ∑ i, Y i ω
  let L (i : Obs m n) : (Obs m n → ℝ) →L[ℝ] ℝ :=
    w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Obs m n => ℝ) i
  have hL (i : Obs m n) (x : Obs m n → ℝ) : L i x = w i * x i := by
    first
    | rfl
    | simp [L, smul_eq_mul]
  have hY (i : Obs m n) : HasGaussianLaw (Y i) P := by
    have he : (fun ω => L i (X ω)) = Y i := funext fun ω => hL i (X ω)
    rw [← he]
    exact hX.map (L i)
  have hT : HasGaussianLaw T P := by
    have he : (fun ω => (∑ i, L i) (X ω)) = T := by
      funext ω
      change (∑ i, L i) (X ω) = ∑ i, Y i ω
      first
      | rw [_root_.sum_apply]
      | rw [ContinuousLinearMap.sum_apply]
      all_goals exact Finset.sum_congr rfl (fun i _ => hL i (X ω))
    rw [← he]
    exact hX.map (∑ i, L i)
  have hMean : (∫ ω, T ω ∂P) = d := by
    calc
      (∫ ω, T ω ∂P) = ∑ i : Obs m n, ∫ ω, Y i ω ∂P := by
        change (∫ ω, ∑ i : Obs m n, Y i ω ∂P) = _
        first
        | exact integral_finsetSum Finset.univ (fun i _ => (hY i).integrable)
        | exact integral_finset_sum Finset.univ (fun i _ => (hY i).integrable)
      _ = d := by
        simp only [Y, integral_const_mul, Fintype.sum_sum_type, hb, hd]
        change (∑ _ : Fin m, -(m : ℝ)⁻¹ * b) +
          (∑ _ : Fin n, (n : ℝ)⁻¹ * (b + d)) = d
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm0, hn0] <;> ring
  have hVariance :
      variance T P = ∑ i : Obs m n, ∑ j : Obs m n, w i * (w j * K i j) := by
    calc
      variance T P = ∑ i : Obs m n, ∑ j : Obs m n, covariance (Y i) (Y j) P :=
        variance_fun_sum (fun i => (hY i).memLp_two)
      _ = _ := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        change covariance (fun ω => w i * X ω i) (fun ω => w j * X ω j) P =
          w i * (w j * K i j)
        rw [covariance_const_mul_left, covariance_const_mul_right, hK]
  change P (T ⁻¹' R) = _
  rw [← Measure.map_apply_of_aemeasurable hT.aemeasurable hR,
    hT.map_eq_gaussianReal, hMean, hVariance]
