import OMAStatements.S_mo_93931
import Mathlib

/-!
Since `sqrt n → ∞` and `r n → ε > 0`, the product `sqrt n * r n` tends to `+∞`, so
`-(sqrt n) * r n → -∞` and its exponential tends to `0`. The sequence `p` agrees with this
exponential eventually.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_93931.main := by
  intro ε hε p r hr hp
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop :=
    h1.atTop_mul_pos hε hr
  have h3 : Tendsto (fun n : ℕ => -(Real.sqrt (n : ℝ)) * r n) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp h2).congr fun n => ?_
    simp
  have h4 : Tendsto (fun n : ℕ => Real.exp (-(Real.sqrt (n : ℝ)) * r n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h3
  refine h4.congr' ?_
  filter_upwards [hp] with n hn
  exact hn.symm
