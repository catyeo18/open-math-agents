import OMAStatements.S_mo_489980
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489980.main := by
  intro t' c₁ d α β r s₀ s' ht hc hd hα1 hα2 hβ1 hβ2 hdβ hr hre him hs
  set L := Real.log (Real.log t') / Real.log t'
  have hre' : |s'.re - s₀.re| ≤ α * β * r := by
    have := Complex.abs_re_le_norm (s' - s₀)
    rw [Complex.sub_re] at this
    linarith
  have hαr : α * β * r = β * (c₁ + d) * L := by
    rw [hr]; field_simp
  rw [hαr, hre] at hre'
  constructor
  · nlinarith [neg_abs_le (s'.re - (1 + d * L))]
  · nlinarith [le_abs_self (s'.re - (1 + d * L))]
