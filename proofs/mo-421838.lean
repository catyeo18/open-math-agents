import OMAStatements.S_mo_421838

open OMA.S_mo_421838

lemma form_ll_421838 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    form A (.inl i) (.inl j) = 0 := by
  simp [form, wedge, dz, dbar]

lemma form_rr_421838 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    form A (.inr i) (.inr j) = 0 := by
  simp [form, wedge, dz, dbar]

lemma form_lr_421838 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    form A (.inl i) (.inr j) = Complex.I * A i j := by
  simp [form, wedge, dz, dbar, mul_ite, ite_mul]

lemma form_rl_421838 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    form A (.inr j) (.inl i) = -(Complex.I * A i j) := by
  simp [form, wedge, dz, dbar, mul_ite, ite_mul, Finset.sum_neg_distrib]

lemma contract_421838 (h g a b : ℂ) :
    h * g * (Complex.I * a) * (-(Complex.I * b)) = h * g * a * b := by
  calc
    _ = -(Complex.I ^ 2) * (h * g * a * b) := by ring
    _ = _ := by simp [Complex.I_sq]

lemma contract_rev_421838 (h g a b : ℂ) :
    g * h * (-(Complex.I * a)) * (Complex.I * b) = h * g * a * b := by
  calc
    _ = h * g * (Complex.I * a) * (-(Complex.I * b)) := by ring
    _ = _ := contract_421838 h g a b

theorem OMA.solution : type_of% @OMA.S_mo_421838.main := by
  intro n H A B _
  unfold exteriorPair
  apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).2
  simp only [Fintype.sum_sum_type, form_ll_421838, form_rr_421838, form_lr_421838,
    form_rl_421838, cometric, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, contract_421838, contract_rev_421838]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i : Fin n => ∑ k : Fin n, ∑ d : Fin n, H i d * H k j * A i j * B k d)]
  have hs (i j : Fin n) :
      (∑ k : Fin n, ∑ d : Fin n, H i d * H k j * A i j * B k d) =
      ∑ d : Fin n, ∑ k : Fin n, H i d * H k j * A i j * B k d :=
    Finset.sum_comm
  simp only [hs]
  ring
