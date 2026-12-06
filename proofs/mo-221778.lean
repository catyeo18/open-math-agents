import OMAStatements.S_mo_221778

open OMA.S_mo_221778

lemma mo221778_dist (x y : Fin 3 → ℝ) :
    distP 3 3 x y =
      (|x 0 - y 0| ^ (3 : ℕ) + |x 1 - y 1| ^ (3 : ℕ) +
        |x 2 - y 2| ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) := by
  have h (a : ℝ) : a ^ (3 : ℝ) = a ^ (3 : ℕ) := Real.rpow_natCast a 3
  simp [distP, Fin.sum_univ_three, h]

lemma mo221778_one_lt (a : ℝ) (ha : 1 < a) : 1 < a ^ (1 / (3 : ℝ)) := by
  simpa only [Real.one_rpow] using
    Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) ha (by norm_num : 0 < (1 / 3 : ℝ))

theorem OMA.solution : type_of% @OMA.S_mo_221778.main := by
  let c : Fin 4 → Fin 3 → ℝ := ![![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0]]
  let r : Fin 4 → ℝ := fun _ => 1 / 2
  have hlast (a b d : ℝ) : (![a, b, d] : Fin 3 → ℝ) 2 = d := rfl
  refine ⟨c, r, ?_, ?_, ?_⟩
  · intro i
    norm_num [r]
  · intro i j hij
    change (1 / 2 : ℝ) + 1 / 2 < distP 3 3 (c i) (c j)
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mo221778_dist]
    apply mo221778_one_lt
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals norm_num [c, hlast]
  · let f : ℝ → (Fin 3 → ℝ) × ℝ :=
      fun t => (![0, 0, t], (2 + |t| ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) - 1 / 2)
    have hf : Function.Injective f := by
      intro a b hab
      simpa [f] using congrArg (fun s : (Fin 3 → ℝ) × ℝ => s.1 2) hab
    refine (Set.infinite_range_of_injective hf).mono ?_
    rintro s ⟨t, rfl⟩
    change 0 < ((f t).2) ∧ ∀ i, distP 3 3 (f t).1 (c i) = (f t).2 + r i
    constructor
    · have h : 1 < (2 + |t| ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) :=
        mo221778_one_lt _ (by have := pow_nonneg (abs_nonneg t) 3; linarith)
      dsimp [f]
      linarith
    · intro i
      rw [mo221778_dist]
      fin_cases i <;> norm_num [c, f, r, hlast] <;> ring
