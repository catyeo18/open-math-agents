import OMAStatements.S_mo_393975

open OMA.S_mo_393975
open scoped BigOperators

lemma mo393975_weight_add {n : ℕ} (y z : M n) :
    weightSum n (y + z) = weightSum n y + weightSum n z := by
  simp [weightSum, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]

lemma mo393975_inS_right {n : ℕ} {x y z : M n}
    (hx : InS n x) (hy : InS n y) (h : x = y + z) : InS n z := by
  unfold InS at *
  rw [h, mo393975_weight_add] at hx
  have hadd := hy.add (Nat.ModEq.refl (weightSum n z))
  rw [zero_add] at hadd
  exact hadd.symm.trans hx

lemma mo393975_irred_iff {n : ℕ} (x : M n) :
    Irred n x ↔ MinimalZeroSum n x := by
  constructor
  · rintro ⟨hx, hx0, hirred⟩
    refine ⟨hx, hx0, ?_⟩
    intro y hy hy0 hyx hle
    let z : M n := fun i => x i - y i
    have h : x = y + z := by
      funext i
      change x i = y i + (x i - y i)
      exact (Nat.add_sub_of_le (hle i)).symm
    have hz := mo393975_inS_right hx hy h
    rcases hirred y z hy hz h with hzero | hzero
    · exact hy0 hzero
    · exact hyx (by simpa [hzero] using h.symm)
  · rintro ⟨hx, hx0, hmin⟩
    refine ⟨hx, hx0, ?_⟩
    intro y z hy _ h
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    right
    have hyx : y = x := by
      by_contra hne
      apply hmin y hy hy0 hne
      intro i
      rw [h, Pi.add_apply]
      change y i ≤ y i + z i
      omega
    funext i
    have hi := congrFun h i
    rw [← hyx, Pi.add_apply] at hi
    change z i = 0
    omega

lemma mo393975_sum_pos {n : ℕ} {x : M n} (hx : x ≠ 0) :
    0 < ∑ i, x i := by
  classical
  by_contra! h
  apply hx
  funext i
  have hi : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
  change x i = 0
  omega

lemma mo393975_decompose {n : ℕ} (x : M n) (hx : InS n x) :
    ∃ l : List (M n), (∀ y ∈ l, Irred n y) ∧ l.sum = x := by
  classical
  suffices h : ∀ k : ℕ, ∀ x : M n, (∑ i, x i) = k → InS n x →
      ∃ l : List (M n), (∀ y ∈ l, Irred n y) ∧ l.sum = x by
    exact h _ x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro x hk hx
      by_cases hx0 : x = 0
      · exact ⟨[], by simp, by simp [hx0]⟩
      by_cases hirred : Irred n x
      · exact ⟨[x], by simpa, by simp⟩
      have hsplit : ∃ y z : M n, InS n y ∧ InS n z ∧ x = y + z ∧ y ≠ 0 ∧ z ≠ 0 := by
        have h : ¬ (∀ y z : M n, InS n y → InS n z →
            x = y + z → y = 0 ∨ z = 0) := fun h => hirred ⟨hx, hx0, h⟩
        push Not at h
        exact h
      obtain ⟨y, z, hy, hz, hxyz, hy0, hz0⟩ := hsplit
      have hadd : k = (∑ i, y i) + (∑ i, z i) := by
        rw [← hk, hxyz]
        simp [Pi.add_apply, Finset.sum_add_distrib]
      have hypos := mo393975_sum_pos hy0
      have hzpos := mo393975_sum_pos hz0
      obtain ⟨ly, hly, hsy⟩ := ih _ (by omega) y rfl hy
      obtain ⟨lz, hlz, hsz⟩ := ih _ (by omega) z rfl hz
      refine ⟨ly ++ lz, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hly w hw
        · exact hlz w hw
      · rw [List.sum_append, hsy, hsz, hxyz]

lemma mo393975_coordinate_bound {n : ℕ} {x : M n} (hx : Irred n x)
    (i : Fin (n - 1)) : x i ≤ n := by
  classical
  by_contra! hlt
  let y : M n := fun j => if j = i then n else 0
  have hweight : weightSum n y = (i.val + 1) * n := by
    rw [weightSum, Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hji
      simp [y, hji]
    · simp
  have hy : InS n y := by
    unfold InS
    rw [hweight, Nat.modEq_zero_iff_dvd]
    exact ⟨i.val + 1, Nat.mul_comm _ _⟩
  have hyi : y i = n := by simp [y]
  have hy0 : y ≠ 0 := by
    intro he
    have hzero : y i = 0 := congrFun he i
    have hi := i.isLt
    omega
  have hyx : y ≠ x := by
    intro he
    have hi := congrFun he i
    omega
  have hle : y ≤ x := by
    intro j
    by_cases hj : j = i
    · subst j
      exact hyi.trans_le (Nat.le_of_lt hlt)
    · simp [y, hj]
  exact ((mo393975_irred_iff x).mp hx).2.2 y hy hy0 hyx hle

lemma mo393975_finite (n : ℕ) : Set.Finite {x : M n | Irred n x} := by
  let f : (Fin (n - 1) → Fin (n + 1)) → M n := fun a i => (a i).val
  apply (Set.finite_range f).subset
  intro x hx
  have hb : ∀ i, x i ≤ n := mo393975_coordinate_bound hx
  refine ⟨fun i => ⟨x i, Nat.lt_succ_of_le (hb i)⟩, ?_⟩
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_393975.main := by
  intro n _
  exact ⟨mo393975_decompose, mo393975_irred_iff, mo393975_finite n⟩
