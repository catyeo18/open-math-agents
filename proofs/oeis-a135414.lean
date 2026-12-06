import OMAStatements.S_oeis_a135414
import Mathlib

namespace OMA.P135414
open OMA.S_oeis_a135414

lemma a_rec (n : ℕ) (h : 3 ≤ n) : a n = n - a (a (n - 2)) := by
  unfold a
  conv_lhs => rw [aAux, Nat.strongRec]
  simp only [show n ≠ 0 by omega, show ¬ n ≤ 2 by omega, dite_false]
  rfl

lemma a_zero : a 0 = 0 := by
  unfold a; rw [aAux, Nat.strongRec]; simp

lemma a_small (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2) : a n = 1 := by
  unfold a; rw [aAux, Nat.strongRec]
  simp [show n ≠ 0 by omega, h2]

lemma a_le (n : ℕ) : a n ≤ n := (aAux n).2

lemma a_pos (n : ℕ) (h : 1 ≤ n) : 1 ≤ a n := by
  rcases le_or_gt n 2 with h2 | h2
  · rw [a_small n h h2]
  · rw [a_rec n (by omega)]
    have := a_le (a (n - 2)); have := a_le (n - 2); omega

lemma fv (x : ℝ) (k : ℤ) (h1 : (k : ℝ) ≤ x) (h2 : x < k + 1) : ⌊x⌋ = k :=
  Int.floor_eq_iff.2 ⟨h1, h2⟩

lemma core (φ α : ℝ) (hφ2 : φ ^ 2 = 1 - φ) (hl : 0.618 < φ) (hu : φ < 0.61804)
    (h0 : 0 ≤ α) (h1 : α < 1) (n1 : α + φ ≠ 1) (n2 : α + 2 * φ ≠ 2)
    (n5 : α + 5 * φ ≠ 4) (e : ℤ) (he : e = 2 + ⌊α + φ⌋ - ⌊α + 3 * φ⌋) :
    ⌊α + 2 * φ⌋ + ⌊α + 3 * φ⌋ - ⌊α + 5 * φ⌋ + ⌊(e : ℝ) * φ - α * (1 + φ)⌋ +
      ⌊((e : ℝ) + 1) * φ - α * (1 + φ)⌋ - ⌊((e : ℝ) + 3) * φ - α * (1 + φ)⌋ = -2 := by
  have hp : 0 < 1 + φ := by linarith
  rcases lt_or_ge α (2 - 3 * φ) with hA | hA
  · have p1 := mul_le_mul_of_nonneg_right h0 hp.le
    have p2 := mul_lt_mul_of_pos_right hA hp
    rw [fv (α + φ) 0 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 3 * φ) 1 (by push_cast; linarith) (by push_cast; linarith)] at he
    obtain rfl : e = 1 := by omega
    rw [fv (α + 2 * φ) 1 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 3 * φ) 1 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 5 * φ) 3 (by push_cast; linarith) (by push_cast; linarith),
      fv _ 0 (by push_cast; nlinarith) (by push_cast; nlinarith),
      fv _ 1 (by push_cast; nlinarith) (by push_cast; nlinarith),
      fv _ 2 (by push_cast; nlinarith) (by push_cast; nlinarith)]
    norm_num
  rcases lt_or_ge α (1 - φ) with hB | hB
  · have p1 := mul_le_mul_of_nonneg_right hA hp.le
    have p2 := mul_lt_mul_of_pos_right hB hp
    rw [fv (α + φ) 0 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 3 * φ) 2 (by push_cast; linarith) (by push_cast; linarith)] at he
    obtain rfl : e = 0 := by omega
    rw [fv (α + 2 * φ) 1 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 3 * φ) 2 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 5 * φ) 3 (by push_cast; linarith) (by push_cast; linarith),
      fv _ (-1) (by push_cast; nlinarith) (by push_cast; nlinarith),
      fv _ 0 (by push_cast; nlinarith) (by push_cast; nlinarith),
      fv _ 1 (by push_cast; nlinarith) (by push_cast; nlinarith)]
    norm_num
  have hB' : 1 - φ < α := lt_of_le_of_ne hB (fun h => n1 (by linarith))
  rcases lt_or_ge α (2 - 2 * φ) with hC | hC
  · have p1 := mul_lt_mul_of_pos_right hB' hp
    have p2 := mul_lt_mul_of_pos_right hC hp
    rw [fv (α + φ) 1 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 3 * φ) 2 (by push_cast; linarith) (by push_cast; linarith)] at he
    obtain rfl : e = 1 := by omega
    rw [fv (α + 2 * φ) 1 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 3 * φ) 2 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 5 * φ) 3 (by push_cast; linarith) (by push_cast; linarith),
      fv _ (-1) (by push_cast; nlinarith) (by push_cast; nlinarith),
      fv _ 0 (by push_cast; nlinarith) (by push_cast; nlinarith),
      fv _ 1 (by push_cast; nlinarith) (by push_cast; nlinarith)]
    norm_num
  have hC' : 2 - 2 * φ < α := lt_of_le_of_ne hC (fun h => n2 (by linarith))
  rcases lt_or_ge α (4 - 5 * φ) with hD | hD
  · have p1 := mul_lt_mul_of_pos_right hC' hp
    have p2 := mul_lt_mul_of_pos_right hD hp
    rw [fv (α + φ) 1 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 3 * φ) 2 (by push_cast; linarith) (by push_cast; linarith)] at he
    obtain rfl : e = 1 := by omega
    rw [fv (α + 2 * φ) 2 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 3 * φ) 2 (by push_cast; linarith) (by push_cast; linarith),
      fv (α + 5 * φ) 3 (by push_cast; linarith) (by push_cast; linarith),
      fv _ (-1) (by push_cast; nlinarith) (by push_cast; nlinarith),
      fv _ (-1) (by push_cast; nlinarith) (by push_cast; nlinarith),
      fv _ 1 (by push_cast; nlinarith) (by push_cast; nlinarith)]
    norm_num
  have hD' : 4 - 5 * φ < α := lt_of_le_of_ne hD (fun h => n5 (by linarith))
  have p1 := mul_lt_mul_of_pos_right hD' hp
  have p2 := mul_lt_mul_of_pos_right h1 hp
  rw [fv (α + φ) 1 (by push_cast; linarith) (by push_cast; linarith),
    fv (α + 3 * φ) 2 (by push_cast; linarith) (by push_cast; linarith)] at he
  obtain rfl : e = 1 := by omega
  rw [fv (α + 2 * φ) 2 (by push_cast; linarith) (by push_cast; linarith),
    fv (α + 3 * φ) 2 (by push_cast; linarith) (by push_cast; linarith),
    fv (α + 5 * φ) 4 (by push_cast; linarith) (by push_cast; linarith),
    fv _ (-1) (by push_cast; nlinarith) (by push_cast; nlinarith),
    fv _ (-1) (by push_cast; nlinarith) (by push_cast; nlinarith),
    fv _ 0 (by push_cast; nlinarith) (by push_cast; nlinarith)]
  norm_num

noncomputable def f (n : ℕ) : ℤ :=
  2 + ⌊(n : ℝ) * phi⌋ + ⌊((n : ℝ) + 1) * phi⌋ - ⌊((n : ℝ) + 3) * phi⌋

lemma phi_sq : phi ^ 2 = 1 - phi := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

lemma phi_bounds : 0.618 < phi ∧ phi < 0.61804 := by
  unfold phi
  have h1 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < 2.23608 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

lemma phi_irr : Irrational phi := by
  unfold phi
  have h : Irrational (Real.sqrt 5) := by
    have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    simpa using this
  have := (h.sub_intCast 1).div_natCast (m := 2) (by norm_num)
  simpa using this

lemma not_int (N c : ℕ) (hc : 0 < c) (k : ℤ) : ((N : ℝ) + c) * phi ≠ k := by
  intro h
  have := phi_irr.natCast_mul (m := N + c) (by omega)
  push_cast at this
  exact this.ne_int k h

lemma key (N : ℕ) (m : ℕ) (hm : (m : ℤ) = f N) : f (N + 2) + f m = N + 2 := by
  obtain ⟨hl, hu⟩ := phi_bounds
  have hφ2 := phi_sq
  set P := ⌊(N : ℝ) * phi⌋ with hP
  set α := (N : ℝ) * phi - P with hα
  have h0 : 0 ≤ α := by have := Int.floor_le ((N : ℝ) * phi); linarith
  have h1 : α < 1 := by have := Int.lt_floor_add_one ((N : ℝ) * phi); linarith
  have shift : ∀ c : ℝ, ⌊((N : ℝ) + c) * phi⌋ = P + ⌊α + c * phi⌋ := by
    intro c
    rw [show ((N : ℝ) + c) * phi = (α + c * phi) + (P : ℤ) by rw [hα]; ring, Int.floor_add_intCast]
    ring
  have n1 : α + phi ≠ 1 := by
    intro h; apply not_int N 1 one_pos (P + 1); push_cast; linarith
  have n2 : α + 2 * phi ≠ 2 := by
    intro h; apply not_int N 2 two_pos (P + 2); push_cast; linarith
  have n5 : α + 5 * phi ≠ 4 := by
    intro h; apply not_int N 5 (by norm_num) (P + 4); push_cast; linarith
  set e : ℤ := 2 + ⌊α + phi⌋ - ⌊α + 3 * phi⌋ with he
  have hfN : f N = P + e := by
    unfold f
    rw [shift 1, shift 3, he]
    simp only [one_mul]; ring
  have hmR : (m : ℝ) = P + e := by exact_mod_cast hm.trans hfN
  have shift2 : ∀ c : ℝ, ⌊((m : ℝ) + c) * phi⌋ = (N - P) + ⌊((e : ℝ) + c) * phi - α * (1 + phi)⌋ := by
    intro c
    rw [show ((m : ℝ) + c) * phi = (((e : ℝ) + c) * phi - α * (1 + phi)) + ((N - P : ℤ) : ℝ) by
      rw [hmR]; push_cast; rw [hα]
      have : (P : ℝ) * phi = (N : ℝ) * phi ^ 2 - α * phi := by rw [hα]; ring
      nlinarith [hφ2], Int.floor_add_intCast]
    ring
  have hfN2 : f (N + 2) = 2 + P + ⌊α + 2 * phi⌋ + ⌊α + 3 * phi⌋ - ⌊α + 5 * phi⌋ := by
    unfold f; push_cast
    rw [show ((N : ℝ) + 2 + 1) = (N : ℝ) + 3 by ring, show ((N : ℝ) + 2 + 3) = (N : ℝ) + 5 by ring,
      shift 2, shift 3, shift 5]; ring
  have hfm : f m = 2 + (N - P) + ⌊(e : ℝ) * phi - α * (1 + phi)⌋ +
      ⌊((e : ℝ) + 1) * phi - α * (1 + phi)⌋ - ⌊((e : ℝ) + 3) * phi - α * (1 + phi)⌋ := by
    unfold f
    have := shift2 0; simp only [add_zero] at this
    rw [this, shift2 1, shift2 3]; ring
  have hc := core phi α hφ2 hl hu h0 h1 n1 n2 n5 e he
  rw [hfN2, hfm]; linarith

theorem sol : type_of% @OMA.S_oeis_a135414.main := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    show (a n : ℤ) = f n
    rcases le_or_gt n 2 with h2 | h2
    · rw [a_small n hn h2]
      obtain ⟨hl, hu⟩ := phi_bounds
      interval_cases n
      · unfold f; push_cast
        rw [fv _ 0 (by push_cast; linarith) (by push_cast; linarith),
          fv _ 1 (by push_cast; linarith) (by push_cast; linarith),
          fv _ 2 (by push_cast; linarith) (by push_cast; linarith)]; norm_num
      · unfold f; push_cast
        rw [fv _ 1 (by push_cast; linarith) (by push_cast; linarith),
          fv _ 1 (by push_cast; linarith) (by push_cast; linarith),
          fv _ 3 (by push_cast; linarith) (by push_cast; linarith)]; norm_num
    · have hr := a_rec n (by omega)
      set m := a (n - 2) with hmdef
      have hm1 : 1 ≤ m := a_pos _ (by omega)
      have hmle : m ≤ n - 2 := a_le _
      have hIm : (m : ℤ) = f (n - 2) := ih (n - 2) (by omega) (by omega)
      have hIa : (a m : ℤ) = f m := ih m (by omega) hm1
      have hk := key (n - 2) m hIm
      rw [show n - 2 + 2 = n by omega] at hk
      have := a_le m
      rw [hr]; push_cast [show a m ≤ n by omega]
      rw [hIa, Nat.cast_sub (show 2 ≤ n by omega)] at *; push_cast at hk ⊢; linarith

end OMA.P135414

theorem OMA.solution : type_of% @OMA.S_oeis_a135414.main := OMA.P135414.sol
