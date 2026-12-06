import OMAStatements.S_oeis_a110734
import Mathlib.Data.Nat.Digits.Lemmas

open OMA.S_oeis_a110734

private lemma nines (k : ℕ) : Nat.digits 10 (10^k-1) = List.replicate k 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 10^k := Nat.pow_pos (by decide)
    have h : 10^(k+1)-1 = 9+10*(10^k-1) := by rw [pow_succ]; omega
    rw [h, Nat.digits_add 10 (by decide) 9 (10^k-1) (by decide) (by left; decide), ih]
    rfl

private lemma pack (l : List ℕ) :
    Nat.ofDigits 100 (List.replicate (l.length+1) 9) + 10*Nat.ofDigits 100 l =
      Nat.ofDigits 100 (l.map (fun d => 9+10*d) ++ [9]) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    simp only [List.length_cons, List.replicate_succ, List.map_cons, List.cons_append,
      Nat.ofDigits_cons] at *
    omega

private lemma endsNine (l : List ℕ) (hn : l ≠ []) (h : ∀ x ∈ l, x % 10 = 9) :
    Nat.ofDigits 100 l % 10 = 9 := by
  cases l with
  | nil => contradiction
  | cons x l =>
    have hx := h x (by simp)
    rw [Nat.ofDigits_cons]
    omega

private lemma noInsert (r : ℕ) (hr : 0 < r) : ¬ HasInsertedMultiple (10^(2*r)-1) := by
  rintro ⟨l, hl, hd, hv⟩
  simp only [nines, List.length_replicate] at hl
  rw [nines, ← hl, pack, hl, pow_mul, show (10^2 : ℕ) = 100 by decide] at hv
  let w := l.map (fun x => 9 + 10*x)
  let a := w.take r
  let b := w.drop r
  have hwl : w.length + 1 = 2*r := by simpa [w] using hl
  have ha : a.length = r := by simp [a, min_eq_left (show r ≤ w.length by omega)]
  have hb : b.length + 1 = r := by simp [b]; omega
  have hsplit : a ++ (b ++ [9]) = w ++ [9] := by simp [a, b, ← List.append_assoc]
  rw [← show _ = _ from hsplit, Nat.ofDigits_append, ha] at hv
  have hdigits : ∀ x ∈ w, x < 100 ∧ x % 10 = 9 := by
    simp only [w, List.mem_map, forall_exists_index, and_imp]
    rintro _ d h rfl
    have := hd d h
    omega
  have hsmall : Nat.ofDigits 100 a < 100^r := by
    simpa only [ha] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 100) (l := a)
      (fun x hx => (hdigits x (List.mem_of_mem_take hx)).1)
  have hprefix : Nat.ofDigits 100 b < 100^b.length :=
    Nat.ofDigits_lt_base_pow_length (by decide) (l := b) (fun x hx => (hdigits x (List.mem_of_mem_drop hx)).1)
  have htop : Nat.ofDigits 100 (b ++ [9]) < 100^r - 1 := by
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, ← hb, pow_succ]
    omega
  have hm₁ := endsNine a (by intro h; simp [h] at ha; omega)
    (fun x hx => (hdigits x (List.mem_of_mem_take hx)).2)
  have hm₂ := endsNine (b ++ [9]) (by simp) (by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (hdigits x (List.mem_of_mem_drop h)).2
    · simp_all)
  have hbase : 0 < (100 : ℕ)^r := Nat.pow_pos (by decide)
  let A := Nat.ofDigits 100 a
  let B := Nat.ofDigits 100 (b ++ [9])
  let D := (100 : ℕ)^r
  change D-1 ∣ A+D*B at hv
  have hcong : A+D*B ≡ A+B [MOD D-1] :=
    Nat.ModEq.rfl.add (by simpa only [one_mul] using (Nat.modEq_sub (show 1 ≤ D from hbase)).mul_right B)
  have hfold : D-1 ∣ A+B :=
    Nat.modEq_zero_iff_dvd.mp (hcong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hv))
  have hsum : A+B < 2*(D-1) := by dsimp [A, B, D]; omega
  have hpos : 0 < A+B := by dsimp [A, B]; omega
  have heq : A+B = D-1 := by
    obtain ⟨q, hq⟩ := hfold
    have hqpos : 0 < q := by by_contra h; simp [show q = 0 by omega] at hq; omega
    have hqlt : q < 2 := by
      by_contra h
      have := Nat.mul_le_mul_left (D-1) (show 2 ≤ q by omega)
      rw [← hq, mul_comm] at this
      omega
    simpa [show q = 1 by omega] using hq
  have hmod : D % 10 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp [D, pow_succ, Nat.mul_mod]
  change A % 10 = 9 at hm₁
  change B % 10 = 9 at hm₂
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110734.main) := by
  rintro ⟨N, hN⟩
  let r := N+1
  have hr : 0 < r := Nat.succ_pos _
  have hpow : 2^r ≤ 10^(2*r) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2 ≤ 10^2) _
  have ht : r < 2^r := Nat.lt_two_pow_self
  exact noInsert r hr (hN (10^(2*r)-1) (by omega) (by omega))
