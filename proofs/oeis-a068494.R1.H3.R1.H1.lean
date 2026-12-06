import OMAReductions.R_oeis_a068494_R1_H3_R1

/-! Lehmer's totient condition for odd squarefree integers with at most three prime factors. -/

-- Step oeis-a068494.R1.H3.R1.H1
-- Credit: @DTitovAI

open Finset

private lemma factor_compare {a p : ℕ} (ha : 1 ≤ a) (hp : a ≤ p) :
    (a - 1) * p ≤ a * (p - 1) := by
  have hp1 := ha.trans hp
  zify [ha, hp1] at hp ⊢
  nlinarith

private lemma bound_two {p q : ℕ} (hp : 3 ≤ p) (hq : 5 ≤ q) :
    p * q < 2 * ((p - 1) * (q - 1)) := by
  have h := Nat.mul_le_mul (factor_compare (by decide : 1 ≤ 3) hp)
    (factor_compare (by decide : 1 ≤ 5) hq)
  have hcompare : 8 * (p * q) ≤ 15 * ((p - 1) * (q - 1)) := by
    convert h using 1 <;> ring
  have hpos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 8)
  calc
    8 * (p * q) ≤ 15 * ((p - 1) * (q - 1)) := hcompare
    _ < 16 * ((p - 1) * (q - 1)) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
    _ = 8 * (2 * ((p - 1) * (q - 1))) := by ring

private lemma bound_three {a b c p q r : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hp : a ≤ p) (hq : b ≤ q) (hr : c ≤ r)
    (hsmall : a * b * c < 2 * ((a - 1) * (b - 1) * (c - 1))) :
    p * q * r < 2 * ((p - 1) * (q - 1) * (r - 1)) := by
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul (factor_compare (by omega) hp) (factor_compare (by omega) hq))
    (factor_compare (by omega) hr)
  have hcompare :
      ((a - 1) * (b - 1) * (c - 1)) * (p * q * r) ≤
        (a * b * c) * ((p - 1) * (q - 1) * (r - 1)) := by
    convert h using 1 <;> ring
  have hpos : 0 < (p - 1) * (q - 1) * (r - 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := (a - 1) * (b - 1) * (c - 1))
  calc
    _ ≤ (a * b * c) * ((p - 1) * (q - 1) * (r - 1)) := hcompare
    _ < (2 * ((a - 1) * (b - 1) * (c - 1))) * ((p - 1) * (q - 1) * (r - 1)) :=
      Nat.mul_lt_mul_of_pos_right hsmall hpos
    _ = _ := by ring

private lemma sorted_three (s : Finset ℕ) (hs : s.card = 3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ s = {p, q, r} := by
  have hne : s.Nonempty := card_pos.mp (by omega)
  let p := s.min' hne
  have hp : p ∈ s := s.min'_mem hne
  have hcard : (s.erase p).card = 2 := by rw [card_erase_of_mem hp, hs]
  obtain ⟨q, r, hqr, hset⟩ := card_eq_two.mp hcard
  have hmin (x : ℕ) (hx : x ∈ s.erase p) : p < x := by
    obtain ⟨hxp, hx⟩ := mem_erase.mp hx
    exact lt_of_le_of_ne (s.min'_le x hx) hxp.symm
  have hpq : p < q := hmin q (by simp [hset])
  have hpr : p < r := hmin r (by simp [hset])
  have hfull : s = {p, q, r} := by rw [← hset, insert_erase hp]
  rcases lt_or_gt_of_ne hqr with h | h
  · exact ⟨p, q, r, hpq, h, hfull⟩
  · refine ⟨p, r, q, hpr, h, ?_⟩
    rw [hfull]
    ext i
    simp only [mem_insert, mem_singleton]
    tauto

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  obtain ⟨k, hk⟩ := ho
  have := hp.two_le
  omega

private lemma triple_if_lehmer {p q r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p < q) (hqr : q < r)
    (hmod : (p * q * r) % ((p - 1) * (q - 1) * (r - 1)) = 1) :
    p * q * r < 2 * ((p - 1) * (q - 1) * (r - 1)) := by
  have hp3 := odd_prime_ge_three hp hpo
  by_cases hp_eq : p = 3
  · subst p
    by_cases hq_eq : q = 5
    · subst q
      by_cases hr17 : 17 ≤ r
      · exact bound_three (a := 3) (b := 5) (c := 17)
          (by decide) (by decide) (by decide) le_rfl le_rfl hr17 (by decide)
      · interval_cases r <;> norm_num at hmod <;> norm_num at hr
    · have hq7 : 7 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
      have hr11 : 11 ≤ r := by
        by_contra! h
        interval_cases r <;> norm_num at hr <;> omega
      exact bound_three (a := 3) (b := 7) (c := 11)
        (by decide) (by decide) (by decide) le_rfl hq7 hr11 (by decide)
  · have hp5 : 5 ≤ p := by obtain ⟨k, hk⟩ := hpo; omega
    exact bound_three (a := 5) (b := 5) (c := 5)
      (by decide) (by decide) (by decide) hp5 (by omega) (by omega) (by decide)

theorem OMA.solution : OMA.R_oeis_a068494_R1_H3_R1.H1 := by
  intro n hn ho hsf hcard hmod
  let s := n.primeFactors
  have hprimeOdd {p : ℕ} (hp : p ∈ s) : p.Prime ∧ Odd p := by
    have data := Nat.mem_primeFactors.mp hp
    exact ⟨data.1, ho.of_dvd_nat data.2.1⟩
  have hprod : (∏ p ∈ s, p) = n := Nat.prod_primeFactors_of_squarefree hsf
  have htot : n.totient = ∏ p ∈ s, (p - 1) := by
    have h := Nat.totient_mul_prod_primeFactors n
    change n.totient * (∏ p ∈ s, p) = n * ∏ p ∈ s, (p - 1) at h
    rw [hprod, Nat.mul_comm n.totient n] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  have large_totient : n < 2 * n.totient → n.Prime := by
    intro h
    have hp : 0 < n.totient := by omega
    have hd : n / n.totient < 2 :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using h)
    have he := Nat.mod_add_div n n.totient
    rw [hmod] at he
    have hquot : n / n.totient = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hd) with hz | hone
      · rw [hz, Nat.mul_zero] at he
        omega
      · exact hone
    rw [hquot, Nat.mul_one] at he
    exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)
  change s.card ≤ 3 at hcard
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega)
    with hzero | hone | htwo | hthree
  · rw [card_eq_zero.mp hzero, prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := card_eq_one.mp hone
    rw [hp, prod_singleton] at hprod
    rw [← hprod]
    exact (hprimeOdd (by simp [hp])).1
  · obtain ⟨p, q, hpq, hset⟩ := card_eq_two.mp htwo
    obtain ⟨hp, hpo⟩ := hprimeOdd (p := p) (by simp [hset])
    obtain ⟨hq, hqo⟩ := hprimeOdd (p := q) (by simp [hset])
    apply large_totient
    rw [hset, prod_pair hpq] at hprod htot
    rw [htot, ← hprod]
    have hp3 := odd_prime_ge_three hp hpo
    have hq3 := odd_prime_ge_three hq hqo
    rcases lt_or_gt_of_ne hpq with h | h
    · exact bound_two hp3 (by obtain ⟨k, hk⟩ := hqo; omega)
    · rw [mul_comm p q, mul_comm (p - 1) (q - 1)]
      exact bound_two hq3 (by obtain ⟨k, hk⟩ := hpo; omega)
  · obtain ⟨p, q, r, hpq, hqr, hset⟩ := sorted_three s hthree
    obtain ⟨hp, hpo⟩ := hprimeOdd (p := p) (by simp [hset])
    obtain ⟨_, hqo⟩ := hprimeOdd (p := q) (by simp [hset])
    have hr := (hprimeOdd (p := r) (by simp [hset])).1
    have hdistinct : p ∉ ({q, r} : Finset ℕ) := by
      simp [hpq.ne, (hpq.trans hqr).ne]
    rw [hset, prod_insert hdistinct, prod_pair hqr.ne] at hprod htot
    have hn' : n = p * q * r := by simpa [mul_assoc] using hprod.symm
    have ht' : n.totient = (p - 1) * (q - 1) * (r - 1) := by simpa [mul_assoc] using htot
    rw [ht', hn'] at hmod
    exact large_totient (by rw [ht', hn']; exact triple_if_lehmer hp hr hpo hqo hpq hqr hmod)
