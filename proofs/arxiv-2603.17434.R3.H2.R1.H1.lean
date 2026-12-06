import OMAReductions.R_arxiv_2603_17434_R3_H2_R1
import Mathlib

-- Step arxiv-2603.17434.R3.H2.R1.H1: hypothesis H1 of reduction arxiv-2603.17434.R3.H2.R1

/-!
Composite prime powers `n = p ^ k`, `k ≥ 2`. Every `a ∈ A(n)` has `p ^ k ∣ (a - 1)(a + 1)`.
For odd `p` the factors `a - 1`, `a + 1` cannot both be divisible by `p`, so `n ∣ a - 1` or
`n ∣ a + 1`, giving `a ∈ {1, n - 1}`. For `p = 2` write `a = 2b + 1` and `m = 2 ^ (k - 1)`:
`2 ^ (k - 2) ∣ b (b + 1)` with one factor odd, so `m ∣ a - 1` or `m ∣ a + 1`, giving
`a ∈ {1, m + 1, m - 1, 2m - 1}`. Finally `a = m + 1` divides `n ^ 2 - 1 = 4 m ^ 2 - 1 =
(m + 1)(4m - 4) + 3`, so `m + 1 ∣ 3` and `a = 3 = n - 1`. In all cases `A(n) ⊆ {1, m - 1, n - 1}`
(with `m = 1` for odd `p`), which has at most three elements.
-/

namespace O10Arx2603

lemma sq_sub (a : ℕ) (ha : 1 ≤ a) : a ^ 2 - 1 = (a - 1) * (a + 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

lemma odd_case (p k a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (h : p ^ k ∣ (a - 1) * (a + 1)) : p ^ k ∣ a - 1 ∨ p ^ k ∣ a + 1 := by
  by_cases hpa : p ∣ a + 1
  · right
    have hn : ¬ p ∣ a - 1 := by
      intro h'
      have h2 : p ∣ (a + 1) - (a - 1) := Nat.dvd_sub hpa h'
      rw [show a + 1 - (a - 1) = 2 by omega] at h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    exact (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)).dvd_of_dvd_mul_left h
  · left
    exact (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)).dvd_of_dvd_mul_right h

lemma two_case (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) (h : 2 ^ k ∣ (a - 1) * (a + 1)) :
    2 ^ (k - 1) ∣ a - 1 ∨ 2 ^ (k - 1) ∣ a + 1 := by
  have h2 : 2 ∣ (a - 1) * (a + 1) := (dvd_pow_self 2 (by omega)).trans h
  have hodd : a % 2 = 1 := by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h3 | h3 <;> omega
  obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
  have e1 : 2 * b + 1 - 1 = 2 * b := by omega
  have e2 : 2 * b + 1 + 1 = 2 * (b + 1) := by ring
  rw [e1, e2] at h ⊢
  have hk' : 2 ^ k = 2 ^ (k - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show k - 2 + 2 = k by omega]
  have h4 : 2 ^ (k - 2) * 4 ∣ (b * (b + 1)) * 4 := by
    rw [← hk', show b * (b + 1) * 4 = 2 * b * (2 * (b + 1)) by ring]; exact h
  have h5 : 2 ^ (k - 2) ∣ b * (b + 1) := Nat.dvd_of_mul_dvd_mul_right (by norm_num) h4
  have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  rw [hk1]
  rcases Nat.even_or_odd b with hb | hb
  · -- b + 1 odd
    have hc : Nat.Coprime (2 ^ (k - 2)) (b + 1) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by rcases hb with ⟨c, hc⟩; omega))
    left
    exact Nat.mul_dvd_mul_left 2 (hc.dvd_of_dvd_mul_right h5)
  · have hc : Nat.Coprime (2 ^ (k - 2)) b :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by rcases hb with ⟨c, hc⟩; omega))
    right
    exact Nat.mul_dvd_mul_left 2 (hc.dvd_of_dvd_mul_left h5)

lemma e4 (m : ℕ) (hm : 1 ≤ m) : (2 * m) ^ 2 - 1 = (m + 1) * (4 * m - 4) + 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [show 4 * (t + 1) - 4 = 4 * t by omega]
  apply Nat.sub_eq_of_eq_add
  ring

end O10Arx2603

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3_H2_R1.H1 := by
  unfold OMA.R_arxiv_2603_17434_R3_H2_R1.H1
  intro n hn hnp hpp
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  have hk2 : 2 ≤ k := by
    by_contra hc
    have : k = 1 := by omega
    subst this
    exact hnp (by simpa using hp)
  by_cases hp2 : p = 2
  · subst hp2
    set m := 2 ^ (k - 1) with hm
    have hn2 : 2 ^ k = 2 * m := by rw [hm, ← pow_succ', show k - 1 + 1 = k by omega]
    have hm2 : 2 ≤ m := by
      rw [hm]; calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsub : OMA.S_arxiv_2603_17434.setA (2 ^ k) ⊆ {1, m - 1, 2 * m - 1} := by
      intro a ha
      simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
      obtain ⟨⟨ha1, han⟩, hd1, hd2⟩ := ha
      rw [O10Arx2603.sq_sub a ha1] at hd1
      rw [hn2] at han hd2
      have hc := O10Arx2603.two_case k a hk2 ha1 hd1
      rw [← hm] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hc2 : c < 2 := by
          by_contra h; push Not at h
          have : m * 2 ≤ m * c := Nat.mul_le_mul_left m h
          omega
        interval_cases c
        · omega
        · -- a = m + 1
          have ha' : a = m + 1 := by omega
          rw [ha'] at hd2
          have h3 : m + 1 ∣ 3 := by
            have e := O10Arx2603.e4 m (by omega)
            rw [e] at hd2
            exact (Nat.dvd_add_right (Dvd.intro _ rfl)).mp hd2
          have := Nat.le_of_dvd (by norm_num) h3
          omega
      · have hc2 : c ≤ 2 := by
          by_contra h; push Not at h
          have : m * 3 ≤ m * c := Nat.mul_le_mul_left m h
          omega
        interval_cases c <;> omega
    calc (OMA.S_arxiv_2603_17434.setA (2 ^ k)).card ≤ ({1, m - 1, 2 * m - 1} : Finset ℕ).card :=
          Finset.card_le_card hsub
      _ ≤ 3 := Finset.card_le_three
  · have hsub : OMA.S_arxiv_2603_17434.setA (p ^ k) ⊆ {1, p ^ k - 1} := by
      intro a ha
      simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
      obtain ⟨⟨ha1, han⟩, hd1, _⟩ := ha
      rw [O10Arx2603.sq_sub a ha1] at hd1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases O10Arx2603.odd_case p k a hp hp2 ha1 hd1 with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hc0 : c = 0 := by
          by_contra h
          have : p ^ k * 1 ≤ p ^ k * c := Nat.mul_le_mul_left _ (by omega)
          omega
        subst hc0; omega
      · have hc1 : c ≤ 1 := by
          by_contra h; push Not at h
          have : p ^ k * 2 ≤ p ^ k * c := Nat.mul_le_mul_left _ h
          omega
        interval_cases c <;> omega
    calc (OMA.S_arxiv_2603_17434.setA (p ^ k)).card ≤ ({1, p ^ k - 1} : Finset ℕ).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
      _ ≤ 3 := by norm_num
