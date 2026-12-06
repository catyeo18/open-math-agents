import OMAReductions.R_oeis_a353008_R1

-- Step oeis-a353008.R1.H1: hypothesis H1 of reduction oeis-a353008.R1
-- Credit: @go6602
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 32 → ∃ k : ℕ, IsWitness n k

namespace OeisA353008H1

open OMA.S_oeis_a353008

private def powSmall (a m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (powSmall a m k * a) % m

private lemma powSmall_eq (a m k : ℕ) : powSmall a m k = a ^ k % m := by
  induction k with
  | zero => simp [powSmall]
  | succ k ih =>
    simp only [powSmall, ih, Nat.mod_mul_mod, pow_succ]

private def powMod16 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powMod16 fuel a (e / 16) m
      let h2 := (h * h) % m
      let h4 := (h2 * h2) % m
      let h8 := (h4 * h4) % m
      let h16 := (h8 * h8) % m
      (h16 * powSmall a m (e % 16)) % m

private def powMod (a e m : ℕ) : ℕ := powMod16 20 a e m

private lemma sq_mod_pow (a k m : ℕ) :
    ((a ^ k % m) * (a ^ k % m)) % m = a ^ (2 * k) % m := by
  rw [← Nat.mul_mod, ← pow_add, show k + k = 2 * k by omega]

private lemma powMod16_eq :
    ∀ fuel a e m : ℕ, e < 16 ^ fuel → powMod16 fuel a e m = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e m he
    have h0 : e = 0 := by simp at he; omega
    subst h0
    simp [powMod16]
  | succ fuel ih =>
    intro a e m he
    unfold powMod16
    split_ifs with h0
    · subst h0; simp
    · have hdiv : e / 16 < 16 ^ fuel := by
        rw [pow_succ] at he
        omega
      dsimp only
      rw [ih a (e / 16) m hdiv, sq_mod_pow, sq_mod_pow, sq_mod_pow, sq_mod_pow, powSmall_eq,
        ← Nat.mul_mod, ← pow_add,
        show 2 * (2 * (2 * (2 * (e / 16)))) + e % 16 = e by omega]

private lemma zmod_pow_eq_one_iff (p a e : ℕ) (hp2 : 2 ≤ p) (he : e < 16 ^ 20) :
    ((a : ZMod p) ^ e = 1) ↔ powMod a e p = 1 := by
  rw [powMod, powMod16_eq 20 a e p he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < p)]

private lemma dvd_prod_mem_of_prime {q : ℕ} (hq : q.Prime) (facs : List (ℕ × ℕ))
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (hdvd : q ∣ (facs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ facs, q = x.1 := by
  induction facs with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hpy : y.1.Prime := hprimes y List.mem_cons_self
      have hqy : q = y.1 :=
        (Nat.prime_dvd_prime_iff_eq hq hpy).mp (hq.dvd_of_dvd_pow h1)
      exact ⟨y, List.mem_cons_self, hqy⟩
    · obtain ⟨x, hx, hqx⟩ := ih (fun z hz => hprimes z (List.mem_cons_of_mem y hz)) h2
      exact ⟨x, List.mem_cons_of_mem y hx, hqx⟩

private lemma prime_of_lucas (p a : ℕ) (facs : List (ℕ × ℕ))
    (hp2 : 2 ≤ p)
    (hprod : (facs.map fun x => x.1 ^ x.2).prod = p - 1)
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (hfull : powMod a (p - 1) p = 1)
    (hsub : (facs.all fun x => powMod a ((p - 1) / x.1) p != 1) = true)
    (hbound : p ≤ 16 ^ 20 := by decide) :
    p.Prime := by
  have hlt1 : p - 1 < 16 ^ 20 := by omega
  apply lucas_primality p (a : ZMod p)
  · exact (zmod_pow_eq_one_iff p a (p - 1) hp2 hlt1).mpr hfull
  · intro q hq hqdvd
    rw [← hprod] at hqdvd
    obtain ⟨x, hx, rfl⟩ := dvd_prod_mem_of_prime hq facs hprimes hqdvd
    have hlt2 : (p - 1) / x.1 < 16 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt1
    rw [ne_eq, zmod_pow_eq_one_iff p a ((p - 1) / x.1) hp2 hlt2]
    have hne : (powMod a ((p - 1) / x.1) p != 1) = true := List.all_eq_true.mp hsub x hx
    simpa [bne_iff_ne] using hne

private lemma coprime_prod_of_lt {p : ℕ} (hp : p.Prime) (e : ℕ) (rest : List (ℕ × ℕ))
    (hprimes : ∀ x ∈ rest, x.1.Prime)
    (hlt : ∀ x ∈ rest, p < x.1) :
    Nat.Coprime (p ^ e) (rest.map fun x => x.1 ^ x.2).prod := by
  induction rest with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons]
    have hpy : y.1.Prime := hprimes y List.mem_cons_self
    have hlt_y : p < y.1 := hlt y List.mem_cons_self
    have hcop_pq : Nat.Coprime p y.1 :=
      (Nat.coprime_primes hp hpy).mpr (by omega)
    have hcop_head : Nat.Coprime (p ^ e) (y.1 ^ y.2) :=
      (hcop_pq.pow_left e).pow_right y.2
    exact hcop_head.mul_right (ih
      (fun z hz => hprimes z (List.mem_cons_of_mem y hz))
      (fun z hz => hlt z (List.mem_cons_of_mem y hz)))

private lemma card_divisors_of_facs (facs : List (ℕ × ℕ))
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (hstrict : (facs.map Prod.fst).Pairwise (· < ·)) :
    ((facs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).divisors.card =
      (facs.map fun x : ℕ × ℕ => x.2 + 1).prod := by
  induction facs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons]
    have hpy : y.1.Prime := hprimes y List.mem_cons_self
    simp only [List.map_cons, List.pairwise_cons] at hstrict
    have hlt : ∀ z ∈ ys, y.1 < z.1 := by
      intro z hz
      exact hstrict.1 z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)
    have hcop := coprime_prod_of_lt hpy y.2 ys
      (fun z hz => hprimes z (List.mem_cons_of_mem y hz)) hlt
    rw [← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_zero_apply_prime_pow hpy,
      ArithmeticFunction.sigma_zero_apply,
      ih (fun z hz => hprimes z (List.mem_cons_of_mem y hz)) hstrict.2]

private lemma witness_of_facs (n k : ℕ) (facs : List (ℕ × ℕ))
    (hk : 0 < k)
    (hprod : (facs.map fun x : ℕ × ℕ => x.1 ^ x.2).prod = k ^ 2 + 1)
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (hstrict : (facs.map Prod.fst).Pairwise (· < ·))
    (hcard : (facs.map fun x : ℕ × ℕ => x.2 + 1).prod = 2 * n) :
    IsWitness n k := by
  refine ⟨hk, ?_⟩
  rw [← hprod, card_divisors_of_facs facs hprimes hstrict, hcard]

private lemma p_2137 : Nat.Prime 2137 := by
  apply prime_of_lucas 2137 10 [(2, 3), (3, 1), (89, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_2213 : Nat.Prime 2213 := by
  apply prime_of_lucas 2213 2 [(2, 2), (7, 1), (79, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_3253 : Nat.Prime 3253 := by
  apply prime_of_lucas 3253 2 [(2, 2), (3, 1), (271, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_4513 : Nat.Prime 4513 := by
  apply prime_of_lucas 4513 7 [(2, 5), (3, 1), (47, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_4583 : Nat.Prime 4583 := by
  apply prime_of_lucas 4583 5 [(2, 1), (29, 1), (79, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_5521 : Nat.Prime 5521 := by
  apply prime_of_lucas 5521 11 [(2, 4), (3, 1), (5, 1), (23, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_6781 : Nat.Prime 6781 := by
  apply prime_of_lucas 6781 2 [(2, 2), (3, 1), (5, 1), (113, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_8219 : Nat.Prime 8219 := by
  apply prime_of_lucas 8219 2 [(2, 1), (7, 1), (587, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_11317 : Nat.Prime 11317 := by
  apply prime_of_lucas 11317 2 [(2, 2), (3, 1), (23, 1), (41, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_12841 : Nat.Prime 12841 := by
  apply prime_of_lucas 12841 21 [(2, 3), (3, 1), (5, 1), (107, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_14939 : Nat.Prime 14939 := by
  apply prime_of_lucas 14939 2 [(2, 1), (7, 1), (11, 1), (97, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_24683 : Nat.Prime 24683 := by
  apply prime_of_lucas 24683 2 [(2, 1), (7, 1), (41, 1), (43, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_34499 : Nat.Prime 34499 := by
  apply prime_of_lucas 34499 2 [(2, 1), (47, 1), (367, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_43517 : Nat.Prime 43517 := by
  apply prime_of_lucas 43517 2 [(2, 2), (11, 1), (23, 1), (43, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_870341 : Nat.Prime 870341 := by
  apply prime_of_lucas 870341 2 [(2, 2), (5, 1), (43517, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_43517
  · rfl
  · rfl

private lemma p_1161343 : Nat.Prime 1161343 := by
  apply prime_of_lucas 1161343 3 [(2, 1), (3, 2), (7, 1), (13, 1), (709, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_1309207 : Nat.Prime 1309207 := by
  apply prime_of_lucas 1309207 3 [(2, 1), (3, 1), (23, 1), (53, 1), (179, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_9182077 : Nat.Prime 9182077 := by
  apply prime_of_lucas 9182077 6 [(2, 2), (3, 1), (31, 1), (24683, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact p_24683
  · rfl
  · rfl

private lemma p_25904621 : Nat.Prime 25904621 := by
  apply prime_of_lucas 25904621 2 [(2, 2), (5, 1), (7, 1), (41, 1), (4513, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact p_4513
  · rfl
  · rfl

private lemma p_27872233 : Nat.Prime 27872233 := by
  apply prime_of_lucas 27872233 5 [(2, 3), (3, 1), (1161343, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_1161343
  · rfl
  · rfl

private lemma p_167233399 : Nat.Prime 167233399 := by
  apply prime_of_lucas 167233399 11 [(2, 1), (3, 1), (27872233, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_27872233
  · rfl
  · rfl

private lemma p_361644277 : Nat.Prime 361644277 := by
  apply prime_of_lucas 361644277 2 [(2, 2), (3, 1), (7, 1), (43, 1), (59, 1), (1697, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rfl
  · rfl

private lemma p_3685718093 : Nat.Prime 3685718093 := by
  apply prime_of_lucas 3685718093 2 [(2, 2), (7, 1), (31, 1), (1987, 1), (2137, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact p_2137
  · rfl
  · rfl

private lemma p_4013601577 : Nat.Prime 4013601577 := by
  apply prime_of_lucas 4013601577 7 [(2, 3), (3, 1), (167233399, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_167233399
  · rfl
  · rfl

private lemma p_13751767793 : Nat.Prime 13751767793 := by
  apply prime_of_lucas 13751767793 3 [(2, 4), (7, 1), (8219, 1), (14939, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_8219
    · exact p_14939
  · rfl
  · rfl

private lemma p_19492072997 : Nat.Prime 19492072997 := by
  apply prime_of_lucas 19492072997 2 [(2, 2), (11, 1), (12841, 1), (34499, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_12841
    · exact p_34499
  · rfl
  · rfl

private lemma p_33055551181 : Nat.Prime 33055551181 := by
  apply prime_of_lucas 33055551181 6 [(2, 2), (3, 2), (5, 1), (211, 1), (870341, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact p_870341
  · rfl
  · rfl

private lemma p_64217625233 : Nat.Prime 64217625233 := by
  apply prime_of_lucas 64217625233 3 [(2, 4), (4013601577, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact p_4013601577
  · rfl
  · rfl

private lemma p_426984770981 : Nat.Prime 426984770981 := by
  apply prime_of_lucas 426984770981 2 [(2, 2), (5, 1), (23, 1), (709, 1), (1309207, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact p_1309207
  · rfl
  · rfl

private lemma p_10642671856363 : Nat.Prime 10642671856363 := by
  apply prime_of_lucas 10642671856363 2 [(2, 1), (3, 1), (7, 1), (13, 1), (19492072997, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact p_19492072997
  · rfl
  · rfl

set_option maxRecDepth 4000 in
private lemma p_265604097963689 : Nat.Prime 265604097963689 := by
  apply prime_of_lucas 265604097963689 3 [(2, 3), (11, 1), (47, 1), (64217625233, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact p_64217625233
  · rfl
  · rfl

set_option maxRecDepth 4000 in
private lemma p_90845846965914569 : Nat.Prime 90845846965914569 := by
  apply prime_of_lucas 90845846965914569 3 [(2, 3), (11, 1), (97, 1), (10642671856363, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact p_10642671856363
  · rfl
  · rfl

set_option maxRecDepth 4000 in
private lemma p_191126551339456157 : Nat.Prime 191126551339456157 := by
  apply prime_of_lucas 191126551339456157 2 [(2, 2), (127, 1), (227, 1), (4583, 1), (361644277, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact p_4583
    · exact p_361644277
  · rfl
  · rfl

set_option maxRecDepth 4000 in
private lemma p_6416623862896477837609 : Nat.Prime 6416623862896477837609 := by
  apply prime_of_lucas 6416623862896477837609 11 [(2, 3), (3, 4), (109, 1), (90845846965914569, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact p_90845846965914569
  · rfl
  · rfl

set_option maxRecDepth 4000 in
private lemma p_25922377757073309993713 : Nat.Prime 25922377757073309993713 := by
  apply prime_of_lucas 25922377757073309993713 3 [(2, 4), (7, 2), (11, 1), (11317, 1), (265604097963689, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact p_11317
    · exact p_265604097963689
  · rfl
  · rfl

private lemma w_1 : IsWitness 1 1 := by
  apply witness_of_facs 1 1 [(2, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl; norm_num
  · decide
  · norm_num

private lemma w_2 : IsWitness 2 3 := by
  apply witness_of_facs 2 3 [(2, 1), (5, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_3 : IsWitness 3 7 := by
  apply witness_of_facs 3 7 [(2, 1), (5, 2)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_4 : IsWitness 4 13 := by
  apply witness_of_facs 4 13 [(2, 1), (5, 1), (17, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_5 : IsWitness 5 182 := by
  apply witness_of_facs 5 182 [(5, 4), (53, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_6 : IsWitness 6 43 := by
  apply witness_of_facs 6 43 [(2, 1), (5, 2), (37, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_7 : IsWitness 7 1068 := by
  apply witness_of_facs 7 1068 [(5, 6), (73, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_8 : IsWitness 8 47 := by
  apply witness_of_facs 8 47 [(2, 1), (5, 1), (13, 1), (17, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_9 : IsWitness 9 268 := by
  apply witness_of_facs 9 268 [(5, 2), (13, 2), (17, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_10 : IsWitness 10 443 := by
  apply witness_of_facs 10 443 [(2, 1), (5, 4), (157, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_11 : IsWitness 11 15905182 := by
  apply witness_of_facs 11 15905182 [(5, 10), (25904621, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact p_25904621
  · decide
  · norm_num

private lemma w_12 : IsWitness 12 157 := by
  apply witness_of_facs 12 157 [(2, 1), (5, 2), (17, 1), (29, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_13 : IsWitness 13 1832311432 := by
  apply witness_of_facs 13 1832311432 [(5, 12), (13751767793, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact p_13751767793
  · decide
  · norm_num

private lemma w_14 : IsWitness 14 14557 := by
  apply witness_of_facs 14 14557 [(2, 1), (5, 6), (6781, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_6781
  · decide
  · norm_num

private lemma w_15 : IsWitness 15 16432 := by
  apply witness_of_facs 15 16432 [(5, 4), (41, 2), (257, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_16 : IsWitness 16 307 := by
  apply witness_of_facs 16 307 [(2, 1), (5, 3), (13, 1), (29, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_17 : IsWitness 17 255250280182 := by
  apply witness_of_facs 17 255250280182 [(5, 16), (426984770981, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact p_426984770981
  · decide
  · norm_num

private lemma w_18 : IsWitness 18 1407 := by
  apply witness_of_facs 18 1407 [(2, 1), (5, 2), (17, 2), (137, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_19 : IsWitness 19 355101282318 := by
  apply witness_of_facs 19 355101282318 [(5, 18), (33055551181, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact p_33055551181
  · decide
  · norm_num

private lemma w_20 : IsWitness 20 3307 := by
  apply witness_of_facs 20 3307 [(2, 1), (5, 4), (13, 1), (673, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_21 : IsWitness 21 92682 := by
  apply witness_of_facs 21 92682 [(5, 6), (13, 2), (3253, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_3253
  · decide
  · norm_num

private lemma w_22 : IsWitness 22 13391693 := by
  apply witness_of_facs 22 13391693 [(2, 1), (5, 10), (9182077, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_9182077
  · decide
  · norm_num

private lemma w_23 : IsWitness 23 21346690797155182 := by
  apply witness_of_facs 23 21346690797155182 [(5, 22), (191126551339456157, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact p_191126551339456157
  · decide
  · norm_num

private lemma w_24 : IsWitness 24 993 := by
  apply witness_of_facs 24 993 [(2, 1), (5, 2), (13, 1), (37, 1), (41, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_25 : IsWitness 25 313932 := by
  apply witness_of_facs 25 313932 [(5, 4), (13, 4), (5521, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_5521
  · decide
  · norm_num

private lemma w_26 : IsWitness 26 1341516693 := by
  apply witness_of_facs 26 1341516693 [(2, 1), (5, 12), (3685718093, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p_3685718093
  · decide
  · norm_num

private lemma w_27 : IsWitness 27 51982 := by
  apply witness_of_facs 27 51982 [(5, 2), (13, 2), (17, 2), (2213, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact p_2213
  · decide
  · norm_num

private lemma w_28 : IsWitness 28 16693 := by
  apply witness_of_facs 28 16693 [(2, 1), (5, 6), (37, 1), (241, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_29 : IsWitness 29 982692130687379186432 := by
  apply witness_of_facs 29 982692130687379186432 [(5, 28), (25922377757073309993713, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact p_25922377757073309993713
  · decide
  · norm_num

private lemma w_30 : IsWitness 30 2943 := by
  apply witness_of_facs 30 2943 [(2, 1), (5, 4), (13, 2), (41, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

private lemma w_31 : IsWitness 31 2444574943897581751068 := by
  apply witness_of_facs 31 2444574943897581751068 [(5, 30), (6416623862896477837609, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact p_6416623862896477837609
  · decide
  · norm_num

private lemma w_32 : IsWitness 32 2163 := by
  apply witness_of_facs 32 2163 [(2, 1), (5, 1), (13, 1), (17, 1), (29, 1), (73, 1)] (by decide) (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide
  · norm_num

end OeisA353008H1

theorem OMA.solution : OMA.R_oeis_a353008_R1.H1 := by
  intro n h1 h32
  interval_cases n
  · exact ⟨1, OeisA353008H1.w_1⟩
  · exact ⟨3, OeisA353008H1.w_2⟩
  · exact ⟨7, OeisA353008H1.w_3⟩
  · exact ⟨13, OeisA353008H1.w_4⟩
  · exact ⟨182, OeisA353008H1.w_5⟩
  · exact ⟨43, OeisA353008H1.w_6⟩
  · exact ⟨1068, OeisA353008H1.w_7⟩
  · exact ⟨47, OeisA353008H1.w_8⟩
  · exact ⟨268, OeisA353008H1.w_9⟩
  · exact ⟨443, OeisA353008H1.w_10⟩
  · exact ⟨15905182, OeisA353008H1.w_11⟩
  · exact ⟨157, OeisA353008H1.w_12⟩
  · exact ⟨1832311432, OeisA353008H1.w_13⟩
  · exact ⟨14557, OeisA353008H1.w_14⟩
  · exact ⟨16432, OeisA353008H1.w_15⟩
  · exact ⟨307, OeisA353008H1.w_16⟩
  · exact ⟨255250280182, OeisA353008H1.w_17⟩
  · exact ⟨1407, OeisA353008H1.w_18⟩
  · exact ⟨355101282318, OeisA353008H1.w_19⟩
  · exact ⟨3307, OeisA353008H1.w_20⟩
  · exact ⟨92682, OeisA353008H1.w_21⟩
  · exact ⟨13391693, OeisA353008H1.w_22⟩
  · exact ⟨21346690797155182, OeisA353008H1.w_23⟩
  · exact ⟨993, OeisA353008H1.w_24⟩
  · exact ⟨313932, OeisA353008H1.w_25⟩
  · exact ⟨1341516693, OeisA353008H1.w_26⟩
  · exact ⟨51982, OeisA353008H1.w_27⟩
  · exact ⟨16693, OeisA353008H1.w_28⟩
  · exact ⟨982692130687379186432, OeisA353008H1.w_29⟩
  · exact ⟨2943, OeisA353008H1.w_30⟩
  · exact ⟨2444574943897581751068, OeisA353008H1.w_31⟩
  · exact ⟨2163, OeisA353008H1.w_32⟩
