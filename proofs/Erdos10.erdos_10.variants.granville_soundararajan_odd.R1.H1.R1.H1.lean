import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1

/-!
# A finite case of the Granville–Soundararajan conjecture

Every odd natural number from 3 through 16,777,217 is a prime plus at most two
powers of two. This is the finite hypothesis of the reduction proposed in
lefttosolve2/open-math-agents PR 134690. Adding one power gives the three-power
conclusion on each translate of this range by a power of two.

Each block covers 65,536 odd targets. In a mask with origin `base`, bit `j`
stands for the integer `base + j`. The sieve removes composite candidates.
Two rounds of bit shifts encode adding up to two powers. Explicit prime
witnesses cover the 24 inputs that require a larger shift in this search.
The block calculations use Lean's kernel.
-/

namespace OMA.OddTwoPowerBound

/-- The multiset representation used in the pinned Erdős 10 statement. -/
abbrev primeWithPowers (k : ℕ) : Set ℕ :=
  { p + (pows.map (2 ^ ·)).sum | (p : ℕ) (pows : Multiset ℕ) (_ : p.Prime)
    (_ : pows.card ≤ k)}

def block : Nat := 131072
def width : Nat := 2 * block + 2
def origin (k : Nat) := (k-1)*block

/-- Bits at `d * t` for `0 ≤ t < 2 ^ k`. -/
def progression (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let m := progression d k
    m ||| (m <<< (d <<< k))

/-- Divisibility mask aligned to the current block. -/
def multiples (base d : Nat) :=
  progression d (((width/d)+2).log2+1) >>> (base % d)

/-- Delete multiples of `d` while retaining `d` itself. -/
def strike (base d bits : Nat) :=
  let removed := bits &&& multiples base d
  let keep := if base ≤ d then 1 <<< (d-base) else 0
  (bits ^^^ removed) ||| (bits &&& keep)

/-- Possible least prime divisors through the square root of the bound. -/
def filteredDivisors := (List.range 4097).filter fun d => 2 ≤ d &&
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61].all (fun q => d == q || d%q != 0)

/-- Stored explicitly for fast kernel evaluation. The list is checked in `divisors_eq`. -/
def divisors : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
  1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
  1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
  1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
  1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
  1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
  2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113,
  2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
  2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477,
  2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647,
  2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
  2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
  2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001,
  3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163,
  3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299,
  3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407,
  3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539,
  3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659,
  3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793,
  3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919,
  3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051,
  4057, 4073, 4079, 4091, 4093]
def primeMask (base : Nat) := divisors.foldl (fun m d => strike base d m) (((1 <<< width)-1) <<< 2)

/-- Keep each input and all of its translates by one of the tested powers of two. -/
def spread (m : Nat) := (List.range 17).foldl (fun r a => r ||| (m <<< (1 <<< a))) m
def need (k : Nat) := progression 2 16 <<< (k*block+3-origin k)

/-- Inputs whose witnesses are supplied individually. -/
def escapees : List Nat := [
  5434305, 6893415, 6980115, 7667355, 8080185, 8106195, 8393835, 8472825, 8654955, 10086015,
  10495935, 10610775, 10683285, 10970565, 11111385, 11888865, 12701805, 12977115, 13517295,
  14046105, 14049735, 14870325, 15561375, 16450815]
def patches (base : Nat) :=
  escapees.foldl (fun m n =>
    if base ≤ n ∧ n < base + width then m ||| (1 <<< (n-base)) else m) 0
def cover (k : Nat) := spread (spread (primeMask (origin k))) ||| patches (origin k)
def check (k : Nat) := need k &&& cover k == need k

theorem progression_hits (d k t : Nat) (ht : t < 2 ^ k) :
    (progression d k).testBit (d*t) = true := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this, progression]
  | succ k ih =>
    simp only [progression, Nat.testBit_or, Bool.or_eq_true]
    by_cases small : t < 2 ^ k
    · exact Or.inl (ih t small)
    · apply Or.inr
      have low : 2^k ≤ t := by omega
      have rest : t - 2^k < 2^k := by
        rw [Nat.pow_succ] at ht
        omega
      have step : d <<< k = d * 2^k := Nat.shiftLeft_eq d k
      have le := Nat.mul_le_mul_left d low
      rw [Nat.testBit_shiftLeft, step, decide_eq_true le, Bool.true_and,
        ← Nat.mul_sub, ih _ rest]

theorem multiples_hits {base d j : Nat} (hd : 0 < d) (hj : j < width)
    (divides : d ∣ base+j) : (multiples base d).testBit j = true := by
  let z := base%d+j
  have dz : d ∣ z := Nat.dvd_of_mod_eq_zero (by
    dsimp [z]
    rw [Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd divides])
  have le : z ≤ width+d := by
    have := Nat.mod_lt base hd
    dsimp [z]
    omega
  have bound := Nat.div_le_div_right (c := d) le
  rw [Nat.add_div_right _ hd] at bound
  have large := Nat.lt_log2_self (n := width/d+2)
  have hits := progression_hits d ((width/d+2).log2+1) (z/d) (by omega)
  rw [Nat.mul_div_cancel_left' dz] at hits
  simpa only [multiples, Nat.testBit_shiftRight] using hits

theorem strike_sound {base d j bits : Nat} (hd : 0 < d) (hj : j < width)
    (h : (strike base d bits).testBit j = true) :
    bits.testBit j = true ∧ (d ∣ base+j → base+j = d) := by
  simp only [strike, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and] at h
  cases hb : bits.testBit j with
  | false => simp [hb] at h
  | true =>
    refine ⟨rfl, ?_⟩
    intro divides
    have hm := multiples_hits hd hj divides
    simp only [hb, hm, Bool.true_and, Bool.xor_self, Bool.false_or] at h
    split at h
    · have hbit : (2^(d-base)).testBit j = true := by
        simpa [Nat.shiftLeft_eq] using h
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
      omega
    · simp at h

theorem survivors {base j : Nat} (hj : j < width) (ds : List Nat)
    (pos : ∀ d ∈ ds, 0 < d) (bits : Nat)
    (h : (ds.foldl (fun m d => strike base d m) bits).testBit j = true) :
    bits.testBit j = true ∧ ∀ d ∈ ds, d ∣ base+j → base+j = d := by
  induction ds generalizing bits with
  | nil => simpa using h
  | cons d ds ih =>
    obtain ⟨first, rest⟩ := ih (fun q hq => pos q (by simp [hq])) _ h
    obtain ⟨original, atD⟩ := strike_sound (pos d (by simp)) hj first
    refine ⟨original, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | later
    · exact atD
    · exact rest q later

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem divisors_eq : divisors = filteredDivisors := by decide +kernel

theorem prime_in_divisors {p : ℕ} (hp : p.Prime) (hb : p ≤ 4096) : p ∈ divisors := by
  rw [divisors_eq, filteredDivisors, List.mem_filter]
  refine ⟨List.mem_range.mpr (by omega), Bool.and_eq_true_iff.mpr ⟨decide_eq_true hp.two_le, ?_⟩⟩
  apply List.all_eq_true.mpr
  intro q hq
  have lowerBound : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).all
      (fun r => decide (2 ≤ r)) = true := by decide
  have hq2 := of_decide_eq_true (List.all_eq_true.mp lowerBound q hq)
  by_cases eq : p = q
  · simp [eq]
  · have nz : p % q ≠ 0 := fun h =>
      eq ((Nat.dvd_prime_two_le hp hq2).mp (Nat.dvd_of_mod_eq_zero h)).symm
    simp [nz]

theorem prime_of_bit {base j : ℕ} (hj : j < width) (hb : base+j ≤ 16777217)
    (h : (primeMask base).testBit j = true) : (base+j).Prime := by
  have pos : ∀ d ∈ divisors, 0 < d := by
    intro d hd
    rw [divisors_eq, filteredDivisors, List.mem_filter] at hd
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp hd.2).1
    omega
  obtain ⟨original, factors⟩ := survivors hj divisors pos _ h
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at original
  have lower : 2 ≤ base+j := by omega
  by_contra hn
  let d := (base+j).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have square := Nat.minFac_sq_le_self (by omega : 0 < base+j) hn
  have small : d ≤ 4096 := by
    by_contra large
    have high := Nat.pow_le_pow_left (by omega : 4097 ≤ d) 2
    change d ^ 2 ≤ base+j at square
    omega
  have eq := factors d (prime_in_divisors hd small) (Nat.minFac_dvd _)
  exact hn (eq.symm ▸ hd)

def sound (base mask k : ℕ) : Prop :=
  ∀ j, j < width → base+j ≤ 16777217 → mask.testBit j = true →
    base+j ∈ primeWithPowers k

theorem primeMask_sound (base : ℕ) : sound base (primeMask base) 0 := by
  intro j hj hb h
  exact ⟨base+j, 0, prime_of_bit hj hb h, by simp, by simp⟩

theorem weaken {n k : ℕ} (h : n ∈ primeWithPowers k) :
    n ∈ primeWithPowers (k+1) := by
  obtain ⟨p, s, hp, hs, rfl⟩ := h
  exact ⟨p, s, hp, by omega, rfl⟩

theorem spread_sound {base mask k : ℕ} (h : sound base mask k) :
    sound base (spread mask) (k+1) := by
  have go (xs : List ℕ) (acc : ℕ) (ha : sound base acc (k+1)) :
      sound base (xs.foldl (fun r a => r ||| (mask <<< (1 <<< a))) acc) (k+1) := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons a xs ih =>
      apply ih
      intro j hj hb bit
      rw [Nat.testBit_or, Bool.or_eq_true] at bit
      rcases bit with old | shifted
      · exact ha j hj hb old
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          Nat.shiftLeft_eq, Nat.one_mul] at shifted
        obtain ⟨le, remaining⟩ := shifted
        have less := Nat.sub_le j (2^a)
        obtain ⟨p,s,hp,hs,eq⟩ := h (j-2^a) (Nat.lt_of_le_of_lt less hj)
          (Nat.le_trans (Nat.add_le_add_left less base) hb) remaining
        refine ⟨p, a ::ₘ s, hp, ?_, ?_⟩
        · simpa using Nat.add_le_add_right hs 1
        · simp only [Multiset.map_cons, Multiset.sum_cons]
          omega
  exact go _ _ (fun j hj hb bit => weaken (h j hj hb bit))

theorem escapees_sound {n : ℕ} (h : n ∈ escapees) : n ∈ primeWithPowers 2 := by
  simp only [escapees, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3337121, {5, 21}, by norm_num, by decide, by decide⟩
  · exact ⟨6631271, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨4882963, {21}, by norm_num, by decide, by decide⟩
  · exact ⟨7143067, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨7555897, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨7844047, {2, 18}, by norm_num, by decide, by decide⟩
  · exact ⟨8131691, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨8210681, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨8523881, {1, 17}, by norm_num, by decide, by decide⟩
  · exact ⟨1697407, {23}, by norm_num, by decide, by decide⟩
  · exact ⟨2107327, {23}, by norm_num, by decide, by decide⟩
  · exact ⟨10086487, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨10421141, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨10446277, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨10587097, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨11626721, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨10604653, {21}, by norm_num, by decide, by decide⟩
  · exact ⟨12714967, {2, 18}, by norm_num, by decide, by decide⟩
  · exact ⟨12993007, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨11948953, {21}, by norm_num, by decide, by decide⟩
  · exact ⟨13001159, {20}, by norm_num, by decide, by decide⟩
  · exact ⟨14346029, {3, 19}, by norm_num, by decide, by decide⟩
  · exact ⟨11367071, {22}, by norm_num, by decide, by decide⟩
  · exact ⟨14353663, {21}, by norm_num, by decide, by decide⟩

theorem patches_sound (base : ℕ) : sound base (patches base) 2 := by
  have go (xs : List ℕ) (known : ∀ n ∈ xs, n ∈ primeWithPowers 2)
      (acc : ℕ) (ha : sound base acc 2) :
      sound base (xs.foldl (fun m n => if base ≤ n ∧ n < base+width then
        m ||| (1 <<< (n-base)) else m) acc) 2 := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons n xs ih =>
      apply ih (fun q hq => known q (by simp [hq]))
      dsimp only
      split
      · intro j hj hb bit
        rw [Nat.testBit_or, Bool.or_eq_true] at bit
        rcases bit with old | singleton
        · exact ha j hj hb old
        · have eq : (2^(n-base)).testBit j = true := by
            simpa [Nat.shiftLeft_eq] using singleton
          rw [Nat.testBit_two_pow, decide_eq_true_eq] at eq
          have : base+j=n := by omega
          exact this ▸ known n (by simp)
      · exact ha
  exact go escapees (fun _ hn => escapees_sound hn) 0 (by
    intro j _ _ h
    simp at h)

theorem covered_sound {k j : ℕ} (hj : j < width) (hb : origin k+j ≤ 16777217)
    (h : (cover k).testBit j = true) : origin k+j ∈ primeWithPowers 2 := by
  rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or ..) ▸ h) with hs | he
  · exact spread_sound (spread_sound (primeMask_sound _)) j hj hb hs
  · exact patches_sound _ j hj hb he

theorem finite_two_of_blocks (checks : ∀ k < 128, check k = true) :
    ∀ n : ℕ, Odd n → 1 < n → n ≤ 16777217 → n ∈ primeWithPowers 2 := by
  intro n ⟨v,hv⟩ low high
  let k := (n-3) / 131072
  let t := (n-3) % 131072 / 2
  have hk : k < 128 := by dsimp [k]; omega
  have ht : t < 2 ^ 16 := by dsimp [t]; omega
  have pos : origin k ≤ n := by
    dsimp [origin, block, k]
    omega
  have jbound : n-origin k < width := by
    dsimp [origin, block, k, width]
    omega
  have decomp : n-origin k = k*block+3-origin k + 2*t := by
    dsimp [block, k, t, origin]
    omega
  have hit : (need k).testBit (n-origin k) = true := by
    rw [need, Nat.testBit_shiftLeft, decomp]
    simp [progression_hits 2 16 t ht]
  have equal := congrArg (fun m : ℕ => m.testBit (n-origin k)) (beq_iff_eq.mp (checks k hk))
  simp only [Nat.testBit_and, hit, Bool.true_and] at equal
  have rep := covered_sound (k := k) jbound (by omega) equal
  simpa only [Nat.add_sub_of_le pos] using rep

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem all_blocks (k : Nat) (hk : k < 128) : check k = true := by
  iterate 128
    cases k
    · decide +kernel
    rename_i k
  omega

theorem finite_two : ∀ n : ℕ, Odd n → 1 < n → n ≤ 16777217 → n ∈ primeWithPowers 2 :=
  finite_two_of_blocks all_blocks

theorem shifted_three {n : ℕ} (a : ℕ) (ho : Odd n) (hl : 1 < n) (hu : n ≤ 16777217) :
    n + 2 ^ a ∈ primeWithPowers 3 := by
  obtain ⟨p, s, hp, hs, rfl⟩ := finite_two n ho hl hu
  refine ⟨p, a ::ₘ s, hp, ?_, ?_⟩
  · simpa using Nat.add_le_add_right hs 1
  · simp only [Multiset.map_cons, Multiset.sum_cons]
    omega

end OMA.OddTwoPowerBound

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1.H1 :=
  OMA.OddTwoPowerBound.finite_two
