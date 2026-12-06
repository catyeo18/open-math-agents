import OMAReductions.R_oeis_a133154_R1

-- Step oeis-a133154.R1.H1: hypothesis H1 of reduction oeis-a133154.R1
-- Credit: @YevhenDiachenko0
-- Kernel check: a table gives m for each prime 7 <= p <= 2000 (0 elsewhere, with a found
-- divisor); for each row the powers m^j mod p, j = 1..2p, are carried incrementally.
-- The table chunks are checked one after another inside a single proof (all_ok).

namespace OMA.F1A133154

open OMA.S_oeis_a133154

/-- Checks `j = j0 + 1, …, j0 + f`, carrying `pw = m ^ j % p`: either `j = p - 1` or
`m ^ j + j` is not divisible by `p`. -/
def chkJ (p m f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih j pw => ((j + 1).beq (p - 1) || !((pw * m % p + (j + 1)) % p).beq 0) &&
      ih (j + 1) (pw * m % p)) f

theorem chkJ_zero (p m j pw : ℕ) : chkJ p m 0 j pw = true := rfl

theorem chkJ_succ (p m f j pw : ℕ) : chkJ p m (f + 1) j pw =
    (((j + 1).beq (p - 1) || !((pw * m % p + (j + 1)) % p).beq 0) &&
      chkJ p m f (j + 1) (pw * m % p)) := rfl

theorem chkJ_sound (p m : ℕ) : ∀ f j0, chkJ p m f j0 (m ^ j0 % p) = true →
    ∀ j, j0 < j → j ≤ j0 + f → j ≠ p - 1 → (m ^ j + j) % p ≠ 0 := by
  intro f
  induction f with
  | zero => intro j0 _ j h1 h2; omega
  | succ f ih =>
    intro j0 h j hj1 hj2 hjp
    rw [chkJ_succ] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    have key : m ^ j0 % p * m % p = m ^ (j0 + 1) % p := by rw [pow_succ, Nat.mod_mul_mod]
    rw [key] at h1 h2
    rcases Nat.lt_or_ge (j0 + 1) j with hlt | hge
    · exact ih (j0 + 1) h2 j hlt (by omega) hjp
    · have hj : j = j0 + 1 := by omega
      subst hj
      rcases h1 with h1 | h1
      · exact absurd (Nat.eq_of_beq_eq_true h1) hjp
      · rw [Nat.mod_add_mod] at h1
        exact Nat.ne_of_beq_eq_false h1

/-- A row `(p, m)`: `m` lies in `[1, p - 1]` and passes the check for `j = 1, …, 2 p`. -/
def chk (t : ℕ × ℕ) : Bool :=
  decide (1 ≤ t.2) && decide (t.2 ≤ t.1 - 1) && chkJ t.1 t.2 (2 * t.1) 0 (1 % t.1)

/-- Trial division from `d`: `true` only when a divisor `d' ≥ d` with `d' * d' ≤ n` is found. -/
def findDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then false else if n % d = 0 then true else findDiv n f (d + 1)

theorem findDiv_sound (n : ℕ) : ∀ f d, 2 ≤ d → findDiv n f d = true → ¬ n.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; simp [findDiv] at h
  | succ f ih =>
    intro d hd h hp
    simp only [findDiv] at h
    split_ifs at h with h1 h2
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h2
      have hlt : d < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3 <;> omega
    · exact ih (d + 1) (by omega) h hp

/-- Walks the table from index `n`: a zero entry needs `n < 7` or a found divisor, a nonzero
entry `m` needs `chk (n, m)`. -/
def wOK : ℕ → List ℕ → Bool
  | _, [] => true
  | n, m :: ms => (if m = 0 then (decide (n < 7) || findDiv n 50 2) else chk (n, m)) && wOK (n + 1) ms

theorem wOK_spec : ∀ (L : List ℕ) (n0 : ℕ), wOK n0 L = true → ∀ i < L.length,
    (if L.getD i 0 = 0 then (decide (n0 + i < 7) || findDiv (n0 + i) 50 2)
      else chk (n0 + i, L.getD i 0)) = true := by
  intro L
  induction L with
  | nil => intro n0 _ i hi; simp at hi
  | cons m ms ih =>
    intro n0 h i hi
    simp only [wOK, Bool.and_eq_true] at h
    rcases i with _ | k
    · simpa using h.1
    · have := ih (n0 + 1) h.2 k (by simpa using hi)
      rw [show n0 + (k + 1) = n0 + 1 + k by omega]
      simpa using this

def C0 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7, 0, 11, 0, 0, 0, 2, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 8, 0, 5,
  0, 0, 0, 0, 0, 26, 0, 0, 0, 2, 0, 2, 0, 0, 0, 9, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 6, 0, 14, 0,
  0, 0, 0, 0, 9, 0, 0, 0, 9, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0,
  0, 0, 0, 4, 0, 0, 0, 2, 0, 5, 0, 0, 0, 2, 0, 13, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 22, 0, 0, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 0, 2, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C1 : List ℕ :=
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 44, 0, 7, 0, 0, 0, 16, 0, 0, 0, 0, 0, 3, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 22, 0, 3, 0,
  0, 0, 0, 0, 3, 0, 0, 0, 26, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 12, 0, 0, 0, 2, 0, 9, 0, 0, 0]


def C2 : List ℕ :=
  [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0,
  4, 0, 0, 0, 9, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 15,
  0, 0, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0]


def C3 : List ℕ :=
  [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 2, 0,
  0, 0, 3, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 7, 0, 9, 0, 0, 0, 18, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0]


def C4 : List ℕ :=
  [16, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 10, 0, 0, 0, 0, 0, 3,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
  0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C5 : List ℕ :=
  [17, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
  0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0]


def C6 : List ℕ :=
  [15, 0, 0, 0, 0, 0, 16, 0, 0, 0, 9, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 11, 0, 14, 0, 0, 0, 62, 0, 0, 0, 0, 0]


def C7 : List ℕ :=
  [4, 0, 0, 0, 0, 0, 2, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 4, 0, 0, 0, 0, 0, 30, 0,
  0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]


def C8 : List ℕ :=
  [9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 17,
  0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0]


def C9 : List ℕ :=
  [34, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0]


def C10 : List ℕ :=
  [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C11 : List ℕ :=
  [3, 0, 0, 0, 3, 0, 31, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 6, 0]


def C12 : List ℕ :=
  [4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 4, 0, 0, 0,
  0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]


def C13 : List ℕ :=
  [6, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0,
  0, 0]


def C14 : List ℕ :=
  [15, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0]


def C15 : List ℕ :=
  [3, 0, 0, 0, 15, 0, 0, 0, 0, 0, 3, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0]


def C16 : List ℕ :=
  [8, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0]


def C17 : List ℕ :=
  [3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 2, 0, 5, 0,
  0, 0]


def C18 : List ℕ :=
  [2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]


def C19 : List ℕ :=
  [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 10, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 0, 0, 0, 0, 0, 0, 0]


def C20 : List ℕ :=
  [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]


def C21 : List ℕ :=
  [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]


def C22 : List ℕ :=
  [13, 0, 18, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C23 : List ℕ :=
  [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 10, 0, 0, 0, 0, 0]


def C24 : List ℕ :=
  [6, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 10, 0]


def C25 : List ℕ :=
  [12, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 5, 0, 0, 0, 0, 0]


def C26 : List ℕ :=
  [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 6, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]


def C27 : List ℕ :=
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C28 : List ℕ :=
  [2, 0, 0, 0, 6, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0]


def C29 : List ℕ :=
  [5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 6, 0, 0, 0, 0, 0]


def C30 : List ℕ :=
  [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0]


def C31 : List ℕ :=
  [2, 0, 0, 0, 10, 0, 2, 0, 0, 0]


def C32 : List ℕ :=
  [5, 0, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C33 : List ℕ :=
  [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]


def C34 : List ℕ :=
  [11, 0, 0, 0, 6, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]


def C35 : List ℕ :=
  [2, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0]


def C36 : List ℕ :=
  [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0]


def C37 : List ℕ :=
  [6, 0, 16, 0, 0, 0, 8, 0, 0, 0, 0, 0]


def C38 : List ℕ :=
  [4, 0, 9, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C39 : List ℕ :=
  [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0]


def C40 : List ℕ :=
  [10, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]


def C41 : List ℕ :=
  [2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C42 : List ℕ :=
  [4, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]


def C43 : List ℕ :=
  [2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]


def C44 : List ℕ :=
  [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 8, 0, 0, 0]


def C45 : List ℕ :=
  [11, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def C46 : List ℕ :=
  [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]


def C47 : List ℕ :=
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 10, 0, 0, 0]


def C48 : List ℕ :=
  [17, 0, 7, 0, 0, 0, 5, 0]


def C49 : List ℕ :=
  [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]


def C50 : List ℕ :=
  [18, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0]


def C51 : List ℕ :=
  [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 23]


def C52 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0,
  0, 0, 0]


def C53 : List ℕ :=
  [16, 0, 0, 0, 0, 0, 2, 0, 0, 0]


def C54 : List ℕ :=
  [13, 0, 3, 0]


set_option maxHeartbeats 100000000 in
/-- All table chunks pass; the chunks are checked one after another inside this proof. -/
theorem all_ok :
    wOK 0 C0 = true ∧
    wOK 211 C1 = true ∧
    wOK 317 C2 = true ∧
    wOK 409 C3 = true ∧
    wOK 479 C4 = true ∧
    wOK 557 C5 = true ∧
    wOK 607 C6 = true ∧
    wOK 653 C7 = true ∧
    wOK 709 C8 = true ∧
    wOK 757 C9 = true ∧
    wOK 811 C10 = true ∧
    wOK 853 C11 = true ∧
    wOK 883 C12 = true ∧
    wOK 937 C13 = true ∧
    wOK 971 C14 = true ∧
    wOK 1009 C15 = true ∧
    wOK 1033 C16 = true ∧
    wOK 1063 C17 = true ∧
    wOK 1097 C18 = true ∧
    wOK 1129 C19 = true ∧
    wOK 1171 C20 = true ∧
    wOK 1201 C21 = true ∧
    wOK 1229 C22 = true ∧
    wOK 1259 C23 = true ∧
    wOK 1289 C24 = true ∧
    wOK 1303 C25 = true ∧
    wOK 1327 C26 = true ∧
    wOK 1381 C27 = true ∧
    wOK 1423 C28 = true ∧
    wOK 1439 C29 = true ∧
    wOK 1459 C30 = true ∧
    wOK 1483 C31 = true ∧
    wOK 1493 C32 = true ∧
    wOK 1523 C33 = true ∧
    wOK 1549 C34 = true ∧
    wOK 1567 C35 = true ∧
    wOK 1583 C36 = true ∧
    wOK 1607 C37 = true ∧
    wOK 1619 C38 = true ∧
    wOK 1637 C39 = true ∧
    wOK 1667 C40 = true ∧
    wOK 1697 C41 = true ∧
    wOK 1721 C42 = true ∧
    wOK 1741 C43 = true ∧
    wOK 1759 C44 = true ∧
    wOK 1787 C45 = true ∧
    wOK 1811 C46 = true ∧
    wOK 1847 C47 = true ∧
    wOK 1871 C48 = true ∧
    wOK 1879 C49 = true ∧
    wOK 1907 C50 = true ∧
    wOK 1933 C51 = true ∧
    wOK 1952 C52 = true ∧
    wOK 1987 C53 = true ∧
    wOK 1997 C54 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem C0_ok : wOK 0 C0 = true := all_ok.1
theorem C1_ok : wOK 211 C1 = true := all_ok.2.1
theorem C2_ok : wOK 317 C2 = true := all_ok.2.2.1
theorem C3_ok : wOK 409 C3 = true := all_ok.2.2.2.1
theorem C4_ok : wOK 479 C4 = true := all_ok.2.2.2.2.1
theorem C5_ok : wOK 557 C5 = true := all_ok.2.2.2.2.2.1
theorem C6_ok : wOK 607 C6 = true := all_ok.2.2.2.2.2.2.1
theorem C7_ok : wOK 653 C7 = true := all_ok.2.2.2.2.2.2.2.1
theorem C8_ok : wOK 709 C8 = true := all_ok.2.2.2.2.2.2.2.2.1
theorem C9_ok : wOK 757 C9 = true := all_ok.2.2.2.2.2.2.2.2.2.1
theorem C10_ok : wOK 811 C10 = true := all_ok.2.2.2.2.2.2.2.2.2.2.1
theorem C11_ok : wOK 853 C11 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem C12_ok : wOK 883 C12 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C13_ok : wOK 937 C13 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C14_ok : wOK 971 C14 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C15_ok : wOK 1009 C15 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C16_ok : wOK 1033 C16 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C17_ok : wOK 1063 C17 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C18_ok : wOK 1097 C18 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C19_ok : wOK 1129 C19 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C20_ok : wOK 1171 C20 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C21_ok : wOK 1201 C21 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C22_ok : wOK 1229 C22 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C23_ok : wOK 1259 C23 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C24_ok : wOK 1289 C24 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C25_ok : wOK 1303 C25 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C26_ok : wOK 1327 C26 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C27_ok : wOK 1381 C27 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C28_ok : wOK 1423 C28 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C29_ok : wOK 1439 C29 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C30_ok : wOK 1459 C30 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C31_ok : wOK 1483 C31 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C32_ok : wOK 1493 C32 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C33_ok : wOK 1523 C33 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C34_ok : wOK 1549 C34 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C35_ok : wOK 1567 C35 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C36_ok : wOK 1583 C36 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C37_ok : wOK 1607 C37 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C38_ok : wOK 1619 C38 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C39_ok : wOK 1637 C39 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C40_ok : wOK 1667 C40 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C41_ok : wOK 1697 C41 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C42_ok : wOK 1721 C42 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C43_ok : wOK 1741 C43 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C44_ok : wOK 1759 C44 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C45_ok : wOK 1787 C45 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C46_ok : wOK 1811 C46 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C47_ok : wOK 1847 C47 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C48_ok : wOK 1871 C48 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C49_ok : wOK 1879 C49 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C50_ok : wOK 1907 C50 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C51_ok : wOK 1933 C51 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C52_ok : wOK 1952 C52 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C53_ok : wOK 1987 C53 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem C54_ok : wOK 1997 C54 = true := all_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem rowC (L : List ℕ) (n0 : ℕ) (hL : wOK n0 L = true) (n : ℕ) (h1 : n0 ≤ n)
    (h2 : n < n0 + L.length) :
    ∃ m, (if m = 0 then (decide (n < 7) || findDiv n 50 2) else chk (n, m)) = true := by
  have h := wOK_spec L n0 hL (n - n0) (by omega)
  rw [show n0 + (n - n0) = n by omega] at h
  exact ⟨_, h⟩

theorem row (n : ℕ) (hn : n ≤ 2000) :
    ∃ m, (if m = 0 then (decide (n < 7) || findDiv n 50 2) else chk (n, m)) = true := by
  rcases Nat.lt_or_ge n 211 with hc0 | hk0
  · exact rowC C0 0 C0_ok n (Nat.zero_le n) (by rw [show C0.length = 211 from rfl]; omega)
  rcases Nat.lt_or_ge n 317 with hc1 | hk1
  · exact rowC C1 211 C1_ok n hk0 (by rw [show C1.length = 106 from rfl]; omega)
  rcases Nat.lt_or_ge n 409 with hc2 | hk2
  · exact rowC C2 317 C2_ok n hk1 (by rw [show C2.length = 92 from rfl]; omega)
  rcases Nat.lt_or_ge n 479 with hc3 | hk3
  · exact rowC C3 409 C3_ok n hk2 (by rw [show C3.length = 70 from rfl]; omega)
  rcases Nat.lt_or_ge n 557 with hc4 | hk4
  · exact rowC C4 479 C4_ok n hk3 (by rw [show C4.length = 78 from rfl]; omega)
  rcases Nat.lt_or_ge n 607 with hc5 | hk5
  · exact rowC C5 557 C5_ok n hk4 (by rw [show C5.length = 50 from rfl]; omega)
  rcases Nat.lt_or_ge n 653 with hc6 | hk6
  · exact rowC C6 607 C6_ok n hk5 (by rw [show C6.length = 46 from rfl]; omega)
  rcases Nat.lt_or_ge n 709 with hc7 | hk7
  · exact rowC C7 653 C7_ok n hk6 (by rw [show C7.length = 56 from rfl]; omega)
  rcases Nat.lt_or_ge n 757 with hc8 | hk8
  · exact rowC C8 709 C8_ok n hk7 (by rw [show C8.length = 48 from rfl]; omega)
  rcases Nat.lt_or_ge n 811 with hc9 | hk9
  · exact rowC C9 757 C9_ok n hk8 (by rw [show C9.length = 54 from rfl]; omega)
  rcases Nat.lt_or_ge n 853 with hc10 | hk10
  · exact rowC C10 811 C10_ok n hk9 (by rw [show C10.length = 42 from rfl]; omega)
  rcases Nat.lt_or_ge n 883 with hc11 | hk11
  · exact rowC C11 853 C11_ok n hk10 (by rw [show C11.length = 30 from rfl]; omega)
  rcases Nat.lt_or_ge n 937 with hc12 | hk12
  · exact rowC C12 883 C12_ok n hk11 (by rw [show C12.length = 54 from rfl]; omega)
  rcases Nat.lt_or_ge n 971 with hc13 | hk13
  · exact rowC C13 937 C13_ok n hk12 (by rw [show C13.length = 34 from rfl]; omega)
  rcases Nat.lt_or_ge n 1009 with hc14 | hk14
  · exact rowC C14 971 C14_ok n hk13 (by rw [show C14.length = 38 from rfl]; omega)
  rcases Nat.lt_or_ge n 1033 with hc15 | hk15
  · exact rowC C15 1009 C15_ok n hk14 (by rw [show C15.length = 24 from rfl]; omega)
  rcases Nat.lt_or_ge n 1063 with hc16 | hk16
  · exact rowC C16 1033 C16_ok n hk15 (by rw [show C16.length = 30 from rfl]; omega)
  rcases Nat.lt_or_ge n 1097 with hc17 | hk17
  · exact rowC C17 1063 C17_ok n hk16 (by rw [show C17.length = 34 from rfl]; omega)
  rcases Nat.lt_or_ge n 1129 with hc18 | hk18
  · exact rowC C18 1097 C18_ok n hk17 (by rw [show C18.length = 32 from rfl]; omega)
  rcases Nat.lt_or_ge n 1171 with hc19 | hk19
  · exact rowC C19 1129 C19_ok n hk18 (by rw [show C19.length = 42 from rfl]; omega)
  rcases Nat.lt_or_ge n 1201 with hc20 | hk20
  · exact rowC C20 1171 C20_ok n hk19 (by rw [show C20.length = 30 from rfl]; omega)
  rcases Nat.lt_or_ge n 1229 with hc21 | hk21
  · exact rowC C21 1201 C21_ok n hk20 (by rw [show C21.length = 28 from rfl]; omega)
  rcases Nat.lt_or_ge n 1259 with hc22 | hk22
  · exact rowC C22 1229 C22_ok n hk21 (by rw [show C22.length = 30 from rfl]; omega)
  rcases Nat.lt_or_ge n 1289 with hc23 | hk23
  · exact rowC C23 1259 C23_ok n hk22 (by rw [show C23.length = 30 from rfl]; omega)
  rcases Nat.lt_or_ge n 1303 with hc24 | hk24
  · exact rowC C24 1289 C24_ok n hk23 (by rw [show C24.length = 14 from rfl]; omega)
  rcases Nat.lt_or_ge n 1327 with hc25 | hk25
  · exact rowC C25 1303 C25_ok n hk24 (by rw [show C25.length = 24 from rfl]; omega)
  rcases Nat.lt_or_ge n 1381 with hc26 | hk26
  · exact rowC C26 1327 C26_ok n hk25 (by rw [show C26.length = 54 from rfl]; omega)
  rcases Nat.lt_or_ge n 1423 with hc27 | hk27
  · exact rowC C27 1381 C27_ok n hk26 (by rw [show C27.length = 42 from rfl]; omega)
  rcases Nat.lt_or_ge n 1439 with hc28 | hk28
  · exact rowC C28 1423 C28_ok n hk27 (by rw [show C28.length = 16 from rfl]; omega)
  rcases Nat.lt_or_ge n 1459 with hc29 | hk29
  · exact rowC C29 1439 C29_ok n hk28 (by rw [show C29.length = 20 from rfl]; omega)
  rcases Nat.lt_or_ge n 1483 with hc30 | hk30
  · exact rowC C30 1459 C30_ok n hk29 (by rw [show C30.length = 24 from rfl]; omega)
  rcases Nat.lt_or_ge n 1493 with hc31 | hk31
  · exact rowC C31 1483 C31_ok n hk30 (by rw [show C31.length = 10 from rfl]; omega)
  rcases Nat.lt_or_ge n 1523 with hc32 | hk32
  · exact rowC C32 1493 C32_ok n hk31 (by rw [show C32.length = 30 from rfl]; omega)
  rcases Nat.lt_or_ge n 1549 with hc33 | hk33
  · exact rowC C33 1523 C33_ok n hk32 (by rw [show C33.length = 26 from rfl]; omega)
  rcases Nat.lt_or_ge n 1567 with hc34 | hk34
  · exact rowC C34 1549 C34_ok n hk33 (by rw [show C34.length = 18 from rfl]; omega)
  rcases Nat.lt_or_ge n 1583 with hc35 | hk35
  · exact rowC C35 1567 C35_ok n hk34 (by rw [show C35.length = 16 from rfl]; omega)
  rcases Nat.lt_or_ge n 1607 with hc36 | hk36
  · exact rowC C36 1583 C36_ok n hk35 (by rw [show C36.length = 24 from rfl]; omega)
  rcases Nat.lt_or_ge n 1619 with hc37 | hk37
  · exact rowC C37 1607 C37_ok n hk36 (by rw [show C37.length = 12 from rfl]; omega)
  rcases Nat.lt_or_ge n 1637 with hc38 | hk38
  · exact rowC C38 1619 C38_ok n hk37 (by rw [show C38.length = 18 from rfl]; omega)
  rcases Nat.lt_or_ge n 1667 with hc39 | hk39
  · exact rowC C39 1637 C39_ok n hk38 (by rw [show C39.length = 30 from rfl]; omega)
  rcases Nat.lt_or_ge n 1697 with hc40 | hk40
  · exact rowC C40 1667 C40_ok n hk39 (by rw [show C40.length = 30 from rfl]; omega)
  rcases Nat.lt_or_ge n 1721 with hc41 | hk41
  · exact rowC C41 1697 C41_ok n hk40 (by rw [show C41.length = 24 from rfl]; omega)
  rcases Nat.lt_or_ge n 1741 with hc42 | hk42
  · exact rowC C42 1721 C42_ok n hk41 (by rw [show C42.length = 20 from rfl]; omega)
  rcases Nat.lt_or_ge n 1759 with hc43 | hk43
  · exact rowC C43 1741 C43_ok n hk42 (by rw [show C43.length = 18 from rfl]; omega)
  rcases Nat.lt_or_ge n 1787 with hc44 | hk44
  · exact rowC C44 1759 C44_ok n hk43 (by rw [show C44.length = 28 from rfl]; omega)
  rcases Nat.lt_or_ge n 1811 with hc45 | hk45
  · exact rowC C45 1787 C45_ok n hk44 (by rw [show C45.length = 24 from rfl]; omega)
  rcases Nat.lt_or_ge n 1847 with hc46 | hk46
  · exact rowC C46 1811 C46_ok n hk45 (by rw [show C46.length = 36 from rfl]; omega)
  rcases Nat.lt_or_ge n 1871 with hc47 | hk47
  · exact rowC C47 1847 C47_ok n hk46 (by rw [show C47.length = 24 from rfl]; omega)
  rcases Nat.lt_or_ge n 1879 with hc48 | hk48
  · exact rowC C48 1871 C48_ok n hk47 (by rw [show C48.length = 8 from rfl]; omega)
  rcases Nat.lt_or_ge n 1907 with hc49 | hk49
  · exact rowC C49 1879 C49_ok n hk48 (by rw [show C49.length = 28 from rfl]; omega)
  rcases Nat.lt_or_ge n 1933 with hc50 | hk50
  · exact rowC C50 1907 C50_ok n hk49 (by rw [show C50.length = 26 from rfl]; omega)
  rcases Nat.lt_or_ge n 1952 with hc51 | hk51
  · exact rowC C51 1933 C51_ok n hk50 (by rw [show C51.length = 19 from rfl]; omega)
  rcases Nat.lt_or_ge n 1987 with hc52 | hk52
  · exact rowC C52 1952 C52_ok n hk51 (by rw [show C52.length = 35 from rfl]; omega)
  rcases Nat.lt_or_ge n 1997 with hc53 | hk53
  · exact rowC C53 1987 C53_ok n hk52 (by rw [show C53.length = 10 from rfl]; omega)
  exact rowC C54 1997 C54_ok n hk53 (by rw [show C54.length = 4 from rfl]; omega)

theorem H1_holds : ∀ p : ℕ, p ≤ 2000 → p.Prime → 7 ≤ p →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  intro p hp2000 hp h7
  obtain ⟨m, hm⟩ := row p hp2000
  split_ifs at hm with h0
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
    rcases hm with hm | hm
    · omega
    · exact absurd hp (findDiv_sound p 50 2 le_rfl hm)
  · simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hm1, hm2⟩, h3⟩ := hm
    refine ⟨m, hm1, hm2, fun j hj1 hj2 hjp hdvd => ?_⟩
    have h3' : chkJ p m (2 * p) 0 (m ^ 0 % p) = true := by rwa [pow_zero]
    exact chkJ_sound p m (2 * p) 0 h3' j (by omega) (by omega) hjp (Nat.mod_eq_zero_of_dvd hdvd)

end OMA.F1A133154

theorem OMA.solution : OMA.R_oeis_a133154_R1.H1 := OMA.F1A133154.H1_holds
