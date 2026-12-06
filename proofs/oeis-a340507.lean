import OMAStatements.S_oeis_a340507
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

-- Shorter proof building on @caa1982's solution in #31940.
-- The projection changes by one exactly in the second half of a row.
open OMA.S_oeis_a340507

private theorem projection (x y : ℕ) :
    |variantX x y - originalX x y| = if x < y then 1 else 0 := by
  simp only [variantX, originalX]
  split_ifs <;> first | (rw [abs_eq_zero]; omega) | (rw [abs_eq (by decide)]; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a340507.main := by
  intro n
  let r := row n
  have hs : 1 ≤ (8*n+1).sqrt := Nat.le_sqrt.mpr (by omega)
  -- The odd squares bracketing 8n + 1 locate n between successive triangular numbers.
  have lo : (2*r+1)^2 ≤ 8*n+1 := Nat.le_sqrt'.mp (by unfold r row; omega)
  have hi : 8*n+1 < (2*r+3)^2 := Nat.sqrt_lt'.mp (by unfold r row; omega)
  obtain ⟨a, ha⟩ := Nat.even_mul_succ_self r
  have h : a ≤ n := by linarith
  have hy : pointY n = n - a := by unfold pointY; change n - r*(r+1)/2 = _; omega
  have hx : pointX n = r - pointY n := rfl
  unfold difference
  rw [projection, hx]
  have hn : n = a + pointY n := by omega
  -- At column y, the test (r + 1)² ≤ 2n reduces to r < 2y.
  split_ifs with e
  · have : r < 2 * pointY n := by omega
    have : r+1 = (2*n).sqrt := Nat.eq_sqrt.mpr (by constructor <;> linarith)
    change ((2*n).sqrt : ℤ) - r = 1
    omega
  · have : 2 * pointY n ≤ r := by omega
    have : r = (2*n).sqrt := Nat.eq_sqrt.mpr (by constructor <;> linarith)
    change ((2*n).sqrt : ℤ) - r = 0
    omega
