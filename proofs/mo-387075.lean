import OMAStatements.S_mo_387075
import Mathlib

/-!
Symmetry of C = QPQ follows from the symmetry of Q, P, Q. If P maps the range of Q into itself then
Q (P (Q x)) = P (Q x) and C is idempotent. Conversely, if C is idempotent and Q u = u, put a = P u:
one shows inner (Q a) a = inner a a, hence the norm of a - Q a vanishes and Q a = a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387075.main := by
  intro 𝕜 _ K _ _ P Q hPP hPs hQQ hQs C
  have hsym : ∀ x y, inner 𝕜 (C x) y = inner 𝕜 x (C y) := by
    intro x y
    show inner 𝕜 (Q (P (Q x))) y = inner 𝕜 x (Q (P (Q y)))
    rw [hQs, hPs, hQs]
  refine ⟨hsym, ⟨fun hC u hu => ?_, fun h x => ?_⟩⟩
  · have hC' : Q (P (Q (P u))) = Q (P u) := by
      have := hC u
      change Q (P (Q (Q (P (Q u))))) = Q (P (Q u)) at this
      rw [hu, hQQ] at this
      exact this
    have key : inner 𝕜 (Q (P u)) (P u) = inner 𝕜 (P u) (P u) := by
      calc inner 𝕜 (Q (P u)) (P u) = inner 𝕜 (P (Q (P u))) u := (hPs _ _).symm
        _ = inner 𝕜 (P (Q (P u))) (Q u) := by rw [hu]
        _ = inner 𝕜 (Q (P (Q (P u)))) u := (hQs _ _).symm
        _ = inner 𝕜 (Q (P u)) u := by rw [hC']
        _ = inner 𝕜 (P u) (Q u) := hQs _ _
        _ = inner 𝕜 (P u) u := by rw [hu]
        _ = inner 𝕜 (P (P u)) u := by rw [hPP]
        _ = inner 𝕜 (P u) (P u) := hPs _ _
    have hQa : inner 𝕜 (Q (P u)) (Q (P u)) = inner 𝕜 (Q (P u)) (P u) := by
      rw [hQs, hQQ]
      exact (hQs _ _).symm
    have hsa : inner 𝕜 (P u) (Q (P u)) = inner 𝕜 (Q (P u)) (P u) := (hQs _ _).symm
    have h0 : inner 𝕜 (P u - Q (P u)) (P u - Q (P u)) = (0 : 𝕜) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hQa, hsa, key]
      ring
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
  · have h1 : Q (P (Q x)) = P (Q x) := h _ (hQQ x)
    show Q (P (Q (Q (P (Q x))))) = Q (P (Q x))
    rw [hQQ (P (Q x)), h1, hPP]
    exact h1
