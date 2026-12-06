import OMAStatements.S_mo_489732
import Mathlib

/-!
A ray is sent to the sequence of digits naming, at each level, which child of the current vertex
the ray moves to. Conversely a digit sequence builds a ray by recursion from the root, taking at
each level the child named by the digit. The two constructions are inverse to each other: for a
ray this is an induction on the level, and for a digit sequence the digit read off is the one
used to build the next vertex.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489732.main := by
  intro p q T
  have key : ∀ c : (n : ℕ) → Fin (OMA.S_mo_489732.digitCount p q n),
      ∃ b : (n : ℕ) → T.Level n, b 0 = T.root ∧ ∀ n, b (n + 1) = (T.child n (b n) (c n)).1 :=
    fun c => ⟨fun n => Nat.rec (motive := fun n => T.Level n) T.root
      (fun n v => (T.child n v (c n)).1) n, rfl, fun _ => rfl⟩
  choose build hb0 hbs using key
  have hpar : ∀ c n, T.parent n (build c (n + 1)) = build c n := by
    intro c n
    rw [hbs]
    exact (T.child n (build c n) (c n)).2
  have hleft : ∀ a : OMA.S_mo_489732.Ray T, ∀ n,
      build (fun n => (T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩) n = a.1 n := by
    intro a n
    induction n with
    | zero => rw [hb0]; exact a.2.1.symm
    | succ n ih => rw [hbs, ih, Equiv.apply_symm_apply]
  refine ⟨⟨fun a n => (T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩,
    fun c => ⟨build c, hb0 c, hpar c⟩, ?_, ?_⟩, ?_⟩
  · intro a
    exact Subtype.ext (funext (hleft a))
  · intro c
    funext n
    show (T.child n (build c n)).symm ⟨build c (n + 1), hpar c n⟩ = c n
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (hbs c n)
  · intro a n
    show (T.child n (a.1 n) ((T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩)).1 = a.1 (n + 1)
    rw [Equiv.apply_symm_apply]
