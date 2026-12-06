import OMAStatements.S_mo_322350
import Mathlib

lemma oma322350_sub (L M : Projectivization ℂ ℂ) : L = M := by
  rw [← Projectivization.mk_rep L, ← Projectivization.mk_rep M, Projectivization.mk_eq_mk_iff']
  exact ⟨L.rep / M.rep, by rw [smul_eq_mul, div_mul_cancel₀ _ M.rep_nonzero]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322350.main) := by
  intro h
  have key := (h Unit ℂ ⊤ 1).1 (fun a b L M => ⟨1, 1, Subsingleton.elim _ _, oma322350_sub _ _⟩) 0 1
  obtain ⟨k, hk⟩ := key
  rw [map_zero] at hk
  exact zero_ne_one hk
