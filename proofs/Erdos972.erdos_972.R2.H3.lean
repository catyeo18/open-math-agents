import OMAReductions.R_Erdos972_erdos_972_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H3 := by
  unfold OMA.R_Erdos972_erdos_972_R2.H3
  intro h α h1 hirr
  obtain ⟨T, hT, hmem⟩ := h α h1 hirr
  intro hfin
  apply hT
  apply (hfin.image (fun p : ℕ => (p, ⌊α * (p : ℝ)⌋₊))).subset
  intro pq hpq
  obtain ⟨h1', h2'⟩ := hmem pq hpq
  refine ⟨pq.1, h1', ?_⟩
  first
    | exact Prod.ext rfl h2'.symm
    | (cases pq; simp_all)
