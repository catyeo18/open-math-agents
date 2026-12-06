import OMAReductions.R_oeis_a089381_R1
import Mathlib

-- Credit: @wqty123

open OMA.S_oeis_a089381

theorem OMA.solution : OMA.R_oeis_a089381_R1.H1 := by
  intro k hk hle
  interval_cases k
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨2, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨2, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨0, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨2, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel, by decide +kernel⟩
  · exact ⟨2, 2, by decide +kernel, by decide +kernel⟩
