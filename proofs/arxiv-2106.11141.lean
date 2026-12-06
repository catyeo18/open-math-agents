import OMAStatements.S_arxiv_2106_11141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11141.main := by
  have h1 : OMA.S_arxiv_2106_11141.affinePts.card = 21 := by
    unfold OMA.S_arxiv_2106_11141.affinePts OMA.S_arxiv_2106_11141.eqn
    decide
  have h2 : OMA.S_arxiv_2106_11141.infinityPts.card = 2 := by
    unfold OMA.S_arxiv_2106_11141.infinityPts OMA.S_arxiv_2106_11141.eqn
    decide
  rw [h1, h2]
