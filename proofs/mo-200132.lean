import OMAStatements.S_mo_200132
import Mathlib

open OMA.S_mo_200132

theorem OMA.solution : type_of% @OMA.S_mo_200132.main := by
  classical
  intro S H hSfin hHgrp hHfin hMul hSTop hSDisc hHTop hHDisc
    hreg π hπ φ heq hS0
  have hSinf : Nonempty (Sinf π) := by
    let next : ∀ r, S r → S (r + 1) :=
      fun r x => Classical.choose (hπ r x)
    have hnext : ∀ r (x : S r), π r (next r x) = x := by
      intro r x
      exact Classical.choose_spec (hπ r x)
    let s : ∀ r, S r := fun r =>
      Nat.rec (motive := S) (Classical.choice hS0) (fun r x => next r x) r
    refine ⟨⟨s, ?_⟩⟩
    intro r
    change π r (next r (s r)) = s r
    exact hnext r (s r)
  have hregInf : ∀ s t : Sinf π, ∃! h : Hinf φ, smulInf π φ heq h s = t := by
    intro s t
    have hcoord : ∀ r, ∃! k : H r, k • s.1 r = t.1 r :=
      fun r => hreg r (s.1 r) (t.1 r)
    choose h hh huniq using hcoord
    have hcompat : ∀ r, φ r (h (r + 1)) = h r := by
      intro r
      apply huniq r
      calc
        φ r (h (r + 1)) • s.1 r =
            φ r (h (r + 1)) • π r (s.1 (r + 1)) := by rw [s.2 r]
        _ = π r (h (r + 1) • s.1 (r + 1)) :=
          (heq r (h (r + 1)) (s.1 (r + 1))).symm
        _ = π r (t.1 (r + 1)) := congrArg (π r) (hh (r + 1))
        _ = t.1 r := t.2 r
    refine ⟨⟨h, hcompat⟩, ?_, ?_⟩
    · apply Subtype.ext
      funext r
      exact hh r
    · intro g hg
      apply Subtype.ext
      funext r
      apply huniq r
      exact congrArg (fun z : Sinf π => z.1 r) hg
  have hclosed : IsClosed {s : ∀ r, S r | ∀ r, π r (s (r + 1)) = s r} := by
    have hset : {s : ∀ r, S r | ∀ r, π r (s (r + 1)) = s r}
        = ⋂ r : ℕ, {s : ∀ n, S n | π r (s (r + 1)) = s r} := by
      ext s
      simp
    rw [hset]
    exact isClosed_iInter fun r =>
      isClosed_eq
        ((continuous_of_discreteTopology : Continuous (π r)).comp
          (continuous_apply (r + 1)))
        (continuous_apply r)
  have hcompact : CompactSpace (Sinf π) :=
    isCompact_iff_compactSpace.mp hclosed.isCompact
  have htotdisc : TotallyDisconnectedSpace (Sinf π) := inferInstance
  have hT2 : T2Space (Sinf π) := inferInstance
  have haction : Continuous (fun p : Hinf φ × Sinf π =>
      smulInf π φ heq p.1 p.2) := by
    have hF : Continuous (fun p : Hinf φ × Sinf π =>
        fun r => p.1.1 r • p.2.1 r) := by
      apply continuous_pi
      intro r
      have hcont1 : Continuous (fun p : Hinf φ × Sinf π => p.1.1 r) :=
        (continuous_apply r).comp (continuous_subtype_val.comp continuous_fst)
      have hcont2 : Continuous (fun p : Hinf φ × Sinf π => p.2.1 r) :=
        (continuous_apply r).comp (continuous_subtype_val.comp continuous_snd)
      exact (continuous_of_discreteTopology :
        Continuous (fun q : H r × S r => q.1 • q.2)).comp (hcont1.prodMk hcont2)
    have hmem : ∀ p : Hinf φ × Sinf π,
        (∀ r, π r ((fun r => p.1.1 r • p.2.1 r) (r + 1)) =
          (fun r => p.1.1 r • p.2.1 r) r) := by
      intro p r
      calc
        π r (p.1.1 (r + 1) • p.2.1 (r + 1))
            = (φ r (p.1.1 (r + 1))) • π r (p.2.1 (r + 1)) :=
              heq r (p.1.1 (r + 1)) (p.2.1 (r + 1))
        _ = p.1.1 r • π r (p.2.1 (r + 1)) := by rw [p.1.2 r]
        _ = p.1.1 r • p.2.1 r := by rw [p.2.2 r]
    have hsub : Continuous (fun p : Hinf φ × Sinf π =>
        (⟨fun r => p.1.1 r • p.2.1 r, hmem p⟩ : Sinf π)) :=
      hF.subtype_mk hmem
    simpa [smulInf] using hsub
  exact ⟨hSinf, hregInf, hcompact, htotdisc, hT2, haction⟩
