import OMAStatements.S_mo_156040
open OMA.S_mo_156040

lemma mo156040_maximal_eq {R : Type*} [CommRing R] {m I : Ideal R}
    (hm : m.IsMaximal) (h : m ≤ I) (hI : I ≠ ⊤) : I = m := by
  exact (hm.eq_of_le hI h).symm

lemma mo156040_prime_eq {R : Type*} [CommRing R] {m p : Ideal R}
    (hm : m.IsMaximal) (hs : ∀ a ∈ m, ∀ b ∈ m, a * b = 0)
    (hp : p.IsPrime) : p = m := by
  apply mo156040_maximal_eq hm _ hp.ne_top
  intro a ha
  have hh : a * a ∈ p := by rw [hs a ha a ha]; exact p.zero_mem
  exact (hp.mem_or_mem hh).elim id id

lemma mo156040_ann_eq {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {m : Ideal R} (hm : m.IsMaximal) {x : L}
    (hx : x ≠ 0) (h : m ≤ ann x) : ann x = m := by
  apply mo156040_maximal_eq hm h
  intro ht
  have h1 : (1 : R) ∈ ann x := by rw [ht]; exact Submodule.mem_top
  change (1 : R) • x = 0 at h1
  exact hx (by simpa only [one_smul] using h1)

lemma mo156040_nonzero {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {p : Ideal R} (hp : p.IsPrime) {x : L}
    (h : ann x ≤ p) : x ≠ 0 := by
  intro hx
  apply hp.ne_top
  apply top_unique
  intro a _
  apply h
  change a • x = 0
  rw [hx, smul_zero]

lemma mo156040_weak_eq {R : Type*} [CommRing R] {m : Ideal R}
    (hm : m.IsMaximal) (hs : ∀ a ∈ m, ∀ b ∈ m, a * b = 0)
    (L : Type*) [AddCommGroup L] [Module R L] :
    weak R L = {p | p.IsPrime ∧ ∃ x : L, ann x = p} := by
  classical
  ext p
  change (∃ x : L, p ∈ (ann x).minimalPrimes) ↔
    (p.IsPrime ∧ ∃ x : L, ann x = p)
  constructor
  · rintro ⟨x, hpx⟩
    have hp : p.IsPrime := hpx.1.1
    have hxp : ann x ≤ p := hpx.1.2
    have hx := mo156040_nonzero hp hxp
    have hpm := mo156040_prime_eq hm hs hp
    refine ⟨hp, ?_⟩
    by_cases h : m ≤ ann x
    · exact ⟨x, (mo156040_ann_eq hm hx h).trans hpm.symm⟩
    · change ¬ ∀ a : R, a ∈ m → a ∈ ann x at h
      push Not at h
      obtain ⟨a, ha, hax⟩ := h
      change a • x ≠ 0 at hax
      refine ⟨a • x, (mo156040_ann_eq hm hax ?_).trans hpm.symm⟩
      intro b hb
      change b • (a • x) = 0
      rw [← mul_smul, hs b hb a ha, zero_smul]
  · rintro ⟨hp, x, rfl⟩
    exact ⟨x, ⟨⟨hp, le_rfl⟩, fun _ h _ => h.2⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_156040.main := by
  classical
  intro R _ m hm hfg hs
  refine ⟨?_, mo156040_weak_eq hm hs, ?_⟩
  · intro hn
    let _ : IsNoetherianRing R := hn
    exact hfg (IsNoetherian.noetherian m)
  · intro M N _ _ _ _ f hf he
    rw [mo156040_weak_eq hm hs M, mo156040_weak_eq hm hs N]
    have hmap (x : M) : ann (R := R) (f x) = ann (R := R) x := by
      ext a
      change a • f x = 0 ↔ a • x = 0
      rw [← map_smul, ← map_zero f, hf.eq_iff]
    ext p
    change (p.IsPrime ∧ ∃ x : M, ann x = p) ↔ (p.IsPrime ∧ ∃ y : N, ann y = p)
    constructor
    · rintro ⟨hp, x, hx⟩
      exact ⟨hp, f x, (hmap x).trans hx⟩
    · rintro ⟨hp, y, hy⟩
      have hy0 := mo156040_nonzero hp (le_of_eq hy)
      obtain ⟨r, hr, x, hx⟩ := he y hy0
      have hpm := mo156040_prime_eq hm hs hp
      have hmy : m ≤ ann (r • y) := by
        intro a ha
        have hay : a ∈ ann y := by simpa only [hy, hpm] using ha
        change a • y = 0 at hay
        change a • (r • y) = 0
        rw [smul_comm a r y, hay, smul_zero]
      refine ⟨hp, x, ?_⟩
      rw [← hmap x, hx]
      exact (mo156040_ann_eq hm hr hmy).trans hpm.symm
