import OMAStatements.S_arxiv_2302_04976
import Mathlib

namespace OMA.P_arxiv_2302_04976

/-- A total antisymmetric transitive relation on Fin n is realised by a permutation. -/
theorem perm_of_linear {n : ℕ} (s : Fin n → Fin n → Prop)
    (htr : ∀ a b c, s a b → s b c → s a c)
    (hanti : ∀ a b, s a b → s b a → a = b)
    (htot : ∀ a b, s a b ∨ s b a) :
    ∃ w : Equiv.Perm (Fin n), ∀ i j, w i < w j ↔ (s i j ∧ i ≠ j) := by
  classical
  let L : Fin n → Fin n → Prop := fun a b => s a b ∧ a ≠ b
  let f : Fin n → ℕ := fun i => (Finset.univ.filter (fun j => L j i)).card
  have hmono : ∀ i k, L i k → f i < f k := by
    intro i k hik
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simpa [L] using hik
      · simp [L]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L] at hj ⊢
      refine ⟨htr _ _ _ hj.1 hik.1, ?_⟩
      intro hjk
      subst hjk
      exact hik.2 (hanti _ _ hik.1 hj.1)
  have htri : ∀ i k, i ≠ k → L i k ∨ L k i := by
    intro i k hik
    rcases htot i k with h | h
    · exact Or.inl ⟨h, hik⟩
    · exact Or.inr ⟨h, fun e => hik e.symm⟩
  have hlt : ∀ i, f i < n := by
    intro i
    have h := Finset.card_lt_card (Finset.filter_ssubset.2
      ⟨i, Finset.mem_univ i, by simp [L]⟩ : Finset.univ.filter (fun j => L j i) ⊂ Finset.univ)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  let g : Fin n → Fin n := fun i => ⟨f i, hlt i⟩
  have hiff : ∀ i k, f i < f k ↔ L i k := by
    intro i k
    constructor
    · intro h
      by_cases hik : i = k
      · subst hik; exact absurd h (lt_irrefl _)
      · rcases htri i k hik with h' | h'
        · exact h'
        · exact absurd (hmono _ _ h') (not_lt.2 h.le)
    · exact hmono i k
  have hinj : Function.Injective g := by
    intro i k h
    have h' : f i = f k := by
      have := congrArg Fin.val h
      simpa [g] using this
    by_contra hik
    rcases htri i k hik with h2 | h2
    · exact absurd h' (ne_of_lt (hmono _ _ h2))
    · exact absurd h' (ne_of_gt (hmono _ _ h2))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro i j
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, Fin.lt_def]
  exact hiff i j

theorem solution_main : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P hR hP hRas hPtot hRP
  -- strict part of P
  let S : Fin n → Fin n → Prop := fun i j => P i j ∧ ¬ P j i
  let Q : Fin n → Fin n → Prop := fun i j => R i j ∨ S i j
  have hPne : ∀ i j, P i j → i ≠ j := by
    intro i j h e; subst e; exact hP.1 i h
  have hRtr : ∀ i j k, R i j → R j k → R i k := by
    intro i j k h1 h2
    by_cases hik : i = k
    · subst hik; exact absurd h2 (hRas h1)
    · exact hR.2 hik h1 h2
  have hQtr : ∀ i j k, Q i j → Q j k → Q i k := by
    intro i j k h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (hRtr _ _ _ h1 h2)
    · -- R i j, S j k
      have pij := hRP h1
      have hik : i ≠ k := by
        intro e; subst e; exact h2b pij
      refine Or.inr ⟨hP.2 hik pij h2a, ?_⟩
      intro pki
      exact h2b (hP.2 (hPne _ _ h2a).symm pki pij)
    · -- S i j, R j k
      have pjk := hRP h2
      have hik : i ≠ k := by
        intro e; subst e; exact h1b pjk
      refine Or.inr ⟨hP.2 hik h1a pjk, ?_⟩
      intro pki
      exact h1b (hP.2 (hPne _ _ h1a).symm pjk pki)
    · -- S i j, S j k
      have hik : i ≠ k := by
        intro e; subst e; exact h1b h2a
      refine Or.inr ⟨hP.2 hik h1a h2a, ?_⟩
      intro pki
      exact h2b (hP.2 (hPne _ _ h2a).symm pki h1a)
  have hQirr : ∀ i, ¬ Q i i := by
    intro i h
    rcases h with h | ⟨h, _⟩
    · exact hR.1 i h
    · exact hP.1 i h
  let r : Fin n → Fin n → Prop := fun i j => i = j ∨ Q i j
  have inst : IsPartialOrder (Fin n) r :=
    { refl := fun a => Or.inl rfl
      trans := by
        intro a b c h1 h2
        rcases h1 with h1 | h1
        · subst h1; exact h2
        · rcases h2 with h2 | h2
          · subst h2; exact Or.inr h1
          · exact Or.inr (hQtr _ _ _ h1 h2)
      antisymm := by
        intro a b h1 h2
        rcases h1 with h1 | h1
        · exact h1
        · rcases h2 with h2 | h2
          · exact h2.symm
          · exact absurd (hQtr _ _ _ h1 h2) (hQirr a) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  have htr : ∀ a b c, s a b → s b c → s a c := fun a b c => hs.trans a b c
  have hanti : ∀ a b, s a b → s b a → a = b := fun a b => hs.antisymm a b
  have htot : ∀ a b, s a b ∨ s b a := fun a b => hs.total a b
  obtain ⟨w, hw⟩ := perm_of_linear s htr hanti htot
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    rw [hw]
    refine ⟨hrs i j (Or.inr (Or.inl hij)), ?_⟩
    intro e; subst e; exact hR.1 i hij
  · intro i j hij
    rw [hw] at hij
    by_contra hpij
    rcases hPtot hij.2 with h | h
    · exact hpij h
    · have hsji : s j i := hrs j i (Or.inr (Or.inr ⟨h, hpij⟩))
      exact hij.2 (hanti _ _ hij.1 hsji)

end OMA.P_arxiv_2302_04976

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main :=
  OMA.P_arxiv_2302_04976.solution_main
