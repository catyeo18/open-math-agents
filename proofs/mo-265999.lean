import OMAStatements.S_mo_265999
import Mathlib

def Y265999fwd {a b q : ℕ} (M : Finset (Fin a × Fin b)) (c : Fin a ⊕ Fin b → Fin q) :
    Fin a ⊕ {j : Fin b // ∀ i, (i, j) ∉ M} → Fin q :=
  Sum.elim (fun i => c (Sum.inl i)) (fun j => c (Sum.inr j.1))

open Classical in
noncomputable def Y265999bwd {a b q : ℕ} (M : Finset (Fin a × Fin b))
    (g : Fin a ⊕ {j : Fin b // ∀ i, (i, j) ∉ M} → Fin q) : Fin a ⊕ Fin b → Fin q :=
  Sum.elim (fun i => g (Sum.inl i)) (fun j => if h : ∃ i, (i, j) ∈ M then g (Sum.inl h.choose)
    else g (Sum.inr ⟨j, fun i hi => h ⟨i, hi⟩⟩))

theorem Y265999_snd {a b : ℕ} {M : Finset (Fin a × Fin b)}
    (HM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) {i i' : Fin a} {j : Fin b}
    (h : (i, j) ∈ M) (h' : (i', j) ∈ M) : i = i' := by
  by_contra hne
  have := HM _ h _ h' (fun e => hne (congrArg Prod.fst e))
  exact this.2 rfl

theorem Y265999_fst {a b : ℕ} {M : Finset (Fin a × Fin b)}
    (HM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) {i : Fin a} {j j' : Fin b}
    (h : (i, j) ∈ M) (h' : (i, j') ∈ M) : j = j' := by
  by_contra hne
  have := HM _ h _ h' (fun e => hne (congrArg Prod.snd e))
  exact this.1 rfl

theorem Y265999_bwd_m {a b q : ℕ} {M : Finset (Fin a × Fin b)}
    (HM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2)
    (g : Fin a ⊕ {j : Fin b // ∀ i, (i, j) ∉ M} → Fin q) {i : Fin a} {j : Fin b}
    (h : (i, j) ∈ M) : Y265999bwd M g (Sum.inr j) = g (Sum.inl i) := by
  have hex : ∃ i, (i, j) ∈ M := ⟨i, h⟩
  simp only [Y265999bwd, Sum.elim_inr, dif_pos hex]
  rw [Y265999_snd HM hex.choose_spec h]

theorem Y265999_bwd_u {a b q : ℕ} {M : Finset (Fin a × Fin b)}
    (g : Fin a ⊕ {j : Fin b // ∀ i, (i, j) ∉ M} → Fin q) {j : Fin b}
    (hj : ∀ i, (i, j) ∉ M) : Y265999bwd M g (Sum.inr j) = g (Sum.inr ⟨j, hj⟩) := by
  have hex : ¬ ∃ i, (i, j) ∈ M := fun ⟨i, hi⟩ => hj i hi
  simp only [Y265999bwd, Sum.elim_inr, dif_neg hex]

open Classical in
theorem Y265999_fwd_inj {a b q : ℕ} (A : Fin a → Fin b → Bool) (M : Finset (Fin a × Fin b))
    (c : Fin a ⊕ Fin b → Fin q) (hP : OMA.S_mo_265999.Proper A c)
    (hM : (Finset.univ.filter fun e : Fin a × Fin b => c (Sum.inl e.1) = c (Sum.inr e.2)) = M) :
    Function.Injective (Y265999fwd M c) := by
  rintro (i | ⟨j, hj⟩) (i' | ⟨j', hj'⟩) h <;>
    simp only [Y265999fwd, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hP.1 h]
  · exfalso
    have : (i, j') ∈ M := by rw [← hM]; simp [h]
    exact hj' i this
  · exfalso
    have : (i', j) ∈ M := by rw [← hM]; simp [h.symm]
    exact hj i' this
  · have := hP.2.1 h
    subst this
    rfl

open Classical in
theorem Y265999_bwd_mem {a b q : ℕ} (A : Fin a → Fin b → Bool) (M : Finset (Fin a × Fin b))
    (hMA : ∀ e ∈ M, A e.1 e.2 = true)
    (HM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2)
    (g : Fin a ⊕ {j : Fin b // ∀ i, (i, j) ∉ M} ↪ Fin q) :
    OMA.S_mo_265999.Proper A (Y265999bwd M g) ∧
      (Finset.univ.filter fun e : Fin a × Fin b =>
        Y265999bwd M g (Sum.inl e.1) = Y265999bwd M g (Sum.inr e.2)) = M := by
  have key : ∀ i j, Y265999bwd M g (Sum.inl i) = Y265999bwd M g (Sum.inr j) → (i, j) ∈ M := by
    intro i j h
    by_cases hj : ∃ i', (i', j) ∈ M
    · obtain ⟨i', hi'⟩ := hj
      rw [Y265999_bwd_m HM g hi'] at h
      simp only [Y265999bwd, Sum.elim_inl] at h
      have := g.injective h
      simp only [Sum.inl.injEq] at this
      rw [this]
      exact hi'
    · have hj' : ∀ i', (i', j) ∉ M := fun i' hi' => hj ⟨i', hi'⟩
      rw [Y265999_bwd_u g hj'] at h
      simp only [Y265999bwd, Sum.elim_inl] at h
      exact absurd (g.injective h) (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i i' h
    simp only [Y265999bwd, Sum.elim_inl] at h
    have := g.injective h
    simpa using this
  · intro j j' h
    simp only at h
    by_cases hj : ∃ i, (i, j) ∈ M <;> by_cases hj' : ∃ i, (i, j') ∈ M
    · obtain ⟨i, hi⟩ := hj
      obtain ⟨i', hi'⟩ := hj'
      rw [Y265999_bwd_m HM g hi, Y265999_bwd_m HM g hi'] at h
      have := g.injective h
      simp only [Sum.inl.injEq] at this
      subst this
      exact Y265999_fst HM hi hi'
    · obtain ⟨i, hi⟩ := hj
      have hu : ∀ i', (i', j') ∉ M := fun i' hi' => hj' ⟨i', hi'⟩
      rw [Y265999_bwd_m HM g hi, Y265999_bwd_u g hu] at h
      exact absurd (g.injective h) (by simp)
    · obtain ⟨i', hi'⟩ := hj'
      have hu : ∀ i, (i, j) ∉ M := fun i hi => hj ⟨i, hi⟩
      rw [Y265999_bwd_u g hu, Y265999_bwd_m HM g hi'] at h
      exact absurd (g.injective h) (by simp)
    · have hu : ∀ i, (i, j) ∉ M := fun i hi => hj ⟨i, hi⟩
      have hu' : ∀ i, (i, j') ∉ M := fun i hi => hj' ⟨i, hi⟩
      rw [Y265999_bwd_u g hu, Y265999_bwd_u g hu'] at h
      have := g.injective h
      simpa using this
  · intro i j h
    exact hMA _ (key i j h)
  · ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact key i j
    · intro h
      rw [Y265999_bwd_m HM g h]
      rfl

theorem Y265999_cardU {a b : ℕ} (M : Finset (Fin a × Fin b))
    (HM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) :
    Fintype.card (Fin a ⊕ {j : Fin b // ∀ i, (i, j) ∉ M}) = a + (b - M.card) := by
  classical
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
  have e1 : (Finset.univ.filter fun j : Fin b => ∀ i, (i, j) ∉ M) = (M.image Prod.snd)ᶜ := by
    ext j
    simp [Finset.mem_image]
  have e2 : (M.image Prod.snd).card = M.card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    by_contra hne
    exact (HM e he f hf hne).2 h
  rw [e1, Finset.card_compl, e2, Fintype.card_fin]

open Classical in
theorem Y265999_core {a b q : ℕ} (A : Fin a → Fin b → Bool) (M : Finset (Fin a × Fin b))
    (hMA : ∀ e ∈ M, A e.1 e.2 = true)
    (HM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) :
    (Finset.univ.filter fun c : Fin a ⊕ Fin b → Fin q => OMA.S_mo_265999.Proper A c ∧
      (Finset.univ.filter fun e : Fin a × Fin b => c (Sum.inl e.1) = c (Sum.inr e.2)) = M).card
      = q.descFactorial (a + (b - M.card)) := by
  rw [← Y265999_cardU M HM, ← Fintype.card_fin q, ← Fintype.card_embedding_eq,
    Fintype.card_fin, ← Finset.card_univ]
  refine Finset.card_bij'
    (fun c hc => ⟨Y265999fwd M c, Y265999_fwd_inj A M c (Finset.mem_filter.1 hc).2.1
      (Finset.mem_filter.1 hc).2.2⟩)
    (fun g _ => Y265999bwd M g) ?_ ?_ ?_ ?_
  · intros
    exact Finset.mem_univ _
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Y265999_bwd_mem A M hMA HM g
  · intro c hc
    have hc2 := (Finset.mem_filter.1 hc).2.2
    funext x
    rcases x with i | j
    · rfl
    · by_cases hj : ∃ i, (i, j) ∈ M
      · obtain ⟨i, hi⟩ := hj
        rw [Y265999_bwd_m HM _ hi]
        simp only [Function.Embedding.coeFn_mk, Y265999fwd, Sum.elim_inl]
        rw [← hc2] at hi
        simpa using hi
      · have hu : ∀ i, (i, j) ∉ M := fun i hi => hj ⟨i, hi⟩
        rw [Y265999_bwd_u _ hu]
        rfl
  · intro g _
    ext x
    rcases x with i | ⟨j, hj⟩
    · rfl
    · simp only [Function.Embedding.coeFn_mk, Y265999fwd, Sum.elim_inr]
      rw [Y265999_bwd_u _ hj]

open Classical in
theorem Y265999_part1 {a b q : ℕ} (A : Fin a → Fin b → Bool) :
    OMA.S_mo_265999.coloringCount A q =
      ∑ k ∈ Finset.range (min a b + 1),
        OMA.S_mo_265999.matchingCount A k * q.descFactorial (a + b - k) := by
  unfold OMA.S_mo_265999.coloringCount
  have H : ∀ c ∈ (Finset.univ.filter (OMA.S_mo_265999.Proper (q := q) A)),
      (Finset.univ.filter fun e : Fin a × Fin b => c (Sum.inl e.1) = c (Sum.inr e.2)) ∈
        ((Finset.univ : Finset (Fin a × Fin b)).powerset.filter fun M =>
          (∀ e ∈ M, A e.1 e.2 = true) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) := by
    intro c hc
    have hP := (Finset.mem_filter.1 hc).2
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_univ]
    refine ⟨fun e he => hP.2.2 _ _ he, fun e he f hf hne => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
    · apply hne
      have : e.2 = f.2 := hP.2.1 (show c (Sum.inr e.2) = c (Sum.inr f.2) by rw [← he, h1, hf])
      exact Prod.ext h1 this
    · apply hne
      have : e.1 = f.1 := hP.1 (show c (Sum.inl e.1) = c (Sum.inl f.1) by rw [he, hf, h2])
      exact Prod.ext this h2
  rw [Finset.card_eq_sum_card_fiberwise H]
  have step : ∀ M ∈ ((Finset.univ : Finset (Fin a × Fin b)).powerset.filter fun M =>
          (∀ e ∈ M, A e.1 e.2 = true) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2),
      ((Finset.univ.filter (OMA.S_mo_265999.Proper (q := q) A)).filter fun c =>
        (Finset.univ.filter fun e : Fin a × Fin b => c (Sum.inl e.1) = c (Sum.inr e.2)) = M).card
        = q.descFactorial (a + (b - M.card)) := by
    intro M hM
    have hM' := (Finset.mem_filter.1 hM).2
    rw [Finset.filter_filter]
    exact Y265999_core A M hM'.1 hM'.2
  rw [Finset.sum_congr rfl step]
  have hmaps : ∀ M ∈ ((Finset.univ : Finset (Fin a × Fin b)).powerset.filter fun M =>
          (∀ e ∈ M, A e.1 e.2 = true) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2),
      M.card ∈ Finset.range (min a b + 1) := by
    intro M hM
    have HM := (Finset.mem_filter.1 hM).2.2
    have h1 : M.card ≤ (Finset.univ : Finset (Fin a)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro x _
        simp
      · intro e he f hf h
        by_contra hne
        exact (HM e he f hf hne).1 h
    have h2 : M.card ≤ (Finset.univ : Finset (Fin b)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro x _
        simp
      · intro e he f hf h
        by_contra hne
        exact (HM e he f hf hne).2 h
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (by intro M hM; exact hmaps M hM)]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.sum_congr rfl (fun M hM => by rw [(Finset.mem_filter.1 hM).2]), Finset.sum_const,
    smul_eq_mul]
  rw [Finset.mem_range] at hk
  have hkb : a + (b - k) = a + b - k := by omega
  rw [hkb]
  congr 1
  unfold OMA.S_mo_265999.matchingCount
  congr 1
  ext M
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  tauto

open Classical in
theorem Y265999_perm {n : ℕ} (A : Fin n → Fin n → Bool) :
    OMA.S_mo_265999.matchingCount A n = OMA.S_mo_265999.permanent A := by
  unfold OMA.S_mo_265999.matchingCount OMA.S_mo_265999.permanent
  symm
  apply Finset.card_bij (fun σ _ => Finset.univ.image (fun i => (i, σ i)))
  · intro σ hσ
    have hσ' := (Finset.mem_filter.1 hσ).2
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h), Finset.card_univ,
        Fintype.card_fin]
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
      exact hσ' i
    · intro e he f hf hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hf
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      exact ⟨hij, fun h => hij (σ.injective h)⟩
  · intro σ _ τ _ h
    ext i
    have hm : (i, σ i) ∈ Finset.univ.image (fun i => (i, τ i)) :=
      h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hm
    simp only [Prod.mk.injEq] at hj
    obtain ⟨rfl, h2⟩ := hj
    rw [h2]
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hM
    obtain ⟨hcard, hA, HM⟩ := hM
    have himg : M.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (fun e he f hf h => by
        by_contra hne; exact (HM e he f hf hne).1 h), hcard, Fintype.card_fin]
    have hex : ∀ i, ∃ j, (i, j) ∈ M := by
      intro i
      have : i ∈ M.image Prod.fst := himg ▸ Finset.mem_univ i
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 this
      exact ⟨e.2, he⟩
    choose f hf using hex
    have finj : Function.Injective f := by
      intro i i' h
      exact Y265999_snd HM (hf i) (by rw [h]; exact hf i')
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun i => hA _ (hf i)⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
        exact hf i
      · rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h), Finset.card_univ,
          Fintype.card_fin, hcard]

theorem Y265999_part2 {n : ℕ} (A : Fin n → Fin n → Bool) :
    OMA.S_mo_265999.coloringCount A n = n.factorial * OMA.S_mo_265999.permanent A := by
  have hz : ∀ k ∈ Finset.range n,
      OMA.S_mo_265999.matchingCount A k * n.descFactorial (n + n - k) = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [(Nat.descFactorial_eq_zero_iff_lt).2 (by omega), mul_zero]
  rw [Y265999_part1, min_self, Finset.sum_range_succ, Finset.sum_eq_zero hz, zero_add,
    Y265999_perm, show n + n - n = n by omega, Nat.descFactorial_self, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_265999.main :=
  ⟨fun _ _ _ A => Y265999_part1 A, fun _ A => Y265999_part2 A⟩
