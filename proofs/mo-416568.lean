import OMAStatements.S_mo_416568

-- Problem: Mutual benefits of coding theory and the reconstruction conjecture
-- Upstream: formal-conjectures statements/mo-416568.lean:0 (declaration OMA.S_mo_416568.main)
-- Credit: @LeGenAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Part (i) of the target and the gluing lemma for part (ii). -/

namespace OMA.P416568

open OMA.S_mo_416568

/-! ### Words and graph isomorphisms -/

lemma code_eq_one_iff {n : ℕ} (G : Graph n) (i j : Fin n) : code G i j = 1 ↔ G.Adj i j := by
  unfold code
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j
  · simp [h]
  · simp only [h, if_false, iff_false]
    decide

lemma code_eq_code_iff {n m : ℕ} (G : Graph n) (G' : Graph m) (i j : Fin n) (i' j' : Fin m) :
    code G i j = code G' i' j' ↔ (G.Adj i j ↔ G'.Adj i' j') := by
  have key : ∀ x y : ZMod 2, x = y ↔ (x = 1 ↔ y = 1) := by decide
  rw [key, code_eq_one_iff, code_eq_one_iff]

lemma iso_of_receives {n : ℕ} {G G' : Graph (n + 1)} {v v' : Fin (n + 1)} {W : Word n}
    (h : Receives G v W) (h' : Receives G' v' W) : Nonempty (card G v ≃g card G' v') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨⟨e.symm.trans e', fun {x y} => ?_⟩⟩
  have h1 := he (e.symm x) (e.symm y)
  rw [he' (e.symm x) (e.symm y), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    code_eq_code_iff] at h1
  simpa [Equiv.trans_apply] using h1

theorem part_one (n : ℕ) :
    DeckDetermines n ↔
      ∃ decode : (Fin (n + 1) → Word n) → Graph (n + 1),
        ∀ G W, FullTransmission G W → Nonempty (decode W ≃g G) := by
  classical
  constructor
  · intro hD
    refine ⟨fun W => if h : ∃ G, FullTransmission G W then h.choose else ⊥, ?_⟩
    intro G W hG
    have h : ∃ G, FullTransmission G W := ⟨G, hG⟩
    simp only [dif_pos h]
    obtain ⟨o0, h0⟩ := h.choose_spec
    obtain ⟨o, ho⟩ := hG
    apply hD
    refine ⟨o0.symm.trans o, fun v => ?_⟩
    have := iso_of_receives (h0 (o0.symm v)) (ho (o0.symm v))
    simpa using this
  · rintro ⟨decode, hdec⟩ G H ⟨e, he⟩
    let ψ : ∀ v, card G v ≃g card H (e v) := fun v => (he v).some
    let W : Fin (n + 1) → Word n := fun v => code (card G v)
    have hG : FullTransmission G W := ⟨1, fun i => ⟨1, fun a b => rfl⟩⟩
    have hH : FullTransmission H W := by
      refine ⟨e, fun i => ⟨(ψ i).toEquiv, fun a b => ?_⟩⟩
      rw [code_eq_code_iff]
      exact ((ψ i).map_rel_iff).symm
    obtain ⟨g1⟩ := hdec G W hG
    obtain ⟨g2⟩ := hdec H W hH
    exact ⟨g1.symm.trans g2⟩

/-! ### Gluing card isomorphisms -/

/-- `G` is rigid on double deletions: every isomorphism from the subgraph induced on the
complement of two vertices onto another induced subgraph is the identity. -/
def Rigid {N : ℕ} (G : SimpleGraph (Fin N)) : Prop :=
  ∀ (a b : Fin N) (τ : Fin N → Fin N), a ≠ b →
    (∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → τ x = τ y → x = y) →
    (∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (G.Adj x y ↔ G.Adj (τ x) (τ y))) →
    ∀ x, x ≠ a → x ≠ b → τ x = x

/-- A card isomorphism extends to a permutation of all vertices. -/
lemma extend_iso {n : ℕ} {G H : Graph (n + 1)} {u v : Fin (n + 1)} (φ : card G u ≃g card H v) :
    ∃ Φ : Equiv.Perm (Fin (n + 1)), Φ u = v ∧
      ∀ x y, x ≠ u → y ≠ u → (G.Adj x y ↔ H.Adj (Φ x) (Φ y)) := by
  let f : Fin (n + 1) → Fin (n + 1) :=
    Fin.insertNth (α := fun _ => Fin (n + 1)) u v (fun z => v.succAbove (φ z))
  have fu : f u = v := Fin.insertNth_apply_same _ _ _
  have fs : ∀ z, f (u.succAbove z) = v.succAbove (φ z) := fun z => Fin.insertNth_apply_succAbove _ _ _ _
  have finj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = u
    · by_cases hy : y = u
      · rw [hx, hy]
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hy
        rw [hx, fu, fs] at hxy
        exact absurd hxy.symm (Fin.succAbove_ne _ _)
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hx
      by_cases hy : y = u
      · rw [hy, fu, fs] at hxy
        exact absurd hxy (Fin.succAbove_ne _ _)
      · obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hy
        rw [fs, fs] at hxy
        rw [φ.injective (Fin.succAbove_right_injective hxy)]
  refine ⟨Equiv.ofBijective f finj.bijective_of_finite, fu, fun x y hx hy => ?_⟩
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hx
  obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hy
  simp only [Equiv.ofBijective_apply, fs]
  exact (φ.map_rel_iff (a := z) (b := w)).symm

lemma perm_eq_of_rigid {N : ℕ} {G H : SimpleGraph (Fin N)} (hG : Rigid G)
    {Φ Ψ : Equiv.Perm (Fin N)} {u u' v v' : Fin N} (huu : u ≠ u') (hvv : v ≠ v')
    (hΦ : Φ u = v) (hΦa : ∀ x y, x ≠ u → y ≠ u → (G.Adj x y ↔ H.Adj (Φ x) (Φ y)))
    (hΨ : Ψ u' = v') (hΨa : ∀ x y, x ≠ u' → y ≠ u' → (G.Adj x y ↔ H.Adj (Ψ x) (Ψ y))) :
    Φ = Ψ := by
  set w := Ψ.symm v with hw
  have hΨw : Ψ w = v := by rw [hw, Equiv.apply_symm_apply]
  have hab : u' ≠ w := by
    intro h
    apply hvv
    rw [← hΨ, h, hΨw]
  have hne : ∀ x, x ≠ w → Φ.symm (Ψ x) ≠ u := by
    intro x hx h
    apply hx
    have : Ψ x = v := by rw [← hΦ, ← h, Equiv.apply_symm_apply]
    rw [hw, ← this, Equiv.symm_apply_apply]
  have key := hG u' w (fun x => Φ.symm (Ψ x)) hab
    (fun x y _ _ _ _ hxy => Ψ.injective (Φ.symm.injective hxy))
    (fun x y hx1 hx2 hy1 hy2 => by
      rw [hΨa x y hx1 hy1, hΦa _ _ (hne x hx2) (hne y hy2), Equiv.apply_symm_apply,
        Equiv.apply_symm_apply])
  have agree : ∀ x, x ≠ u' → x ≠ w → Ψ x = Φ x := fun x h1 h2 =>
    (Equiv.symm_apply_eq _).1 (key x h1 h2)
  have huw : u = w := by
    by_contra h
    have := agree u huu h
    rw [hΦ] at this
    exact h (by rw [hw, ← this, Equiv.symm_apply_apply])
  have agree' : ∀ x, x ≠ u' → Ψ x = Φ x := by
    intro x hx
    by_cases h : x = w
    · rw [h, hΨw, ← huw, hΦ]
    · exact agree x hx h
  refine Equiv.ext fun x => ?_
  by_cases hx : x = u'
  · subst hx
    set y := Ψ.symm (Φ x) with hy
    have hΨy : Ψ y = Φ x := by rw [hy, Equiv.apply_symm_apply]
    by_cases h : y = x
    · rw [← hΨy, h]
    · have := agree' y h
      rw [hΨy] at this
      exact absurd (Φ.injective this).symm h
  · exact (agree' x hx).symm

lemma anyThree_of_rigid {n : ℕ} {G : Graph (n + 1)} (hG : Rigid G) : AnyThreeDetermine G := by
  intro H u v h
  obtain ⟨Φ0, h0, h0a⟩ := extend_iso (h 0).some
  obtain ⟨Φ1, h1, h1a⟩ := extend_iso (h 1).some
  obtain ⟨Φ2, h2, h2a⟩ := extend_iso (h 2).some
  have hu01 : u 0 ≠ u 1 := u.injective.ne (by decide)
  have hu02 : u 0 ≠ u 2 := u.injective.ne (by decide)
  have hu12 : u 1 ≠ u 2 := u.injective.ne (by decide)
  have e01 : Φ0 = Φ1 :=
    perm_eq_of_rigid hG hu01 (v.injective.ne (by decide)) h0 h0a h1 h1a
  have e02 : Φ0 = Φ2 :=
    perm_eq_of_rigid hG hu02 (v.injective.ne (by decide)) h0 h0a h2 h2a
  refine ⟨⟨Φ0, fun {x y} => ?_⟩⟩
  by_cases A : x ≠ u 0 ∧ y ≠ u 0
  · exact (h0a x y A.1 A.2).symm
  by_cases B : x ≠ u 1 ∧ y ≠ u 1
  · rw [e01]
    exact (h1a x y B.1 B.2).symm
  have C : x ≠ u 2 ∧ y ≠ u 2 := by
    simp only [not_and_or, not_not] at A B
    constructor
    · rintro rfl
      rcases A with hA | hA
      · exact hu02 hA.symm
      rcases B with hB | hB
      · exact hu12 hB.symm
      exact hu01 (hA.symm.trans hB)
    · rintro rfl
      rcases A with hA | hA
      · rcases B with hB | hB
        · exact hu01 (hA.symm.trans hB)
        · exact hu12 hB.symm
      · exact hu02 hA.symm
  rw [e02]
  exact (h2a x y C.1 C.2).symm

end OMA.P416568

/-! ### Counting graphs that are not rigid -/

namespace OMA.P416568

open Finset

variable {N : ℕ}

/-- Flip the adjacency of `G` on the pairs in `T`. -/
def flipG (G : SimpleGraph (Fin N)) (T : Finset (Sym2 (Fin N))) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ (G.Adj x y ↔ s(x, y) ∉ T)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap, G.adj_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma mem_edgeSet_flipG (G : SimpleGraph (Fin N)) (T : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N))
    (he : ¬ e.IsDiag) : e ∈ (flipG G T).edgeSet ↔ (e ∈ G.edgeSet ↔ e ∉ T) := by
  induction e using Sym2.ind with
  | h x y =>
    rw [Sym2.mk_isDiag_iff] at he
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    change (x ≠ y ∧ (G.Adj x y ↔ s(x, y) ∉ T)) ↔ _
    exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩

/-- Independent constraints halve the number of graphs, once per constraint. -/
lemma card_mul_pow_le (S : Finset (SimpleGraph (Fin N))) (P : Finset (Sym2 (Fin N)))
    (π : Sym2 (Fin N) → Sym2 (Fin N))
    (hPdiag : ∀ p ∈ P, ¬ p.IsDiag) (hπdiag : ∀ p ∈ P, ¬ (π p).IsDiag)
    (hπinj : Set.InjOn π P) (hdisj : ∀ p ∈ P, ∀ q ∈ P, π p ≠ q)
    (hcon : ∀ G ∈ S, ∀ p ∈ P, (p ∈ G.edgeSet ↔ π p ∈ G.edgeSet)) :
    S.card * 2 ^ P.card ≤ Fintype.card (SimpleGraph (Fin N)) := by
  classical
  set Q := P.image π with hQ
  have hQcard : Q.card = P.card := card_image_of_injOn hπinj
  have hQdiag : ∀ e ∈ Q, ¬ e.IsDiag := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact hπdiag p hp
  have hPQ : ∀ p ∈ P, p ∉ Q := by
    intro p hp hq
    obtain ⟨p', hp', hpp⟩ := mem_image.1 hq
    exact hdisj p' hp' p hp hpp
  rw [← hQcard, ← card_powerset, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun GT => flipG GT.1 GT.2) (by intro x _; exact mem_univ _) ?_
  rintro ⟨G, T⟩ hGT ⟨G', T'⟩ hGT' hF
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset] at hGT hGT'
  simp only at hF
  have hmem : ∀ e, ¬ e.IsDiag → ((e ∈ G.edgeSet ↔ e ∉ T) ↔ (e ∈ G'.edgeSet ↔ e ∉ T')) := by
    intro e he
    rw [← mem_edgeSet_flipG G T e he, ← mem_edgeSet_flipG G' T' e he, hF]
  have hnotQ : ∀ e, ¬ e.IsDiag → e ∉ Q → (e ∈ G.edgeSet ↔ e ∈ G'.edgeSet) := by
    intro e he hq
    have h1 : e ∉ T := fun h => hq (hGT.2 h)
    have h2 : e ∉ T' := fun h => hq (hGT'.2 h)
    have := hmem e he
    tauto
  have hGG : G = G' := by
    apply SimpleGraph.edgeSet_inj.1
    ext e
    by_cases he : e.IsDiag
    · constructor <;> intro h
      · exact absurd he (SimpleGraph.not_isDiag_of_mem_edgeSet _ h)
      · exact absurd he (SimpleGraph.not_isDiag_of_mem_edgeSet _ h)
    by_cases hq : e ∈ Q
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      rw [← hcon G hGT.1 p hp, ← hcon G' hGT'.1 p hp]
      exact hnotQ p (hPdiag p hp) (hPQ p hp)
    · exact hnotQ e he hq
  subst hGG
  have hTT : T = T' := by
    ext e
    by_cases he : e.IsDiag
    · constructor <;> intro h
      · exact absurd he (hQdiag e (hGT.2 h))
      · exact absurd he (hQdiag e (hGT'.2 h))
    have := hmem e he
    tauto
  rw [hTT]

/-- A set of moved points contains a third that `τ` maps outside itself. -/
lemma exists_indep (τ : Fin N → Fin N) :
    ∀ A : Finset (Fin N), (∀ x ∈ A, τ x ≠ x) → Set.InjOn τ A →
      ∃ M ⊆ A, (∀ x ∈ M, τ x ∉ M) ∧ A.card ≤ 3 * M.card := by
  classical
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hmove hinj
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, subset_refl _, by simp, by simp⟩
    set R : Finset (Fin N) := {x, τ x} ∪ A.filter (fun y => τ y = x) with hR
    set A' := A \ R with hA'
    have hRcard : R.card ≤ 3 := by
      have h1 : (A.filter (fun y => τ y = x)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro y hy z hz
        simp only [mem_filter] at hy hz
        exact hinj hy.1 hz.1 (hy.2.trans hz.2.symm)
      calc R.card ≤ ({x, τ x} : Finset _).card + (A.filter (fun y => τ y = x)).card :=
            card_union_le _ _
        _ ≤ 2 + 1 := add_le_add card_le_two h1
    have hxR : x ∈ R := by simp [hR]
    have hτxR : τ x ∈ R := by simp [hR]
    have hsub : A' ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      have := h hx
      simp only [hA', mem_sdiff] at this
      exact this.2 hxR
    obtain ⟨M, hMA', hMind, hMcard⟩ := ih A' hsub (fun y hy => hmove y (sdiff_subset hy))
      (hinj.mono (by intro y hy; exact sdiff_subset hy))
    have hxM : x ∉ M := fun h => by
      have := hMA' h
      simp only [hA', mem_sdiff] at this
      exact this.2 hxR
    refine ⟨insert x M, insert_subset hx (hMA'.trans sdiff_subset), ?_, ?_⟩
    · intro y hy
      rw [mem_insert] at hy ⊢
      rcases hy with rfl | hy
      · rintro (h | h)
        · exact hmove _ hx h
        · have := hMA' h
          simp only [hA', mem_sdiff] at this
          exact this.2 hτxR
      · rintro (h | h)
        · have hyA' := hMA' hy
          simp only [hA', mem_sdiff] at hyA'
          exact hyA'.2 (by simp [hR, hyA'.1, h])
        · exact hMind y hy h
    · rw [card_insert_of_notMem hxM]
      have : A.card ≤ A'.card + R.card := card_le_card_sdiff_add_card
      omega

/-- The rigidity hypothesis on a map `τ` and two deleted vertices. -/
def IsoOff (G : SimpleGraph (Fin N)) (a b : Fin N) (τ : Fin N → Fin N) : Prop :=
  ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (G.Adj x y ↔ G.Adj (τ x) (τ y))

def InjOff (a b : Fin N) (τ : Fin N → Fin N) : Prop :=
  ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → τ x = τ y → x = y

/-- Many independent constraints for a map moving the points of `Mv`. -/
lemma exists_P (a b : Fin N) (τ : Fin N → Fin N) (hab : a ≠ b) (hinj : InjOff a b τ)
    (Mv : Finset (Fin N)) (hMv : ∀ x ∈ Mv, τ x ≠ x ∧ x ≠ a ∧ x ≠ b) :
    ∃ P : Finset (Sym2 (Fin N)), (∀ p ∈ P, ¬ p.IsDiag) ∧ (∀ p ∈ P, ¬ (Sym2.map τ p).IsDiag) ∧
      Set.InjOn (Sym2.map τ) P ∧ (∀ p ∈ P, ∀ q ∈ P, Sym2.map τ p ≠ q) ∧
      (∀ G : SimpleGraph (Fin N), IsoOff G a b τ →
        ∀ p ∈ P, (p ∈ G.edgeSet ↔ Sym2.map τ p ∈ G.edgeSet)) ∧
      Mv.card * (N - 6) ≤ 9 * P.card := by
  classical
  set S : Finset (Fin N) := univ \ {a, b} with hS
  have hmemS : ∀ x, x ∈ S ↔ x ≠ a ∧ x ≠ b := by
    intro x
    simp [hS]
  have hScard : S.card + 2 = N := by
    have h1 : S.card = (univ : Finset (Fin N)).card - ({a, b} : Finset (Fin N)).card :=
      card_sdiff_of_subset (subset_univ _)
    have h2 : ({a, b} : Finset (Fin N)).card = 2 := card_pair hab
    have h3 : ({a, b} : Finset (Fin N)).card ≤ (univ : Finset (Fin N)).card := card_le_univ _
    rw [card_univ, Fintype.card_fin] at h1 h3
    omega
  have hMvS : Mv ⊆ S := fun x hx => (hmemS x).2 ⟨(hMv x hx).2.1, (hMv x hx).2.2⟩
  have hinjS : Set.InjOn τ S := by
    intro x hx y hy hxy
    rw [mem_coe, hmemS] at hx hy
    exact hinj x y hx.1 hx.2 hy.1 hy.2 hxy
  obtain ⟨M, hMMv, hMind, hMcard⟩ :=
    exists_indep τ Mv (fun x hx => (hMv x hx).1) (hinjS.mono (by intro x hx; exact hMvS hx))
  set t := (Mv.card + 2) / 3 with ht
  have htM : t ≤ M.card := by omega
  obtain ⟨M2, hM2M, hM2card⟩ := exists_subset_card_eq htM
  have hM2S : M2 ⊆ S := hM2M.trans (hMMv.trans hMvS)
  have hM2ind : ∀ x ∈ M2, τ x ∉ M2 := fun x hx h => hMind x (hM2M hx) (hM2M h)
  set Pre := S.filter (fun c => τ c ∈ M2) with hPre
  have hPrecard : Pre.card ≤ M2.card := by
    refine card_le_card_of_injOn τ (by intro c hc; exact (mem_filter.1 hc).2) ?_
    intro x hx y hy hxy
    exact hinjS (mem_filter.1 hx).1 (mem_filter.1 hy).1 hxy
  set C := S \ (M2 ∪ Pre) with hC
  have hCcard : S.card ≤ C.card + M2.card + Pre.card := by
    have h1 : S.card ≤ C.card + (M2 ∪ Pre).card := card_le_card_sdiff_add_card
    have h2 : (M2 ∪ Pre).card ≤ M2.card + Pre.card := card_union_le _ _
    omega
  have hCS : ∀ c ∈ C, c ∈ S ∧ c ∉ M2 ∧ τ c ∉ M2 := by
    intro c hc
    simp only [hC, hPre, mem_sdiff, mem_union, mem_filter, not_or] at hc
    exact ⟨hc.1, hc.2.1, fun h => hc.2.2 ⟨hc.1, h⟩⟩
  have hne : ∀ x ∈ M2, ∀ c ∈ C, x ≠ c := fun x hx c hc h => (hCS c hc).2.1 (h ▸ hx)
  have hτne : ∀ x ∈ M2, ∀ c ∈ C, τ x ≠ τ c := fun x hx c hc h =>
    hne x hx c hc (hinjS (hM2S hx) (hCS c hc).1 h)
  set P := (M2 ×ˢ C).image (fun q => s(q.1, q.2)) with hP
  have hPmem : ∀ p ∈ P, ∃ x ∈ M2, ∃ c ∈ C, p = s(x, c) := by
    intro p hp
    obtain ⟨⟨x, c⟩, hxc, rfl⟩ := mem_image.1 hp
    rw [mem_product] at hxc
    exact ⟨x, hxc.1, c, hxc.2, rfl⟩
  have hPcard : P.card = M2.card * C.card := by
    rw [hP, card_image_of_injOn, card_product]
    rintro ⟨x, c⟩ hxc ⟨x', c'⟩ hxc' h
    simp only [coe_product, Set.mem_prod, mem_coe] at hxc hxc'
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [h1, h2]
    · exact absurd h1 (hne x hxc.1 c' hxc'.2)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, c, hc, rfl⟩ := hPmem p hp
    rw [Sym2.mk_isDiag_iff]
    exact hne x hx c hc
  · intro p hp
    obtain ⟨x, hx, c, hc, rfl⟩ := hPmem p hp
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact hτne x hx c hc
  · intro p hp q hq h
    obtain ⟨x, hx, c, hc, rfl⟩ := hPmem p (mem_coe.1 hp)
    obtain ⟨x', hx', c', hc', rfl⟩ := hPmem q (mem_coe.1 hq)
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [hinjS (hM2S hx) (hM2S hx') h1, hinjS (hCS c hc).1 (hCS c' hc').1 h2]
    · exact absurd h1 (hτne x hx c' hc')
  · intro p hp q hq h
    obtain ⟨x, hx, c, hc, rfl⟩ := hPmem p hp
    obtain ⟨x', hx', c', hc', rfl⟩ := hPmem q hq
    rw [Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hM2ind x hx (h1 ▸ hx')
    · exact (hCS c hc).2.2 (h2 ▸ hx')
  · intro G hG p hp
    obtain ⟨x, hx, c, hc, rfl⟩ := hPmem p hp
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    have hxS := (hmemS x).1 (hM2S hx)
    have hcS := (hmemS c).1 (hCS c hc).1
    exact hG x c hxS.1 hxS.2 hcS.1 hcS.2
  · have hMvS' : Mv.card ≤ S.card := card_le_card hMvS
    have h3t : Mv.card ≤ 3 * t := by omega
    have h3t' : 3 * t ≤ Mv.card + 2 := by omega
    have h3c : N - 6 ≤ 3 * C.card := by omega
    rw [hPcard, hM2card]
    calc Mv.card * (N - 6) ≤ (3 * t) * (3 * C.card) := Nat.mul_le_mul h3t h3c
      _ = 9 * (t * C.card) := by ring

/-- Maps that fix every point outside `Mv`. -/
lemma card_fixOutside_le (Mv : Finset (Fin N)) :
    (univ.filter (fun τ : Fin N → Fin N => ∀ x ∉ Mv, τ x = x)).card ≤ N ^ Mv.card := by
  classical
  have h : (univ : Finset (Mv → Fin N)).card = N ^ Mv.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [← h]
  refine card_le_card_of_injOn (fun τ x => τ x) (by intro x _; exact mem_univ _) ?_
  intro τ hτ τ' hτ' hττ
  simp only [coe_filter, mem_univ, true_and] at hτ hτ'
  funext x
  by_cases hx : x ∈ Mv
  · exact congrFun hττ ⟨x, hx⟩
  · rw [hτ x hx, hτ' x hx]

end OMA.P416568

/-! ### The union bound and the limit -/

namespace OMA.P416568

open Finset Filter
open scoped Topology

variable {N : ℕ}

/-- The constant `2 ^ (-1/9)`. -/
noncomputable def cc : ℝ := (1 / 2 : ℝ) ^ ((9 : ℕ) : ℝ)⁻¹

lemma cc_pos : 0 < cc := Real.rpow_pos_of_pos (by norm_num) _

lemma cc_lt_one : cc < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

lemma cc_pow_nine : cc ^ 9 = 1 / 2 := Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

/-- Graphs violating rigidity through the deleted pair `a, b` and a map `τ` moving `Mv`. -/
noncomputable def Bad4 (a b : Fin N) (Mv : Finset (Fin N)) (τ : Fin N → Fin N) :
    Finset (SimpleGraph (Fin N)) := by
  classical
  exact univ.filter (fun G => a ≠ b ∧ InjOff a b τ ∧ (∀ x ∈ Mv, τ x ≠ x ∧ x ≠ a ∧ x ≠ b) ∧
    IsoOff G a b τ)

lemma card_Bad4_le (a b : Fin N) (Mv : Finset (Fin N)) (τ : Fin N → Fin N) :
    ((Bad4 a b Mv τ).card : ℝ) ≤
      (Fintype.card (SimpleGraph (Fin N)) : ℝ) * (cc ^ (N - 6)) ^ Mv.card := by
  classical
  by_cases hc : a ≠ b ∧ InjOff a b τ ∧ (∀ x ∈ Mv, τ x ≠ x ∧ x ≠ a ∧ x ≠ b)
  · obtain ⟨hab, hinj, hMv⟩ := hc
    obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := exists_P a b τ hab hinj Mv hMv
    have key := card_mul_pow_le (Bad4 a b Mv τ) P (Sym2.map τ) h1 h2 h3 h4
      (fun G hG p hp => h5 G (by unfold Bad4 at hG; exact (mem_filter.1 hG).2.2.2.2) p hp)
    have hkey : ((Bad4 a b Mv τ).card : ℝ) * 2 ^ P.card ≤ Fintype.card (SimpleGraph (Fin N)) := by
      exact_mod_cast key
    have hpow : (1 / 2 : ℝ) ^ P.card ≤ (cc ^ (N - 6)) ^ Mv.card := by
      rw [← cc_pow_nine, ← pow_mul, ← pow_mul]
      apply pow_le_pow_of_le_one cc_pos.le cc_lt_one.le
      rw [Nat.mul_comm]
      exact h6
    calc ((Bad4 a b Mv τ).card : ℝ)
        = (Bad4 a b Mv τ).card * 2 ^ P.card * (1 / 2) ^ P.card := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ Fintype.card (SimpleGraph (Fin N)) * (1 / 2) ^ P.card := by gcongr
      _ ≤ _ := by gcongr
  · have : Bad4 a b Mv τ = ∅ := by
      unfold Bad4
      apply filter_false_of_mem
      intro G _ hG
      exact hc ⟨hG.1, hG.2.1, hG.2.2.1⟩
    rw [this, card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (pow_nonneg cc_pos.le _) _)

lemma not_rigid_mem (G : SimpleGraph (Fin N)) (hG : ¬ Rigid G) :
    ∃ a b : Fin N, ∃ Mv ∈ (univ : Finset (Fin N)).powerset.erase ∅,
      ∃ τ ∈ univ.filter (fun τ : Fin N → Fin N => ∀ x ∉ Mv, τ x = x), G ∈ Bad4 a b Mv τ := by
  classical
  unfold Rigid at hG
  push Not at hG
  obtain ⟨a, b, τ, hab, hinj, hiso, x, hxa, hxb, hx⟩ := hG
  set Mv : Finset (Fin N) := univ.filter (fun y => y ≠ a ∧ y ≠ b ∧ τ y ≠ y) with hMv
  set τ' : Fin N → Fin N := fun y => if y = a ∨ y = b then y else τ y with hτ'
  have hτ'eq : ∀ y, y ≠ a → y ≠ b → τ' y = τ y := by
    intro y h1 h2
    simp [hτ', h1, h2]
  refine ⟨a, b, Mv, ?_, τ', ?_, ?_⟩
  · rw [mem_erase, mem_powerset]
    refine ⟨?_, subset_univ _⟩
    intro h
    have : x ∈ Mv := by simp [hMv, hxa, hxb, hx]
    rw [h] at this
    simp at this
  · rw [mem_filter]
    refine ⟨mem_univ _, fun y hy => ?_⟩
    by_cases h : y = a ∨ y = b
    · simp [hτ', h]
    · push Not at h
      rw [hτ'eq y h.1 h.2]
      by_contra hne
      exact hy (by simp [hMv, h.1, h.2, hne])
  · unfold Bad4
    rw [mem_filter]
    refine ⟨mem_univ _, hab, ?_, ?_, ?_⟩
    · intro y z hy1 hy2 hz1 hz2 h
      rw [hτ'eq y hy1 hy2, hτ'eq z hz1 hz2] at h
      exact hinj y z hy1 hy2 hz1 hz2 h
    · intro y hy
      simp only [hMv, mem_filter, mem_univ, true_and] at hy
      exact ⟨by rw [hτ'eq y hy.1 hy.2.1]; exact hy.2.2, hy.1, hy.2.1⟩
    · intro y z hy1 hy2 hz1 hz2
      rw [hτ'eq y hy1 hy2, hτ'eq z hz1 hz2]
      exact hiso y z hy1 hy2 hz1 hz2

open Classical in
lemma card_not_rigid_le :
    ((univ.filter (fun G : SimpleGraph (Fin N) => ¬ Rigid G)).card : ℝ) ≤
      (Fintype.card (SimpleGraph (Fin N)) : ℝ) *
        ((N : ℝ) ^ 2 * (((N : ℝ) * cc ^ (N - 6) + 1) ^ N - 1)) := by
  classical
  set T : Finset (Fin N) → Finset (Fin N → Fin N) :=
    fun Mv => univ.filter (fun τ : Fin N → Fin N => ∀ x ∉ Mv, τ x = x) with hT
  set I : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powerset.erase ∅ with hI
  set cardG : ℝ := (Fintype.card (SimpleGraph (Fin N)) : ℝ) with hcardG
  have hsub : univ.filter (fun G : SimpleGraph (Fin N) => ¬ Rigid G) ⊆
      univ.biUnion (fun a => univ.biUnion (fun b =>
        I.biUnion (fun Mv => (T Mv).biUnion (fun τ => Bad4 a b Mv τ)))) := by
    intro G hG
    rw [mem_filter] at hG
    obtain ⟨a, b, Mv, hMv, τ, hτ, hmem⟩ := not_rigid_mem G hG.2
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨a, b, Mv, hMv, τ, hτ, hmem⟩
  have hchain : (univ.filter (fun G : SimpleGraph (Fin N) => ¬ Rigid G)).card ≤
      ∑ a : Fin N, ∑ b : Fin N, ∑ Mv ∈ I, ∑ τ ∈ T Mv, (Bad4 a b Mv τ).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun a _ =>
      card_biUnion_le.trans (sum_le_sum fun b _ =>
        card_biUnion_le.trans (sum_le_sum fun Mv _ => card_biUnion_le))))
  have hstep : ∀ a b : Fin N, ∀ Mv ∈ I,
      (∑ τ ∈ T Mv, ((Bad4 a b Mv τ).card : ℝ)) ≤ cardG * ((N : ℝ) * cc ^ (N - 6)) ^ Mv.card := by
    intro a b Mv _
    calc (∑ τ ∈ T Mv, ((Bad4 a b Mv τ).card : ℝ))
        ≤ ∑ τ ∈ T Mv, cardG * (cc ^ (N - 6)) ^ Mv.card :=
          sum_le_sum fun τ _ => card_Bad4_le a b Mv τ
      _ = (T Mv).card * (cardG * (cc ^ (N - 6)) ^ Mv.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ Mv.card * (cardG * (cc ^ (N - 6)) ^ Mv.card) := by
          gcongr
          · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (pow_nonneg cc_pos.le _) _)
          · exact_mod_cast card_fixOutside_le Mv
      _ = cardG * ((N : ℝ) * cc ^ (N - 6)) ^ Mv.card := by rw [mul_pow]; ring
  have hsumMv : ∑ Mv ∈ I, ((N : ℝ) * cc ^ (N - 6)) ^ Mv.card =
      ((N : ℝ) * cc ^ (N - 6) + 1) ^ N - 1 := by
    have h := sum_pow_mul_eq_add_pow ((N : ℝ) * cc ^ (N - 6)) 1 (univ : Finset (Fin N))
    simp only [one_pow, mul_one, card_univ, Fintype.card_fin] at h
    rw [← h, ← sum_erase_add _ _ (empty_mem_powerset _)]
    simp [hI]
  calc ((univ.filter (fun G : SimpleGraph (Fin N) => ¬ Rigid G)).card : ℝ)
      ≤ ∑ a : Fin N, ∑ b : Fin N, ∑ Mv ∈ I, ∑ τ ∈ T Mv, ((Bad4 a b Mv τ).card : ℝ) := by
        exact_mod_cast hchain
    _ ≤ ∑ a : Fin N, ∑ b : Fin N, ∑ Mv ∈ I, cardG * ((N : ℝ) * cc ^ (N - 6)) ^ Mv.card := by
        gcongr with a _ b _ Mv hMv
        exact hstep a b Mv hMv
    _ = cardG * ((N : ℝ) ^ 2 * (((N : ℝ) * cc ^ (N - 6) + 1) ^ N - 1)) := by
        simp only [← mul_sum, hsumMv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma tendsto_g : Tendsto (fun N : ℕ => (N : ℝ) ^ 4 * cc ^ (N - 6)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4
    (by rw [abs_of_pos cc_pos]; exact cc_lt_one)).const_mul (cc ^ 6)⁻¹
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun N =>
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg cc_pos.le _)
  · filter_upwards [eventually_ge_atTop 6] with N hN
    have h6 : cc ^ 6 ≠ 0 := pow_ne_zero _ cc_pos.ne'
    have : cc ^ N = cc ^ (N - 6) * cc ^ 6 := by rw [← pow_add, Nat.sub_add_cancel hN]
    rw [this]
    apply le_of_eq
    symm
    rw [inv_mul_eq_iff_eq_mul₀ h6]
    ring

theorem part_two : Tendsto (fun n : ℕ =>
      (Nat.card {G : OMA.S_mo_416568.Graph (n + 1) // OMA.S_mo_416568.AnyThreeDetermine G} : ℝ) /
        (Nat.card (OMA.S_mo_416568.Graph (n + 1)) : ℝ)) atTop (𝓝 1) := by
  classical
  set r : ℕ → ℝ := fun N => (N : ℝ) ^ 2 * (((N : ℝ) * cc ^ (N - 6) + 1) ^ N - 1) with hr
  have hx0 : ∀ N : ℕ, 0 ≤ (N : ℝ) * cc ^ (N - 6) := fun N =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg cc_pos.le _)
  have hr0 : ∀ N, 0 ≤ r N := by
    intro N
    have h1 : (1 : ℝ) ≤ ((N : ℝ) * cc ^ (N - 6) + 1) ^ N := one_le_pow₀ (by linarith [hx0 N])
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hrle : ∀ N : ℕ, (N : ℝ) ^ 2 * cc ^ (N - 6) ≤ 1 →
      r N ≤ 2 * ((N : ℝ) ^ 4 * cc ^ (N - 6)) := by
    intro N hN
    set x := (N : ℝ) * cc ^ (N - 6) with hx
    have hNx : (N : ℝ) * x = (N : ℝ) ^ 2 * cc ^ (N - 6) := by rw [hx]; ring
    have hNx0 : 0 ≤ (N : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) (hx0 N)
    have h1 : (x + 1) ^ N ≤ Real.exp (N * x) := by
      calc (x + 1) ^ N ≤ (Real.exp x) ^ N :=
            pow_le_pow_left₀ (by linarith [hx0 N]) (by linarith [Real.add_one_le_exp x]) N
        _ = Real.exp (N * x) := by rw [← Real.exp_nat_mul]
    have h2 := Real.abs_exp_sub_one_le (x := (N : ℝ) * x)
      (by rw [abs_of_nonneg hNx0]; linarith)
    rw [abs_of_nonneg hNx0] at h2
    have h3 : Real.exp (N * x) - 1 ≤ 2 * (N * x) := (le_abs_self _).trans h2
    calc r N = (N : ℝ) ^ 2 * ((x + 1) ^ N - 1) := rfl
      _ ≤ (N : ℝ) ^ 2 * (2 * (N * x)) := by gcongr; linarith
      _ = 2 * ((N : ℝ) ^ 4 * cc ^ (N - 6)) := by rw [hx]; ring
  have hy : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * cc ^ (N - 6)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_g ?_ ?_
    · exact Eventually.of_forall fun N =>
        mul_nonneg (sq_nonneg _) (pow_nonneg cc_pos.le _)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
      exact mul_le_mul_of_nonneg_right this (pow_nonneg cc_pos.le _)
  have hrt : Tendsto r atTop (𝓝 0) := by
    have h2 := tendsto_g.const_mul 2
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall hr0) ?_
    filter_upwards [hy.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with N hN
    exact hrle N hN
  have hcardpos : ∀ n : ℕ, (0 : ℝ) < Nat.card (OMA.S_mo_416568.Graph (n + 1)) := fun n => by
    exact_mod_cast Nat.card_pos
  have hlow : ∀ n : ℕ, 1 - r (n + 1) ≤
      (Nat.card {G : OMA.S_mo_416568.Graph (n + 1) // OMA.S_mo_416568.AnyThreeDetermine G} : ℝ) /
        (Nat.card (OMA.S_mo_416568.Graph (n + 1)) : ℝ) := by
    intro n
    rw [le_div_iff₀ (hcardpos n)]
    have hbad := card_not_rigid_le (N := n + 1)
    have hsplit := card_filter_add_card_filter_not
      (s := (univ : Finset (SimpleGraph (Fin (n + 1))))) (fun G => Rigid G)
    have hsubset : (univ.filter (fun G : SimpleGraph (Fin (n + 1)) => Rigid G)).card ≤
        Nat.card {G : OMA.S_mo_416568.Graph (n + 1) // OMA.S_mo_416568.AnyThreeDetermine G} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      apply card_le_card
      intro G hG
      simp only [mem_filter, mem_univ, true_and] at hG ⊢
      exact anyThree_of_rigid hG
    rw [card_univ] at hsplit
    have hsplitR : ((univ.filter (fun G : SimpleGraph (Fin (n + 1)) => Rigid G)).card : ℝ) +
        ((univ.filter (fun G : SimpleGraph (Fin (n + 1)) => ¬ Rigid G)).card : ℝ) =
        (Fintype.card (SimpleGraph (Fin (n + 1))) : ℝ) := by exact_mod_cast hsplit
    have hsubR : ((univ.filter (fun G : SimpleGraph (Fin (n + 1)) => Rigid G)).card : ℝ) ≤
        (Nat.card {G : OMA.S_mo_416568.Graph (n + 1) // OMA.S_mo_416568.AnyThreeDetermine G} : ℝ) := by
      exact_mod_cast hsubset
    have hG : (Nat.card (OMA.S_mo_416568.Graph (n + 1)) : ℝ) =
        (Fintype.card (SimpleGraph (Fin (n + 1))) : ℝ) := by
      rw [Nat.card_eq_fintype_card]
    rw [hG]
    have hrn : r (n + 1) = ((n + 1 : ℕ) : ℝ) ^ 2 *
        ((((n + 1 : ℕ) : ℝ) * cc ^ (n + 1 - 6) + 1) ^ (n + 1) - 1) := rfl
    rw [hrn]
    nlinarith [hbad, hsplitR, hsubR]
  have hup : ∀ n : ℕ,
      (Nat.card {G : OMA.S_mo_416568.Graph (n + 1) // OMA.S_mo_416568.AnyThreeDetermine G} : ℝ) /
        (Nat.card (OMA.S_mo_416568.Graph (n + 1)) : ℝ) ≤ 1 := by
    intro n
    rw [div_le_one (hcardpos n)]
    exact_mod_cast Finite.card_subtype_le _
  have hlim : Tendsto (fun n : ℕ => 1 - r (n + 1)) atTop (𝓝 1) := by
    have := (hrt.comp (tendsto_add_atTop_nat 1)).const_sub 1
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

end OMA.P416568

theorem OMA.solution : type_of% @OMA.S_mo_416568.main :=
  ⟨fun n _ => OMA.P416568.part_one n, OMA.P416568.part_two⟩
