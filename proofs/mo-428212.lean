import OMAStatements.S_mo_428212
import Mathlib

namespace OMA_mo_428212

open SimpleGraph Finset

private lemma regular_of_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (M : Fin k → G.Subgraph)
    (hpm : ∀ i, (M i).IsPerfectMatching)
    (hpart : ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) :
    G.IsRegularOfDegree k := by
  classical
  intro v
  have hex : ∀ i : Fin k, ∃! w : V, (M i).Adj v w :=
    fun i => (hpm i).1 ((hpm i).2 v)
  let φ : Fin k → V := fun i => (hex i).choose
  have hφ_adj : ∀ i : Fin k, (M i).Adj v (φ i) := fun i => (hex i).choose_spec.1
  have hφ_uniq : ∀ (i : Fin k) (w : V), (M i).Adj v w → w = φ i :=
    fun i w hw => (hex i).choose_spec.2 w hw
  have hcard : (G.neighborFinset v).card = (Finset.univ : Finset (Fin k)).card := by
    symm
    refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
    · intro i _
      rw [mem_neighborFinset]
      exact (M i).adj_sub (hφ_adj i)
    · intro i _ j _ hij
      have hG : G.Adj v (φ i) := (M i).adj_sub (hφ_adj i)
      obtain ⟨k₀, _, hk₀⟩ := hpart v (φ i) hG
      have hi : i = k₀ := hk₀ i (hφ_adj i)
      have hj : j = k₀ := hk₀ j (hij ▸ hφ_adj j)
      exact hi.trans hj.symm
    · intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨i, hi, _⟩ := hpart v w hw
      exact ⟨i, Finset.mem_univ i, (hφ_uniq i w hi).symm⟩
  change (G.neighborFinset v).card = k
  rw [hcard, Finset.card_univ, Fintype.card_fin]

private lemma exists_perfectMatching_of_bipartite_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree (d + 1))
    (c : G.Coloring (Fin 2)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  let A : Type := {v : V // c v = 0}
  let B : Type := {v : V // c v = 1}
  have hc_adj : ∀ {u v : V}, G.Adj u v → c u ≠ c v := fun h => c.valid h
  have hcol_or : ∀ v : V, c v = 0 ∨ c v = 1 := by
    intro v
    match h : c v with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  -- Hall's condition for t : A → Finset V, t a = G.neighborFinset a.1
  let t : A → Finset V := fun a => G.neighborFinset a.1
  have hHall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let N : Finset V := s.biUnion t
    let E : Finset (A × V) := (s ×ˢ N).filter (fun p => G.Adj p.1.1 p.2)
    have hleft : E.card = s.card * (d + 1) := by
      have h1 : E.card = ∑ a ∈ s, (N.filter (fun b => G.Adj a.1 b)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
      rw [h1]
      have h2 : ∀ a ∈ s, (N.filter (fun b => G.Adj a.1 b)).card = d + 1 := by
        intro a ha
        have hsub : G.neighborFinset a.1 ⊆ N := Finset.subset_biUnion_of_mem t ha
        have heq : N.filter (fun b => G.Adj a.1 b) = G.neighborFinset a.1 := by
          ext b
          simp only [Finset.mem_filter, mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨hsub ((mem_neighborFinset G a.1 b).mpr h), h⟩⟩
        rw [heq]
        exact hreg a.1
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    have hright : E.card ≤ N.card * (d + 1) := by
      have h1 : E.card = ∑ b ∈ N, (s.filter (fun a => G.Adj a.1 b)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_filter]
      rw [h1]
      calc ∑ b ∈ N, (s.filter (fun a => G.Adj a.1 b)).card
          ≤ ∑ b ∈ N, (d + 1) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hinj : (s.filter (fun a => G.Adj a.1 b)).card ≤ (G.neighborFinset b).card := by
              refine Finset.card_le_card_of_injOn (fun a : A => a.1) ?_ ?_
              · intro a ha
                simp only [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset] at ha ⊢
                exact ha.2.symm
              · intro a₁ _ a₂ _ h
                exact Subtype.ext h
            exact hinj.trans (le_of_eq (hreg b))
        _ = N.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : s.card * (d + 1) ≤ N.card * (d + 1) := hleft ▸ hright
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos d)
  obtain ⟨f0, hf0_inj, hf0_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hf0_adj : ∀ a : A, G.Adj a.1 (f0 a) := fun a => (mem_neighborFinset G a.1 (f0 a)).mp (hf0_mem a)
  have hf0_col : ∀ a : A, c (f0 a) = 1 := by
    intro a
    rcases hcol_or (f0 a) with h0 | h1
    · exfalso
      exact hc_adj (hf0_adj a) (a.2.trans h0.symm)
    · exact h1
  let f : A → B := fun a => ⟨f0 a, hf0_col a⟩
  have hf_inj : Function.Injective f := fun a₁ a₂ h => hf0_inj (congrArg Subtype.val h)
  -- Show Fintype.card A = Fintype.card B by double counting edges between A and B
  have hcard_AB : Fintype.card A = Fintype.card B := by
    let Eab : Finset (A × B) := Finset.univ.filter (fun p => G.Adj p.1.1 p.2.1)
    have hA : Eab.card = Fintype.card A * (d + 1) := by
      have h1 : Eab.card = ∑ a : A, (Finset.univ.filter (fun b : B => G.Adj a.1 b.1)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
      rw [h1]
      have h2 : ∀ a : A, (Finset.univ.filter (fun b : B => G.Adj a.1 b.1)).card = d + 1 := by
        intro a
        have hbij : (Finset.univ.filter (fun b : B => G.Adj a.1 b.1)).card = (G.neighborFinset a.1).card := by
          refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset] at hb ⊢
            exact hb
          · intro b₁ _ b₂ _ h
            exact Subtype.ext h
          · intro v hv
            rw [mem_neighborFinset] at hv
            have hcv : c v = 1 := by
              rcases hcol_or v with h0 | h1
              · exact absurd (a.2.trans h0.symm) (hc_adj hv)
              · exact h1
            exact ⟨⟨v, hcv⟩, by simp [hv], rfl⟩
        rw [hbij]
        exact hreg a.1
      rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hB : Eab.card = Fintype.card B * (d + 1) := by
      have h1 : Eab.card = ∑ b : B, (Finset.univ.filter (fun a : A => G.Adj a.1 b.1)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_filter]
      rw [h1]
      have h2 : ∀ b : B, (Finset.univ.filter (fun a : A => G.Adj a.1 b.1)).card = d + 1 := by
        intro b
        have hbij : (Finset.univ.filter (fun a : A => G.Adj a.1 b.1)).card = (G.neighborFinset b.1).card := by
          refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset] at ha ⊢
            exact ha.symm
          · intro a₁ _ a₂ _ h
            exact Subtype.ext h
          · intro v hv
            rw [mem_neighborFinset] at hv
            have hcv : c v = 0 := by
              rcases hcol_or v with h0 | h1
              · exact h0
              · exact absurd (b.2.trans h1.symm) (hc_adj hv)
            exact ⟨⟨v, hcv⟩, by simp [hv.symm], rfl⟩
        rw [hbij]
        exact hreg b.1
      rw [Finset.sum_congr rfl (fun b _ => h2 b), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hmul : Fintype.card A * (d + 1) = Fintype.card B * (d + 1) := hA.symm.trans hB
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) hmul
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_AB⟩
  let e : A ≃ B := Equiv.ofBijective f hf_bij
  -- Build the matching subgraph M
  let M : G.Subgraph := {
    verts := Set.univ
    Adj := fun u v =>
      (∃ h : c u = 0, (e ⟨u, h⟩).1 = v) ∨ (∃ h : c v = 0, (e ⟨v, h⟩).1 = u)
    adj_sub := by
      rintro u v (⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact hf0_adj ⟨u, h⟩
      · exact (hf0_adj ⟨v, h⟩).symm
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ h => h.symm⟩
  }
  refine ⟨M, ?_, fun _ => Set.mem_univ _⟩
  intro v _
  rcases hcol_or v with hv0 | hv1
  · refine ⟨(e ⟨v, hv0⟩).1, Or.inl ⟨hv0, rfl⟩, ?_⟩
    rintro w (⟨h, rfl⟩ | ⟨hw0, hw⟩)
    · rfl
    · exfalso
      have h1 : c (e ⟨w, hw0⟩).1 = 1 := (e ⟨w, hw0⟩).2
      rw [hw, hv0] at h1
      exact zero_ne_one h1
  · refine ⟨(e.symm ⟨v, hv1⟩).1, Or.inr ⟨(e.symm ⟨v, hv1⟩).2, by simp⟩, ?_⟩
    rintro w (⟨hv0, _⟩ | ⟨hw0, hw⟩)
    · exfalso
      rw [hv1] at hv0
      exact one_ne_zero hv0
    · have heq : e ⟨w, hw0⟩ = ⟨v, hv1⟩ := Subtype.ext hw
      have h2 := congrArg e.symm heq
      simpa using congrArg Subtype.val h2

private lemma decomp_of_bipartite_regular :
    ∀ (d : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Colorable 2 → G.IsRegularOfDegree d →
      ∃ (k : ℕ) (M : Fin k → G.Subgraph),
        (∀ i, (M i).IsPerfectMatching) ∧
        ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v
  | 0, V, _, _, G, _, _, hreg => by
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun u v huv => ?_⟩
    exfalso
    have hmem : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
    have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hmem⟩
    have hzero : (G.neighborFinset u).card = 0 := hreg u
    omega
  | d + 1, V, _, _, G, _, hcol, hreg => by
    classical
    obtain ⟨c⟩ := hcol
    obtain ⟨M₀, hM₀⟩ := exists_perfectMatching_of_bipartite_regular G hreg c
    let G' : SimpleGraph V := {
      Adj := fun u v => G.Adj u v ∧ ¬ M₀.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩
    }
    let _ : DecidableRel G'.Adj := fun u v => Classical.propDecidable _
    have hcol' : G'.Colorable 2 :=
      ⟨SimpleGraph.Coloring.mk c (fun h => c.valid h.1)⟩
    have hreg' : G'.IsRegularOfDegree d := by
      intro v
      obtain ⟨w, hw_adj, hw_uniq⟩ := hM₀.1 (hM₀.2 v)
      have hw_mem : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr (M₀.adj_sub hw_adj)
      have heq : G'.neighborFinset v = (G.neighborFinset v).erase w := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_erase, G']
        constructor
        · rintro ⟨hG, hnotM⟩
          refine ⟨fun huw => hnotM (huw ▸ hw_adj), hG⟩
        · rintro ⟨hne, hG⟩
          exact ⟨hG, fun hM => hne (hw_uniq u hM)⟩
      change (G'.neighborFinset v).card = d
      rw [heq, Finset.card_erase_of_mem hw_mem]
      have hd : (G.neighborFinset v).card = d + 1 := hreg v
      omega
    obtain ⟨k, M', hM'_pm, hM'_part⟩ := decomp_of_bipartite_regular d G' hcol' hreg'
    let lift : G'.Subgraph → G.Subgraph := fun H => {
      verts := H.verts
      Adj := H.Adj
      adj_sub := fun h => (H.adj_sub h).1
      edge_vert := H.edge_vert
      symm := H.symm
    }
    let M : Fin (k + 1) → G.Subgraph := Fin.cons M₀ (fun i => lift (M' i))
    refine ⟨k + 1, M, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hM₀
      · intro j
        exact hM'_pm j
    · intro u v huv
      by_cases h0 : M₀.Adj u v
      · refine ⟨0, h0, ?_⟩
        intro i
        refine Fin.cases (fun _ => rfl) (fun j hi => ?_) i
        exfalso
        have hG' : G'.Adj u v := (M' j).adj_sub hi
        exact hG'.2 h0
      · have hG' : G'.Adj u v := ⟨huv, h0⟩
        obtain ⟨j, hj, hj_uniq⟩ := hM'_part u v hG'
        refine ⟨j.succ, hj, ?_⟩
        intro i
        refine Fin.cases (fun hi => absurd hi h0) (fun j' hi => congrArg Fin.succ (hj_uniq j' hi)) i

private lemma solution_aux :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Colorable 2 →
        ((∃ d : ℕ, G.IsRegularOfDegree d) ↔
          ∃ (k : ℕ) (M : Fin k → G.Subgraph), (∀ i, (M i).IsPerfectMatching) ∧
            ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) := by
  intro V _ _ G _ hcol
  constructor
  · rintro ⟨d, hreg⟩
    exact decomp_of_bipartite_regular d G hcol hreg
  · rintro ⟨k, M, hpm, hpart⟩
    exact ⟨k, regular_of_decomp G M hpm hpart⟩

end OMA_mo_428212

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := OMA_mo_428212.solution_aux
