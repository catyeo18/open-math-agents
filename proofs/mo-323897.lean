import OMAStatements.S_mo_323897
import Mathlib

open OMA.S_mo_323897

theorem OMA.key {n k : ℕ} {G : SimpleGraph (Fin n)} {color : Fin n → Fin n → Fin k}
    {wanted : Fin n → Fin k} (hsym : ∀ u v, G.Adj u v → color u v = color v u)
    {M : G.Subgraph} (hM : Realizes color wanted M) {u v : Fin n} (h : M.Adj u v) :
    wanted v = wanted u ∧ color u v = wanted u ∧ color v u = wanted u := by
  have h1 := hM.2 u v h
  have h2 := hM.2 v u h.symm
  have h3 := hsym u v (M.adj_sub h)
  exact ⟨h2.symm.trans (h3.symm.trans h1), h1, h3.symm.trans h1⟩

def OMA.fwd {n k : ℕ} {G : SimpleGraph (Fin n)} {color : Fin n → Fin n → Fin k}
    {wanted : Fin n → Fin k} (hsym : ∀ u v, G.Adj u v → color u v = color v u)
    {M : G.Subgraph} (hM : Realizes color wanted M) (a : Fin k) :
    (colorGraph G color wanted a).Subgraph where
  verts := Set.univ
  Adj u v := M.Adj u.1 v.1
  adj_sub {u v} h := by
    obtain ⟨_, h2, h3⟩ := OMA.key hsym hM h
    exact ⟨M.adj_sub h, h2.trans u.2, h3.trans u.2⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => SimpleGraph.Subgraph.Adj.symm (G' := M) h⟩

theorem OMA.fwd_pm {n k : ℕ} {G : SimpleGraph (Fin n)} {color : Fin n → Fin n → Fin k}
    {wanted : Fin n → Fin k} (hsym : ∀ u v, G.Adj u v → color u v = color v u)
    {M : G.Subgraph} (hM : Realizes color wanted M) (a : Fin k) :
    (OMA.fwd hsym hM a).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro u
  obtain ⟨w, hw, huniq⟩ := (M.isPerfectMatching_iff.mp hM.1) u.1
  have hwa : wanted w = a := (OMA.key hsym hM hw).1.trans u.2
  refine ⟨⟨w, hwa⟩, hw, ?_⟩
  intro y hy
  exact Subtype.ext (huniq y.1 hy)

def OMA.bwd {n k : ℕ} {G : SimpleGraph (Fin n)} {color : Fin n → Fin n → Fin k}
    {wanted : Fin n → Fin k}
    (N : (a : Fin k) → {M : (colorGraph G color wanted a).Subgraph // M.IsPerfectMatching}) :
    G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ a, ∃ (hu : wanted u = a) (hv : wanted v = a), (N a).1.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by
    rintro u v ⟨a, hu, hv, h⟩
    exact ((N a).1.adj_sub h).1
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    rintro u v ⟨a, hu, hv, h⟩
    exact ⟨a, hv, hu, SimpleGraph.Subgraph.Adj.symm h⟩⟩

theorem OMA.bwd_real {n k : ℕ} {G : SimpleGraph (Fin n)} {color : Fin n → Fin n → Fin k}
    {wanted : Fin n → Fin k}
    (N : (a : Fin k) → {M : (colorGraph G color wanted a).Subgraph // M.IsPerfectMatching}) :
    Realizes color wanted (OMA.bwd N) := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨w, hw, huniq⟩ :=
      ((N (wanted u)).1.isPerfectMatching_iff.mp (N (wanted u)).2) ⟨u, rfl⟩
    refine ⟨w.1, ⟨wanted u, rfl, w.2, hw⟩, ?_⟩
    rintro y ⟨b, hu, hv, h⟩
    subst hu
    exact congrArg Subtype.val (huniq ⟨y, hv⟩ h)
  · rintro u v ⟨a, hu, hv, h⟩
    rw [hu]
    exact ((N a).1.adj_sub h).2.1

theorem OMA.solution : type_of% @OMA.S_mo_323897.main := by
  intro n k G color wanted hsym
  refine ⟨{
    toFun := fun M a => ⟨OMA.fwd hsym M.2 a, OMA.fwd_pm hsym M.2 a⟩
    invFun := fun N => ⟨OMA.bwd N, OMA.bwd_real N⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rintro ⟨M, hM⟩
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact (Set.eq_univ_of_forall hM.1.2).symm
    · funext u v
      apply propext
      constructor
      · rintro ⟨a, hu, hv, h⟩
        exact h
      · intro h
        exact ⟨wanted u, rfl, (OMA.key hsym hM h).1, h⟩
  · intro N
    funext a
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact (Set.eq_univ_of_forall (N a).2.2).symm
    · funext u v
      apply propext
      constructor
      · rintro ⟨b, hu, hv, h⟩
        obtain rfl : b = a := hu.symm.trans u.2
        exact h
      · intro h
        exact ⟨a, u.2, v.2, h⟩
