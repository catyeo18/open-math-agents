import OMAStatements.S_mo_209892

/-!
# Proof of mo-209892: Weak connectivity in linear time and linear working words

We verify three properties of the batch-contraction algorithm `OMA.S_mo_209892.run`:
1. Exact correctness (`answer (run rows).labels = true ↔ WeaklyConnected rows`), proved via an
   undirected reachability invariant maintained across `walk`, `labelBatch`, `readEdge`, and `flush`.
2. Linear work bound (`(run rows).work + n ≤ 20 * (n + edgeCount rows + 1)`), proved via an exact
   potential `stackCost + remCost` for `walk` (showing `5 * n + 2` fuel never truncates and each
   batch uses at most `7 * n` traversal work) and amortized edge potential `work + 11 * count`.
3. Linear working space bound (`workingWords n ≤ 40 * (n + 1)`), immediate by linear arithmetic.
-/

namespace OMA.P_mo_209892

open OMA.S_mo_209892

section VectorHelpers

theorem get_set_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Vertex n) (x : α)
    (hi : i.1 < n) : (v.set i.1 x hi).get i = x := by
  change (v.toArray.set i.1 x (by rw [v.size_toArray]; exact hi))[i.1] = x
  simp

theorem get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) (i j : Vertex n) (x : α)
    (hi : i.1 < n) (hne : j ≠ i) : (v.set i.1 x hi).get j = v.get j := by
  have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
  change (v.toArray.set i.1 x (by rw [v.size_toArray]; exact hi))[j.1] = v.toArray[j.1]
  simp [hne']

theorem get_set_ite {α : Type*} {n : ℕ} (v : Vector α n) (i j : Vertex n) (x : α)
    (hi : i.1 < n) : (v.set i.1 x hi).get j = if j = i then x else v.get j := by
  by_cases h : j = i
  · subst h; simp [get_set_eq]
  · simp [get_set_ne, h]

theorem get_replicate {α : Type*} {n : ℕ} (x : α) (i : Vertex n) :
    (Vector.replicate n x).get i = x := by
  simp

end VectorHelpers

section GraphAndReachability

def ListAdj {n : ℕ} (edges : List (Edge n)) (u v : Vertex n) : Prop :=
  (u, v) ∈ edges ∨ (v, u) ∈ edges

abbrev ListReach {n : ℕ} (edges : List (Edge n)) (u v : Vertex n) : Prop :=
  Relation.ReflTransGen (ListAdj edges) u v

def AdjVec {n : ℕ} (a : Adjacency n) (u v : Vertex n) : Prop :=
  v ∈ a.get u

abbrev Reach {n : ℕ} (a : Adjacency n) (u v : Vertex n) : Prop :=
  Relation.ReflTransGen (AdjVec a) u v

theorem listAdj_symm {n : ℕ} {edges : List (Edge n)} {u v : Vertex n}
    (h : ListAdj edges u v) : ListAdj edges v u :=
  h.symm

theorem listReach_symm {n : ℕ} {edges : List (Edge n)} {u v : Vertex n}
    (h : ListReach edges u v) : ListReach edges v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (listAdj_symm hstep)).trans ih

theorem mem_addEdge_iff {n : ℕ} (a : Adjacency n) (e : Edge n) (u v : Vertex n) :
    v ∈ (addEdge a e).get u ↔ v ∈ a.get u ∨ (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) := by
  rcases e with ⟨e1, e2⟩
  dsimp [addEdge]
  rw [get_set_ite]
  split_ifs with h2
  · rw [List.mem_cons, get_set_ite]
    split_ifs with h1
    · rw [List.mem_cons]
      subst h2; subst h1
      tauto
    · subst h2
      tauto
  · rw [get_set_ite]
    split_ifs with h1
    · rw [List.mem_cons]
      subst h1
      tauto
    · tauto

theorem mem_foldl_addEdge_iff {n : ℕ} (edges : List (Edge n)) (a : Adjacency n)
    (u v : Vertex n) :
    v ∈ (edges.foldl addEdge a).get u ↔ v ∈ a.get u ∨ ListAdj edges u v := by
  induction edges generalizing a with
  | nil =>
    simp [ListAdj]
  | cons e es ih =>
    rcases e with ⟨e1, e2⟩
    simp only [List.foldl_cons, ih, mem_addEdge_iff, ListAdj, List.mem_cons, Prod.mk.injEq]
    tauto

theorem adjVec_buildAdj_iff {n : ℕ} (edges : List (Edge n)) (u v : Vertex n) :
    AdjVec (buildAdj edges) u v ↔ ListAdj edges u v := by
  dsimp [AdjVec, buildAdj]
  rw [mem_foldl_addEdge_iff]
  simp

theorem adjVec_buildAdj_symm {n : ℕ} (edges : List (Edge n)) {u v : Vertex n}
    (h : AdjVec (buildAdj edges) u v) : AdjVec (buildAdj edges) v u :=
  (adjVec_buildAdj_iff edges v u).2 ((adjVec_buildAdj_iff edges u v).1 h).symm

theorem reach_symm_of_adjSymm {n : ℕ} {a : Adjacency n}
    (hsymm : ∀ ⦃x y : Vertex n⦄, AdjVec a x y → AdjVec a y x)
    {u v : Vertex n} (h : Reach a u v) : Reach a v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsymm hstep)).trans ih

def allEdges {n : ℕ} (rows : Rows n) : List (Edge n) :=
  (List.finRange n).flatMap fun u => (rows u).map fun v => (u, v)

theorem adj_iff_listAdj_allEdges {n : ℕ} (rows : Rows n) (u v : Vertex n) :
    Adj rows u v ↔ ListAdj (allEdges rows) u v := by
  simp [Adj, ListAdj, allEdges, List.mem_flatMap, List.mem_finRange]

theorem reflTransGen_adj_iff_listReach {n : ℕ} (rows : Rows n) (u v : Vertex n) :
    Relation.ReflTransGen (Adj rows) u v ↔ ListReach (allEdges rows) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ((adj_iff_listAdj_allEdges rows _ _).1 hstep)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ((adj_iff_listAdj_allEdges rows _ _).2 hstep)

theorem length_allEdges {n : ℕ} (rows : Rows n) :
    (allEdges rows).length = edgeCount rows := by
  simp [allEdges, edgeCount, List.length_flatMap, List.length_map]

end GraphAndReachability

section WorkAndPotential

theorem sum_length_set {n : ℕ} (a : Adjacency n) (i : Vertex n) (xs : List (Vertex n))
    (hi : i.1 < n) :
    (∑ u : Vertex n, ((a.set i.1 xs hi).get u).length) + (a.get i).length =
      (∑ u : Vertex n, (a.get u).length) + xs.length := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u : Vertex n => ((a.set i.1 xs hi).get u).length) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u : Vertex n => (a.get u).length) (Finset.mem_univ i)
  have hcongr :
      ∑ u ∈ Finset.univ.erase i, ((a.set i.1 xs hi).get u).length =
        ∑ u ∈ Finset.univ.erase i, (a.get u).length := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [get_set_ne _ _ _ _ hi (Finset.ne_of_mem_erase hu)]
  rw [get_set_eq _ _ _ hi] at h1
  omega

theorem sum_length_addEdge {n : ℕ} (a : Adjacency n) (e : Edge n) :
    ∑ u : Vertex n, ((addEdge a e).get u).length =
      (∑ u : Vertex n, (a.get u).length) + 2 := by
  dsimp [addEdge]
  set a1 := a.set e.1 (e.2 :: a.get e.1) e.1.isLt
  have h1 := sum_length_set a e.1 (e.2 :: a.get e.1) e.1.isLt
  have h2 := sum_length_set a1 e.2 (e.1 :: a1.get e.2) e.2.isLt
  simp only [List.length_cons] at h1 h2
  change (∑ u : Vertex n, (a1.get u).length) + (a.get e.1).length =
    (∑ u : Vertex n, (a.get u).length) + ((a.get e.1).length + 1) at h1
  omega

theorem sum_length_buildAdj {n : ℕ} (edges : List (Edge n)) :
    ∑ u : Vertex n, ((buildAdj edges).get u).length = 2 * edges.length := by
  dsimp [buildAdj]
  have hgen : ∀ (es : List (Edge n)) (a : Adjacency n),
      ∑ u : Vertex n, ((es.foldl addEdge a).get u).length =
        (∑ u : Vertex n, (a.get u).length) + 2 * es.length := by
    intro es
    induction es with
    | nil => intro a; simp
    | cons e es ih =>
      intro a
      rw [List.foldl_cons, ih, sum_length_addEdge]
      simp [List.length_cons]
      omega
  have h0 : ∑ u : Vertex n, ((Vector.replicate n ([] : List (Vertex n))).get u).length = 0 := by
    simp
  rw [hgen edges (Vector.replicate n []), h0]
  omega

def stackCost {n : ℕ} (stack : List (List (Vertex n))) : ℕ :=
  (stack.map List.length).sum + stack.length

def remCost {n : ℕ} (a : Adjacency n) (labels : Labels n) : ℕ :=
  ∑ u : Vertex n, if labels.get u = none then (a.get u).length + 1 else 0

def phi {n : ℕ} (a : Adjacency n) (stack : List (List (Vertex n))) (labels : Labels n) : ℕ :=
  stackCost stack + remCost a labels

theorem remCost_set {n : ℕ} (a : Adjacency n) (labels : Labels n) (v root : Vertex n)
    (hv : labels.get v = none) :
    remCost a (labels.set v.1 (some root) v.isLt) + ((a.get v).length + 1) =
      remCost a labels := by
  dsimp [remCost]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u : Vertex n =>
      if (labels.set v.1 (some root) v.isLt).get u = none then (a.get u).length + 1 else 0)
    (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u : Vertex n => if labels.get u = none then (a.get u).length + 1 else 0)
    (Finset.mem_univ v)
  have hcongr :
      ∑ u ∈ Finset.univ.erase v,
          (if (labels.set v.1 (some root) v.isLt).get u = none then (a.get u).length + 1 else 0) =
        ∑ u ∈ Finset.univ.erase v,
          (if labels.get u = none then (a.get u).length + 1 else 0) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [get_set_ne _ _ _ _ v.isLt (Finset.ne_of_mem_erase hu)]
  rw [get_set_eq _ _ _ v.isLt] at h1
  rw [hcongr] at h1
  simp [hv] at h1 h2
  omega

theorem remCost_le_total {n : ℕ} (a : Adjacency n) (labels : Labels n) :
    remCost a labels ≤ (∑ u : Vertex n, (a.get u).length) + n := by
  dsimp [remCost]
  calc ∑ u : Vertex n, (if labels.get u = none then (a.get u).length + 1 else 0)
      ≤ ∑ u : Vertex n, ((a.get u).length + 1) := by
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs <;> omega
    _ = (∑ u : Vertex n, (a.get u).length) + ∑ _u : Vertex n, 1 := Finset.sum_add_distrib
    _ = (∑ u : Vertex n, (a.get u).length) + n := by simp

end WorkAndPotential

section WalkAnalysis

def StackElems {n : ℕ} (stack : List (List (Vertex n))) (w : Vertex n) : Prop :=
  ∃ l ∈ stack, w ∈ l

def ClosedBelow {n : ℕ} (a : Adjacency n) (labels0 labels : Labels n)
    (stack : List (List (Vertex n))) : Prop :=
  ∀ u, labels0.get u = none → labels.get u ≠ none →
    ∀ w ∈ a.get u, labels.get w ≠ none ∨ StackElems stack w

theorem walk_spec {n : ℕ} (a : Adjacency n) (root : Vertex n) :
    ∀ (fuel : ℕ) (stack : List (List (Vertex n))) (labels0 labels : Labels n) (work : ℕ),
      phi a stack labels ≤ fuel →
      (∀ w, StackElems stack w → Reach a root w) →
      ClosedBelow a labels0 labels stack →
      (∀ u, labels0.get u = none → labels.get u ≠ none →
        labels.get u = some root ∧ Reach a root u) →
      (∀ u, labels.get u ≠ none → (walk a root fuel stack labels work).1.get u = labels.get u) ∧
      (∀ w, StackElems stack w → (walk a root fuel stack labels work).1.get w ≠ none) ∧
      ClosedBelow a labels0 (walk a root fuel stack labels work).1 [] ∧
      (∀ u, labels0.get u = none → (walk a root fuel stack labels work).1.get u ≠ none →
        (walk a root fuel stack labels work).1.get u = some root ∧ Reach a root u) ∧
      (walk a root fuel stack labels work).2 + remCost a (walk a root fuel stack labels work).1 =
        work + phi a stack labels := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack labels0 labels work hphi hreach hclosed hnew
    cases stack with
    | nil =>
      simp only [walk, phi, stackCost, List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add]
      refine ⟨fun _ _ => trivial, ?_, hclosed, hnew, trivial⟩
      rintro w ⟨l, hl, _⟩
      cases hl
    | cons _ _ =>
      exfalso
      dsimp [phi, stackCost] at hphi
      simp at hphi
  | succ f ih =>
    intro stack labels0 labels work hphi hreach hclosed hnew
    cases stack with
    | nil =>
      simp only [walk, phi, stackCost, List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add]
      refine ⟨fun _ _ => trivial, ?_, hclosed, hnew, trivial⟩
      rintro w ⟨l, hl, _⟩
      cases hl
    | cons top more =>
      cases top with
      | nil =>
        have hphi' : phi a more labels ≤ f := by
          dsimp [phi, stackCost] at hphi ⊢
          simp at hphi ⊢
          omega
        have hreach' : ∀ w, StackElems more w → Reach a root w := by
          rintro w ⟨l, hl, hwl⟩
          exact hreach w ⟨l, List.mem_cons_of_mem _ hl, hwl⟩
        have hclosed' : ClosedBelow a labels0 labels more := by
          intro u hu0 hu w hwu
          rcases hclosed u hu0 hu w hwu with hw | ⟨l, hl, hwl⟩
          · exact Or.inl hw
          · rcases List.mem_cons.1 hl with heq | hl'
            · rw [heq] at hwl; simp at hwl
            · exact Or.inr ⟨l, hl', hwl⟩
        obtain ⟨hmono, hstk, hcl, hnw, hwk⟩ := ih more labels0 labels (work + 1) hphi' hreach' hclosed' hnew
        simp only [walk]
        refine ⟨hmono, ?_, hcl, hnw, ?_⟩
        · rintro w ⟨l, hl, hwl⟩
          rcases List.mem_cons.1 hl with heq | hl'
          · rw [heq] at hwl; simp at hwl
          · exact hstk w ⟨l, hl', hwl⟩
        · rw [hwk]
          dsimp [phi, stackCost]
          simp
          omega
      | cons v vs =>
        dsimp [walk]
        split_ifs with hv
        · set labels1 := labels.set v.1 (some root) v.isLt
          set stack1 := a.get v :: vs :: more
          have hrem : remCost a labels1 + ((a.get v).length + 1) = remCost a labels :=
            remCost_set a labels v root hv
          have hphi_eq : phi a stack1 labels1 + 1 = phi a ((v :: vs) :: more) labels := by
            dsimp [phi, stackCost, stack1]
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
          have hphi' : phi a stack1 labels1 ≤ f := by omega
          have hv_reach : Reach a root v :=
            hreach v ⟨v :: vs, List.mem_cons_self, List.mem_cons_self⟩
          have hreach' : ∀ w, StackElems stack1 w → Reach a root w := by
            rintro w ⟨l, hl, hwl⟩
            rcases List.mem_cons.1 hl with heq1 | hl1
            · rw [heq1] at hwl; exact hv_reach.tail hwl
            · rcases List.mem_cons.1 hl1 with heq2 | hl2
              · rw [heq2] at hwl
                exact hreach w ⟨v :: vs, List.mem_cons_self, List.mem_cons_of_mem _ hwl⟩
              · exact hreach w ⟨l, List.mem_cons_of_mem _ hl2, hwl⟩
          have hmono1 : ∀ u, labels.get u ≠ none → labels1.get u = labels.get u := by
            intro u hu
            have huv : u ≠ v := fun h => by subst h; exact hu hv
            exact get_set_ne labels v u (some root) v.isLt huv
          have hv1 : labels1.get v = some root := get_set_eq labels v (some root) v.isLt
          have hclosed' : ClosedBelow a labels0 labels1 stack1 := by
            intro u hu0 hu1 w hwu
            by_cases huv : u = v
            · subst huv
              exact Or.inr ⟨a.get u, List.mem_cons_self, hwu⟩
            · have hu : labels.get u ≠ none := by
                rwa [get_set_ne labels v u (some root) v.isLt huv] at hu1
              rcases hclosed u hu0 hu w hwu with hw | ⟨l, hl, hwl⟩
              · left
                rwa [hmono1 w hw]
              · rcases List.mem_cons.1 hl with heq1 | hl'
                · rw [heq1] at hwl
                  rcases List.mem_cons.1 hwl with heq2 | hwl'
                  · left; rw [heq2]; simp [hv1]
                  · exact Or.inr ⟨vs, List.mem_cons_of_mem _ List.mem_cons_self, hwl'⟩
                · exact Or.inr ⟨l, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl'), hwl⟩
          have hnew' : ∀ u, labels0.get u = none → labels1.get u ≠ none →
              labels1.get u = some root ∧ Reach a root u := by
            intro u hu0 hu1
            by_cases huv : u = v
            · subst huv; exact ⟨hv1, hv_reach⟩
            · have hu : labels.get u ≠ none := by
                rwa [get_set_ne labels v u (some root) v.isLt huv] at hu1
              rw [hmono1 u hu]
              exact hnew u hu0 hu
          obtain ⟨hmono, hstk, hcl, hnw, hwk⟩ :=
            ih stack1 labels0 labels1 (work + 1) hphi' hreach' hclosed' hnew'
          refine ⟨?_, ?_, hcl, hnw, ?_⟩
          · intro u hu
            rw [hmono u (by rw [hmono1 u hu]; exact hu), hmono1 u hu]
          · rintro w ⟨l, hl, hwl⟩
            rcases List.mem_cons.1 hl with heq1 | hl'
            · rw [heq1] at hwl
              rcases List.mem_cons.1 hwl with heq2 | hwl'
              · rw [heq2, hmono v (by simp [hv1])]; simp [hv1]
              · exact hstk w ⟨vs, List.mem_cons_of_mem _ List.mem_cons_self, hwl'⟩
            · exact hstk w ⟨l, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl'), hwl⟩
          · rw [hwk]; omega
        · have hv_ne : labels.get v ≠ none := by simpa using hv
          have hphi' : phi a (vs :: more) labels ≤ f := by
            dsimp [phi, stackCost] at hphi ⊢
            simp at hphi ⊢
            omega
          have hreach' : ∀ w, StackElems (vs :: more) w → Reach a root w := by
            rintro w ⟨l, hl, hwl⟩
            rcases List.mem_cons.1 hl with heq | hl'
            · rw [heq] at hwl
              exact hreach w ⟨v :: vs, List.mem_cons_self, List.mem_cons_of_mem _ hwl⟩
            · exact hreach w ⟨l, List.mem_cons_of_mem _ hl', hwl⟩
          have hclosed' : ClosedBelow a labels0 labels (vs :: more) := by
            intro u hu0 hu w hwu
            rcases hclosed u hu0 hu w hwu with hw | ⟨l, hl, hwl⟩
            · exact Or.inl hw
            · rcases List.mem_cons.1 hl with heq1 | hl'
              · rw [heq1] at hwl
                rcases List.mem_cons.1 hwl with heq2 | hwl'
                · rw [heq2]; exact Or.inl hv_ne
                · exact Or.inr ⟨vs, List.mem_cons_self, hwl'⟩
              · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl', hwl⟩
          obtain ⟨hmono, hstk, hcl, hnw, hwk⟩ :=
            ih (vs :: more) labels0 labels (work + 1) hphi' hreach' hclosed' hnew
          refine ⟨hmono, ?_, hcl, hnw, ?_⟩
          · rintro w ⟨l, hl, hwl⟩
            rcases List.mem_cons.1 hl with heq1 | hl'
            · rw [heq1] at hwl
              rcases List.mem_cons.1 hwl with heq2 | hwl'
              · rw [heq2, hmono v hv_ne]; exact hv_ne
              · exact hstk w ⟨vs, List.mem_cons_self, hwl'⟩
            · exact hstk w ⟨l, List.mem_cons_of_mem _ hl', hwl⟩
          · rw [hwk]
            dsimp [phi, stackCost]
            simp
            omega

end WalkAnalysis

section LabelBatchAnalysis

def BatchClosed {n : ℕ} (a : Adjacency n) (labels : Labels n) : Prop :=
  ∀ u w, labels.get u ≠ none → AdjVec a u w → labels.get w ≠ none

theorem batchClosed_reach {n : ℕ} {a : Adjacency n} {labels : Labels n}
    (hc : BatchClosed a labels) {u w : Vertex n} (hu : labels.get u ≠ none)
    (h : Reach a u w) : labels.get w ≠ none := by
  induction h with
  | refl => exact hu
  | tail _ hstep ih => exact hc _ _ ih hstep

def BatchInv {n : ℕ} (a : Adjacency n) (seen : List (Vertex n)) (labels : Labels n) : Prop :=
  BatchClosed a labels ∧
  (∀ u ∈ seen, labels.get u ≠ none) ∧
  (∀ u r, labels.get u = some r → Reach a r u) ∧
  (∀ u w r, labels.get u = some r → Reach a u w → labels.get w = some r)

theorem batchInv_step {n : ℕ} {a : Adjacency n}
    (hsymm : ∀ ⦃x y : Vertex n⦄, AdjVec a x y → AdjVec a y x)
    (hsum : ∑ u : Vertex n, (a.get u).length ≤ 4 * n)
    {seen : List (Vertex n)} {labels : Labels n} (work : ℕ) (v : Vertex n)
    (hinv : BatchInv a seen labels) :
    let res := walk a v (5 * n + 2) [[v]] labels work
    BatchInv a (seen ++ [v]) res.1 ∧
    res.2 + remCost a res.1 = work + 2 + remCost a labels := by
  rcases hinv with ⟨hc, hseen, hreach_back, hcomp⟩
  have hphi : phi a [[v]] labels ≤ 5 * n + 2 := by
    dsimp [phi, stackCost]
    have hrem := remCost_le_total a labels
    simp
    omega
  have hreach0 : ∀ w, StackElems [[v]] w → Reach a v w := by
    rintro w ⟨l, hl, hwl⟩
    rcases List.mem_cons.1 hl with rfl | hl'
    · rcases List.mem_cons.1 hwl with rfl | hwl'
      · exact Relation.ReflTransGen.refl
      · cases hwl'
    · cases hl'
  have hclosed0 : ClosedBelow a labels labels [[v]] := fun u _ hu => False.elim (hu ‹_›)
  have hnew0 : ∀ u, labels.get u = none → labels.get u ≠ none →
      labels.get u = some v ∧ Reach a v u := fun u hu hne => False.elim (hne hu)
  obtain ⟨hmono, hstk, hcl, hnw, hwk⟩ :=
    walk_spec a v (5 * n + 2) [[v]] labels labels work hphi hreach0 hclosed0 hnew0
  dsimp only
  have hv_marked : (walk a v (5 * n + 2) [[v]] labels work).1.get v ≠ none :=
    hstk v ⟨[v], List.mem_cons_self, List.mem_cons_self⟩
  have hc' : BatchClosed a (walk a v (5 * n + 2) [[v]] labels work).1 := by
    intro u w hu_ne huw
    by_cases hu0 : labels.get u = none
    · rcases hcl u hu0 hu_ne w huw with hw | ⟨l, hl, _⟩
      · exact hw
      · cases hl
    · rw [hmono w (hc u w hu0 huw)]
      exact hc u w hu0 huw
  refine ⟨⟨hc', ?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    rcases List.mem_append.1 hu with hus | huv
    · rw [hmono u (hseen u hus)]
      exact hseen u hus
    · simp at huv
      subst huv
      exact hv_marked
  · intro u r hur
    by_cases hu0 : labels.get u = none
    · have hu_ne : (walk a v (5 * n + 2) [[v]] labels work).1.get u ≠ none := by simp [hur]
      obtain ⟨huv, hvu⟩ := hnw u hu0 hu_ne
      rw [huv] at hur
      cases hur
      exact hvu
    · rw [hmono u hu0] at hur
      exact hreach_back u r hur
  · intro u w r hur huw
    by_cases hu0 : labels.get u = none
    · have hu_ne : (walk a v (5 * n + 2) [[v]] labels work).1.get u ≠ none := by simp [hur]
      obtain ⟨huv, hvu⟩ := hnw u hu0 hu_ne
      rw [huv] at hur
      cases hur
      have hv0 : labels.get v = none := by
        by_contra hv0
        have hw_none : ¬ Reach a v u := by
          intro hvu'
          exact (batchClosed_reach hc hv0 hvu') hu0
        exact hw_none hvu
      have hvw : Reach a v w := hvu.trans huw
      have hw0 : labels.get w = none := by
        by_contra hw_ne
        exact (batchClosed_reach hc hw_ne (reach_symm_of_adjSymm hsymm hvw)) hv0
      have hv_res : (walk a v (5 * n + 2) [[v]] labels work).1.get v = some v :=
        (hnw v hv0 hv_marked).1
      have hw_ne' : (walk a v (5 * n + 2) [[v]] labels work).1.get w ≠ none :=
        batchClosed_reach hc' (by simp [hv_res]) hvw
      exact (hnw w hw0 hw_ne').1
    · have hu0' : labels.get u = some r := by rwa [← hmono u hu0]
      have hw0 : labels.get w = some r := hcomp u w r hu0' huw
      rw [hmono w (by simp [hw0])]
      exact hw0
  · rw [hwk]
    dsimp [phi, stackCost]
    simp
    omega

def rep {n : ℕ} (labels : Labels n) (v : Vertex n) : Vertex n :=
  (labels.get v).getD v

theorem labelBatch_spec {n : ℕ} (labels : Labels n) (batch : List (Edge n))
    (hbatch : batch.length ≤ n) :
    let res := labelBatch labels batch
    let edges := batchEdges labels batch
    (∀ u, (res.1.get u).isSome) ∧
    (∀ u, ListReach edges u (rep res.1 u)) ∧
    (∀ u v, ListReach edges u v → rep res.1 u = rep res.1 v) ∧
    res.2 ≤ 7 * n := by
  dsimp only [labelBatch]
  set edges := batchEdges labels batch
  set a := buildAdj edges
  have hedges_len : edges.length ≤ 2 * n := by
    dsimp [edges, batchEdges]
    simp [List.length_append, List.length_map, List.length_finRange]
    omega
  have hsum : ∑ u : Vertex n, (a.get u).length ≤ 4 * n := by
    dsimp [a]
    rw [sum_length_buildAdj]
    omega
  have hsymm : ∀ ⦃x y : Vertex n⦄, AdjVec a x y → AdjVec a y x :=
    fun _ _ h => adjVec_buildAdj_symm edges h
  have hfold : ∀ (vs : List (Vertex n)) (seen : List (Vertex n)) (st : Labels n × ℕ),
      BatchInv a seen st.1 →
      let res := vs.foldl (fun (state : Labels n × ℕ) v => walk a v (5 * n + 2) [[v]] state.1 state.2) st
      BatchInv a (seen ++ vs) res.1 ∧
      res.2 + remCost a res.1 = st.2 + 2 * vs.length + remCost a st.1 := by
    intro vs
    induction vs with
    | nil =>
      intro seen st hinv
      simp [hinv]
    | cons v vs ih =>
      intro seen st hinv
      rw [List.foldl_cons]
      have h1 := batchInv_step hsymm hsum st.2 v hinv
      have h2 := ih (seen ++ [v]) (walk a v (5 * n + 2) [[v]] st.1 st.2) h1.1
      rw [List.append_assoc, List.singleton_append] at h2
      refine ⟨h2.1, ?_⟩
      have h1_eq := h1.2
      have h2_eq := h2.2
      rw [List.length_cons]
      omega
  have hinit : BatchInv a [] (Vector.replicate n none) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u _ hu
      simp at hu
    · intro u hu; cases hu
    · intro u r hur
      simp at hur
    · intro u w r hur
      simp at hur
  obtain ⟨hinv_end, hwork_end⟩ :=
    hfold (List.finRange n) [] (Vector.replicate n none, 0) hinit
  rcases hinv_end with ⟨_, hseen_end, hback_end, hcomp_end⟩
  have hreach_iff : ∀ u v, Reach a u v ↔ ListReach edges u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail ((adjVec_buildAdj_iff edges _ _).1 hstep)
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail ((adjVec_buildAdj_iff edges _ _).2 hstep)
  have hsome : ∀ u, (((List.finRange n).foldl
      (fun (state : Labels n × ℕ) v => walk a v (5 * n + 2) [[v]] state.1 state.2)
      (Vector.replicate n none, 0)).1.get u).isSome := by
    intro u
    have hne := hseen_end u (by simp [List.mem_finRange])
    cases hget : ((List.finRange n).foldl
      (fun (state : Labels n × ℕ) v => walk a v (5 * n + 2) [[v]] state.1 state.2)
      (Vector.replicate n none, 0)).1.get u with
    | none => exact False.elim (hne hget)
    | some _ => rfl
  refine ⟨hsome, ?_, ?_, ?_⟩
  · intro u
    set final := (List.finRange n).foldl
      (fun (state : Labels n × ℕ) v => walk a v (5 * n + 2) [[v]] state.1 state.2)
      (Vector.replicate n none, 0)
    have hu_some := hsome u
    cases hget : final.1.get u with
    | none => simp [hget] at hu_some
    | some r =>
      have hru : Reach a r u := hback_end u r hget
      have hur : Reach a u r := reach_symm_of_adjSymm hsymm hru
      have hrep : rep final.1 u = r := by simp [rep, hget]
      rw [hrep]
      exact (hreach_iff u r).1 hur
  · intro u v huv
    set final := (List.finRange n).foldl
      (fun (state : Labels n × ℕ) v => walk a v (5 * n + 2) [[v]] state.1 state.2)
      (Vector.replicate n none, 0)
    have hu_some := hsome u
    cases hget : final.1.get u with
    | none => simp [hget] at hu_some
    | some r =>
      have hv_get : final.1.get v = some r :=
        hcomp_end u v r hget ((hreach_iff u v).2 huv)
      simp [rep, hget, hv_get]
  · have hrem0 := remCost_le_total a (Vector.replicate n none)
    simp [List.length_finRange] at hwork_end
    omega

end LabelBatchAnalysis

section RunAnalysis

def LabelInv {n : ℕ} (flushed : List (Edge n)) (labels : Labels n) : Prop :=
  (∀ u, ListReach flushed u (rep labels u)) ∧
  (∀ u v, ListReach flushed u v → rep labels u = rep labels v)

theorem listReach_append_left {n : ℕ} {es1 es2 : List (Edge n)} {u v : Vertex n}
    (h : ListReach es1 u v) : ListReach (es1 ++ es2) u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine ih.tail ?_
    rcases hstep with hm | hm
    · exact Or.inl (List.mem_append_left _ hm)
    · exact Or.inr (List.mem_append_left _ hm)

theorem listReach_batchEdges_of_flushed {n : ℕ} {flushed batch : List (Edge n)} {labels : Labels n}
    (hinv : LabelInv flushed labels) {x y : Vertex n} (h : ListAdj flushed x y) :
    ListReach (batchEdges labels batch) x y := by
  have hrep : rep labels x = rep labels y := hinv.2 x y (Relation.ReflTransGen.single h)
  have h1 : ListAdj (batchEdges labels batch) x (rep labels x) :=
    Or.inl (List.mem_append_left _ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩))
  have h2 : ListAdj (batchEdges labels batch) (rep labels x) y := by
    rw [hrep]
    exact Or.inr (List.mem_append_left _ (List.mem_map.2 ⟨y, List.mem_finRange y, rfl⟩))
  exact (Relation.ReflTransGen.single h1).tail h2

theorem listReach_batchEdges_iff {n : ℕ} {flushed batch : List (Edge n)} {labels : Labels n}
    (hinv : LabelInv flushed labels) (u v : Vertex n) :
    ListReach (batchEdges labels batch) u v ↔ ListReach (flushed ++ batch) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep with hmem | hmem <;>
        simp only [batchEdges, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hmem
      · rcases hmem with ⟨x, hx⟩ | hmem
        · cases hx
          exact listReach_append_left (hinv.1 _)
        · exact Relation.ReflTransGen.single (Or.inl (List.mem_append_right _ hmem))
      · rcases hmem with ⟨x, hx⟩ | hmem
        · cases hx
          exact listReach_symm (listReach_append_left (hinv.1 _))
        · exact Relation.ReflTransGen.single (Or.inr (List.mem_append_right _ hmem))
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep with hmem | hmem <;> rw [List.mem_append] at hmem
      · rcases hmem with hf | hb
        · exact listReach_batchEdges_of_flushed hinv (Or.inl hf)
        · exact Relation.ReflTransGen.single (Or.inl (List.mem_append_right _ hb))
      · rcases hmem with hf | hb
        · exact listReach_batchEdges_of_flushed hinv (Or.inr hf)
        · exact Relation.ReflTransGen.single (Or.inr (List.mem_append_right _ hb))

theorem labelInv_flush {n : ℕ} {flushed : List (Edge n)} {s : State n}
    (hinv : LabelInv flushed s.labels) (hb : s.batch.length ≤ n) :
    LabelInv (flushed ++ s.batch) (flush s).labels ∧
    (∀ u, ((flush s).labels.get u).isSome) ∧
    (flush s).work ≤ s.work + 10 * n + s.count := by
  obtain ⟨hsome, h1, h2, hwk⟩ := labelBatch_spec s.labels s.batch hb
  refine ⟨⟨?_, ?_⟩, hsome, ?_⟩
  · intro u
    exact (listReach_batchEdges_iff hinv u _).1 (h1 u)
  · intro u v huv
    exact h2 u v ((listReach_batchEdges_iff hinv u v).2 huv)
  · dsimp [flush]
    omega

def StateRel {n : ℕ} (seenEdges : List (Edge n)) (vCost : ℕ) (s : State n) : Prop :=
  s.batch.length = s.count ∧
  (0 < n → s.count < n) ∧
  s.work + 11 * s.count ≤ vCost + 12 * seenEdges.length ∧
  ∃ flushed : List (Edge n),
    LabelInv flushed s.labels ∧
    flushed.length + s.batch.length = seenEdges.length ∧
    ∀ x y, ListAdj (flushed ++ s.batch) x y ↔ ListAdj seenEdges x y

theorem stateRel_bumpWork {n : ℕ} {seenEdges : List (Edge n)} {vCost : ℕ} {s : State n}
    (h : StateRel seenEdges vCost s) :
    StateRel seenEdges (vCost + 1) { s with work := s.work + 1 } := by
  rcases h with ⟨hl, hcnt, hwk, flushed, hinv, hlen, hadj⟩
  exact ⟨hl, hcnt, by simp; omega, flushed, hinv, hlen, hadj⟩

theorem stateRel_readEdge {n : ℕ} {seenEdges : List (Edge n)} {vCost : ℕ} {s : State n}
    (e : Edge n) (h : StateRel seenEdges vCost s) :
    StateRel (seenEdges ++ [e]) vCost (readEdge s e) := by
  rcases h with ⟨hl, hcnt, hwk, flushed, hinv, hlen, hadj⟩
  have hn : 0 < n := Fin.pos e.1
  have hcnt_lt : s.count < n := hcnt hn
  set s1 : State n := ⟨s.labels, e :: s.batch, s.count + 1, s.work + 1⟩
  have hlen1 : s1.batch.length = s1.count := by simp [s1, hl]
  have hadj1 : ∀ x y, ListAdj (flushed ++ (e :: s.batch)) x y ↔ ListAdj (seenEdges ++ [e]) x y := by
    intro x y
    simp only [ListAdj, List.mem_append, List.mem_cons]
    have hxy := hadj x y
    simp only [ListAdj, List.mem_append] at hxy
    tauto
  dsimp [readEdge]
  change (if s1.count = n then flush s1 else s1) |> StateRel (seenEdges ++ [e]) vCost
  split_ifs with heq
  · have hb1 : s1.batch.length ≤ n := by dsimp [s1]; omega
    have hflush := labelInv_flush (s := s1) hinv hb1
    have hcnt1_eq : s1.count = n := heq
    refine ⟨rfl, fun _ => hn, ?_, flushed ++ s1.batch, hflush.1, ?_, ?_⟩
    · simp only [flush, List.length_append, List.length_singleton]
      have hw := hflush.2.2
      have hs1w : s1.work = s.work + 1 := rfl
      have hs1c : s1.count = s.count + 1 := rfl
      dsimp [flush] at hw
      omega
    · simp only [flush, List.length_append, List.length_nil, Nat.add_zero, List.length_singleton]
      dsimp [s1]
      omega
    · simp only [flush, List.append_nil]
      exact hadj1
  · have hlt' : s1.count < n := by
      have : s1.count ≤ n := by dsimp [s1]; omega
      omega
    refine ⟨hlen1, fun _ => hlt', ?_, flushed, hinv, ?_, hadj1⟩
    · simp [s1, List.length_append]
      omega
    · simp [s1]; omega

theorem stateRel_foldl_row {n : ℕ} (u : Vertex n) (vs : List (Vertex n)) :
    ∀ (seenEdges : List (Edge n)) (vCost : ℕ) (s : State n),
      StateRel seenEdges vCost s →
      StateRel (seenEdges ++ vs.map fun v => (u, v)) vCost
        (vs.foldl (fun state v => readEdge state (u, v)) s) := by
  induction vs with
  | nil =>
    intro seenEdges vCost s hs
    simpa using hs
  | cons v vs ih =>
    intro seenEdges vCost s hs
    rw [List.foldl_cons, List.map_cons, ← List.singleton_append, ← List.append_assoc]
    exact ih (seenEdges ++ [(u, v)]) vCost (readEdge s (u, v)) (stateRel_readEdge (u, v) hs)

theorem stateRel_foldl_rows {n : ℕ} (rows : Rows n) (us : List (Vertex n)) :
    ∀ (seenEdges : List (Edge n)) (vCost : ℕ) (s : State n),
      StateRel seenEdges vCost s →
      StateRel (seenEdges ++ us.flatMap fun u => (rows u).map fun v => (u, v))
        (vCost + us.length)
        (us.foldl (fun state u =>
          (rows u).foldl (fun state v => readEdge state (u, v)) { state with work := state.work + 1 }) s) := by
  induction us with
  | nil =>
    intro seenEdges vCost s hs
    simpa using hs
  | cons u us ih =>
    intro seenEdges vCost s hs
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc, List.length_cons]
    have h1 := stateRel_foldl_row u (rows u) seenEdges (vCost + 1) _ (stateRel_bumpWork hs)
    have h2 := ih _ (vCost + 1) _ h1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2

theorem run_spec {n : ℕ} (rows : Rows n) :
    LabelInv (allEdges rows) (run rows).labels ∧
    (∀ u, ((run rows).labels.get u).isSome) ∧
    (run rows).work + n ≤ 20 * (n + edgeCount rows + 1) := by
  have hinit : StateRel ([] : List (Edge n)) 0 ⟨Vector.replicate n none, [], 0, 0⟩ := by
    refine ⟨rfl, fun hn => hn, by simp, [], ⟨?_, ?_⟩, rfl, ?_⟩
    · intro u
      simp [rep]
      exact Relation.ReflTransGen.refl
    · intro u v huv
      cases huv with
      | refl => rfl
      | tail _ hstep =>
        rcases hstep with hmem | hmem <;> cases hmem
    · intro x y; simp [ListAdj]
  set s_pre : State n := (List.finRange n).foldl (fun state u =>
    (rows u).foldl (fun state v => readEdge state (u, v)) { state with work := state.work + 1 })
    ⟨Vector.replicate n none, [], 0, 0⟩
  have hfold := stateRel_foldl_rows rows (List.finRange n) [] 0 ⟨Vector.replicate n none, [], 0, 0⟩ hinit
  simp only [List.nil_append, List.length_finRange, Nat.zero_add] at hfold
  change StateRel (allEdges rows) n s_pre at hfold
  rcases hfold with ⟨hl, hcnt, hwk, flushed, hinv, hlen, hadj⟩
  have hb : s_pre.batch.length ≤ n := by
    by_cases hn : 0 < n
    · have := hcnt hn; omega
    · have hn0 : n = 0 := by omega
      subst hn0
      have he0 : (allEdges rows).length = 0 := by
        simp [allEdges, List.finRange_zero]
      omega
  obtain ⟨hinv', hsome', hwk'⟩ := labelInv_flush hinv hb
  have hreach_eq : ∀ u v, ListReach (flushed ++ s_pre.batch) u v ↔ ListReach (allEdges rows) u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail ((hadj _ _).1 hstep)
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail ((hadj _ _).2 hstep)
  change LabelInv (allEdges rows) (flush s_pre).labels ∧
    (∀ u, ((flush s_pre).labels.get u).isSome) ∧
    (flush s_pre).work + n ≤ 20 * (n + edgeCount rows + 1)
  refine ⟨⟨?_, ?_⟩, hsome', ?_⟩
  · intro u
    exact (hreach_eq u _).1 (hinv'.1 u)
  · intro u v huv
    exact hinv'.2 u v ((hreach_eq u v).2 huv)
  · rw [← length_allEdges rows]
    omega

theorem answer_iff_weaklyConnected {n : ℕ} (rows : Rows n) :
    answer (run rows).labels = true ↔ WeaklyConnected rows := by
  obtain ⟨hinv, hsome, _⟩ := run_spec rows
  cases n with
  | zero =>
    simp [answer, WeaklyConnected]
  | succ m =>
    dsimp [answer, WeaklyConnected]
    rw [List.all_eq_true]
    constructor
    · intro hall
      refine ⟨Nat.succ_pos m, fun u v => ?_⟩
      have hu := hall u (List.mem_finRange u)
      have hv := hall v (List.mem_finRange v)
      simp only [beq_iff_eq] at hu hv
      have hs0 := hsome 0
      cases hg0 : (run rows).labels.get 0 with
      | none => simp [hg0] at hs0
      | some r0 =>
        have hru : rep (run rows).labels u = r0 := by
          dsimp [rep]; rw [hu, hg0]; rfl
        have hrv : rep (run rows).labels v = r0 := by
          dsimp [rep]; rw [hv, hg0]; rfl
        have hr0 : rep (run rows).labels 0 = r0 := by
          dsimp [rep]; rw [hg0]; rfl
        have hu0 : ListReach (allEdges rows) u r0 := by
          rw [← hru]; exact hinv.1 u
        have hv0 : ListReach (allEdges rows) v r0 := by
          rw [← hrv]; exact hinv.1 v
        exact (reflTransGen_adj_iff_listReach rows u v).2
          (hu0.trans (listReach_symm hv0))
    · rintro ⟨_, hconn⟩ v _
      have hv0 : ListReach (allEdges rows) v 0 :=
        (reflTransGen_adj_iff_listReach rows v 0).1 (hconn v 0)
      have hrep := hinv.2 v 0 hv0
      have hsv := hsome v
      have hs0 := hsome 0
      cases hgv : (run rows).labels.get v with
      | none => simp [hgv] at hsv
      | some rv =>
        cases hg0 : (run rows).labels.get 0 with
        | none => simp [hg0] at hs0
        | some r0 =>
          dsimp [rep] at hrep
          rw [hgv, hg0] at hrep
          simp only [Option.getD_some] at hrep
          simp [hrep]

end RunAnalysis

end OMA.P_mo_209892

theorem OMA.solution : type_of% @OMA.S_mo_209892.main := by
  intro n rows
  obtain ⟨_, _, hwk⟩ := OMA.P_mo_209892.run_spec rows
  refine ⟨OMA.P_mo_209892.answer_iff_weaklyConnected rows, hwk, ?_⟩
  dsimp [OMA.S_mo_209892.workingWords]
  omega
