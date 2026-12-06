import OMAReductions.R_Erdos640_erdos_640_R2
import Mathlib

-- Step Erdos640.erdos_640.R2.H1
-- Credit: @YevhenDiachenko0
-- Proof: take N = 3. A graph of chromatic number at least 3 is not 2-colorable, so it has a
-- closed walk of odd length (two_colorable_iff_forall_loop_even). A shortest-split induction turns
-- an odd closed walk into an odd cycle. A 2-coloring of the subgraph induced on the cycle would
-- make every closed walk inside it even, so that induced subgraph has chromatic number at least 3.

namespace OMA.P_Erdos640R2H1

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma odd_cycle_of_odd_loop : ∀ (n : ℕ) (u : V) (w : G.Walk u u), w.length ≤ n →
    Odd w.length → ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ Odd c.length := by
  classical
  intro n
  induction n with
  | zero =>
    intro u w hw ho
    have : w.length = 0 := by omega
    rw [this] at ho
    exact absurd ho (by decide)
  | succ n ih =>
    intro u w hw ho
    cases w with
    | nil => exact absurd ho (by simp)
    | @cons _ a _ h p =>
      by_cases hp : p.IsPath
      · by_cases he : s(u, a) ∈ p.edges
        · have h1 : p.length = 1 := hp.length_eq_one_of_mem_edges (by rwa [Sym2.eq_swap])
          rw [Walk.length_cons, h1] at ho
          exact absurd ho (by decide)
        · exact ⟨u, Walk.cons h p, (Walk.cons_isCycle_iff p h).2 ⟨hp, he⟩, ho⟩
      · rw [Walk.isPath_def, List.nodup_iff_count_le_one] at hp
        push Not at hp
        obtain ⟨x, hx2⟩ := hp
        have hx : x ∈ p.support := List.count_pos_iff.1 (by omega)
        have hsplit := p.take_spec hx
        have hcount : p.support.count x =
            (p.takeUntil x hx).support.count x + (p.dropUntil x hx).support.tail.count x := by
          conv_lhs => rw [← hsplit]
          rw [Walk.support_append, List.count_append]
        rw [Walk.count_support_takeUntil_eq_one] at hcount
        have hxt : x ∈ (p.dropUntil x hx).support.tail := List.count_pos_iff.1 (by omega)
        have hlen := congrArg Walk.length hsplit
        rw [Walk.length_append] at hlen
        generalize p.takeUntil x hx = q₁ at hlen
        generalize p.dropUntil x hx = r at hxt hlen
        cases r with
        | nil => simp at hxt
        | @cons _ y _ h' r' =>
          rw [Walk.support_cons, List.tail_cons] at hxt
          have hsplit' := r'.take_spec hxt
          have hlen' := congrArg Walk.length hsplit'
          rw [Walk.length_append] at hlen'
          generalize r'.takeUntil x hxt = t at hlen'
          generalize r'.dropUntil x hxt = q₂ at hlen'
          rw [Walk.length_cons] at hlen ho hw
          have hsum : (Walk.cons h' t).length + (Walk.cons h (q₁.append q₂)).length =
              p.length + 1 := by
            simp only [Walk.length_cons, Walk.length_append]
            omega
          rcases Nat.even_or_odd (Walk.cons h' t).length with he | hod
          · have hod2 : Odd (Walk.cons h (q₁.append q₂)).length := by
              rcases he with ⟨k, hk⟩
              rcases ho with ⟨m, hm⟩
              exact ⟨m - k, by omega⟩
            exact ih u _ (by simp only [Walk.length_cons, Walk.length_append] at hsum ⊢; omega) hod2
          · exact ih x _ (by simp only [Walk.length_cons, Walk.length_append] at hsum ⊢; omega) hod

lemma parity_of_coloring (S : Set V) (f : V → Bool)
    (hf : ∀ x y, x ∈ S → y ∈ S → G.Adj x y → f x ≠ f y) :
    ∀ {a b : V} (p : G.Walk a b), (∀ x ∈ p.support, x ∈ S) → (Even p.length ↔ f a = f b) := by
  intro a b p
  induction p with
  | nil => intro _; simp
  | @cons a v b h p ih =>
    intro hS
    have ha : a ∈ S := hS a (by simp)
    have hv : v ∈ S := hS v (by simp)
    have hrest := ih (fun x hx => hS x (by simp [hx]))
    have hne := hf a v ha hv h
    rw [Walk.length_cons, Nat.even_add_one, hrest]
    cases hfa : f a <;> cases hfv : f v <;> cases hfb : f b <;> simp_all

lemma three_le_induce {v : V} (c : G.Walk v v) (ho : Odd c.length) :
    (3 : ℕ∞) ≤ (G.induce {x | x ∈ c.support}).chromaticNumber := by
  by_contra h
  have h' : (G.induce {x | x ∈ c.support}).chromaticNumber ≤ 2 :=
    Order.le_of_lt_add_one <| not_le.mp h
  obtain ⟨col⟩ := chromaticNumber_le_iff_colorable.mp h'
  classical
  let f : V → Bool := fun x => if hx : x ∈ {x | x ∈ c.support} then decide (col ⟨x, hx⟩ = 0) else false
  have hf : ∀ x y, x ∈ {x | x ∈ c.support} → y ∈ {x | x ∈ c.support} → G.Adj x y → f x ≠ f y := by
    intro x y hx hy hxy
    have hne : col ⟨x, hx⟩ ≠ col ⟨y, hy⟩ := col.valid (by simpa using hxy)
    simp only [f, dif_pos hx, dif_pos hy]
    revert hne
    generalize col ⟨x, hx⟩ = i
    generalize col ⟨y, hy⟩ = j
    revert i j
    decide
  have := (parity_of_coloring _ f hf c (fun x hx => hx)).2 rfl
  exact (Nat.not_even_iff_odd.2 ho) this

theorem h1 : OMA.R_Erdos640_erdos_640_R2.H1 := by
  refine ⟨3, fun n G hG => ?_⟩
  have hG' : (3 : ℕ∞) ≤ G.chromaticNumber := by exact_mod_cast hG
  have hnc : ¬ G.Colorable 2 := by
    intro hc
    have := hc.chromaticNumber_le
    have h32 : (3 : ℕ∞) ≤ 2 := hG'.trans (by exact_mod_cast this)
    exact absurd h32 (by decide)
  rw [two_colorable_iff_forall_loop_even] at hnc
  push Not at hnc
  obtain ⟨u, w, hw⟩ := hnc
  obtain ⟨v, c, hc, hco⟩ := odd_cycle_of_odd_loop w.length u w le_rfl (Nat.not_even_iff_odd.1 hw)
  exact ⟨v, c, hc, hco, three_le_induce c hco⟩

end OMA.P_Erdos640R2H1

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R2.H1 :=
  OMA.P_Erdos640R2H1.h1
