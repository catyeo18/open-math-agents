import OMAStatements.S_mo_242004
open OMA.S_mo_242004

lemma mo242004_card_le_sum (s : Multiset ℕ) (h : ∀ a ∈ s, 0 < a) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have hs : ∀ b ∈ s, 0 < b := fun b hb => h b (by simp [hb])
    have hcard := ih hs
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_242004.main := by
  intro g hg
  let d := fun p : Nat.Partition (2*g-2) => 2*g+p.parts.card-1
  change IsGreatest (Set.range d) (4*g-3) ∧ 4*g-3 < ∑ p, d p
  let p : Nat.Partition (2*g-2) := ⟨Multiset.replicate (2*g-2) 1, by
    intro i hi
    have hi' : i = 1 := Multiset.eq_of_mem_replicate hi
    omega, by simp⟩
  have hp : p.parts.card = 2*g-2 := by simp [p]
  have hdp : d p = 4*g-3 := by
    dsimp only [d]
    omega
  constructor
  · refine ⟨⟨p, hdp⟩, ?_⟩
    rintro _ ⟨r, rfl⟩
    have hc := mo242004_card_le_sum r.parts (fun _ hi => r.parts_pos hi)
    rw [r.parts_sum] at hc
    dsimp only [d]
    omega
  · have hn : 0 < 2*g-2 := by omega
    let q : Nat.Partition (2*g-2) := ⟨{2*g-2}, by simp_all, by simp⟩
    have hq : q.parts.card = 1 := by simp [q]
    have hqp : q ≠ p := by
      intro h
      have hc := congrArg (fun r : Nat.Partition (2*g-2) => r.parts.card) h
      change q.parts.card = p.parts.card at hc
      omega
    have hqmem : q ∈ (Finset.univ : Finset (Nat.Partition (2*g-2))).erase p :=
      Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ _⟩
    have hle : d q ≤ ∑ r ∈ (Finset.univ : Finset (Nat.Partition (2*g-2))).erase p, d r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqmem
    have hpos : 0 < d q := by
      dsimp only [d]
      omega
    have he := Finset.sum_erase_add (Finset.univ : Finset (Nat.Partition (2*g-2))) d (Finset.mem_univ p)
    omega
