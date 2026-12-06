import OMAStatements.S_mo_408944
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  intro V E _ _ _ G _ src dst hG hadj _ hbal
  intro H N
  have key : ∀ v : V, Nat.card {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)}
      = #{e : E | src e = v} := by
    intro v
    have e1 : Nat.card {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)}
        = Nat.card {e : E // src e = v} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro e
      simp only [Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, fun h' => (G.ne_of_adj (hadj e)) (h.trans h'.symm)⟩
    rw [e1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have conn : ∀ v : V, (G.induce ({v} : Set V)).Connected := by
    intro v
    have : Subsingleton ({v} : Set V) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
    exact SimpleGraph.Connected.mk SimpleGraph.Preconnected.of_subsingleton
  have hN : N = 2 * ∑ v ∈ H, #{e : E | src e = v} := by
    show ∑ v ∈ H, (#{e : E | src e = v} + #{e : E | dst e = v}) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [← hbal v, two_mul]
  by_cases hH : H.Nonempty
  · obtain ⟨v, _, hmax⟩ := Finset.exists_max_image H (fun v => #{e : E | src e = v}) hH
    refine ⟨{v}, conn v, ?_⟩
    rw [key, hN, mul_assoc]
    apply Nat.mul_le_mul_left
    have := Finset.sum_le_card_nsmul H (fun v => #{e : E | src e = v}) _ hmax
    simpa using this
  · rw [Finset.not_nonempty_iff_eq_empty] at hH
    obtain ⟨v⟩ := hG.nonempty
    refine ⟨{v}, conn v, ?_⟩
    rw [hN, hH]
    simp
