import OMAStatements.S_mo_435179
import Mathlib

theorem OMA.aux_mo {L : Type*} [HeytingAlgebra L] (w : L)
    (h : ∀ a : L, ((aᶜ ⇨ w) ⊓ ((aᶜ)ᶜ ⇨ w)) ≤ w) (l : List L) (hl : ∀ u ∈ l, (uᶜ)ᶜ = u) :
    ∀ x : L, x ⊓ l.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ w → x ≤ w := by
  induction l with
  | nil => intro x hx; simpa using hx
  | cons u l ih =>
    intro x hx
    simp only [List.foldr] at hx
    have hu : (uᶜ)ᶜ = u := hl u (by simp)
    have hl' : ∀ v ∈ l, (vᶜ)ᶜ = v := fun v hv => hl v (by simp [hv])
    apply ih hl' x
    have h1 : x ⊓ l.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ uᶜ ⇨ w := by
      rw [le_himp_iff]
      refine le_trans ?_ hx
      refine le_inf (le_trans inf_le_left inf_le_left) (le_inf ?_ (le_trans inf_le_left inf_le_right))
      exact le_trans inf_le_right le_sup_right
    have h2 : x ⊓ l.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ (uᶜ)ᶜ ⇨ w := by
      rw [hu, le_himp_iff]
      refine le_trans ?_ hx
      refine le_inf (le_trans inf_le_left inf_le_left) (le_inf ?_ (le_trans inf_le_left inf_le_right))
      exact le_trans inf_le_right le_sup_left
    exact le_trans (le_inf h1 h2) (h u)

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  constructor
  · intro h a
    have hwm : w ≤ (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w) := le_inf le_himp le_himp
    have key : (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w) ⊓ (aᶜ ⊔ aᶜᶜ) ≤ w := by
      rw [inf_sup_left]
      apply sup_le
      · exact le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
      · exact le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
    have hm := h _ hwm ⟨[aᶜ], by simp [compl_compl_compl], ?_⟩
    · rw [hm]
    · simp only [List.foldr, inf_top_eq]
      apply le_antisymm
      · exact le_inf key inf_le_right
      · exact inf_le_inf_right _ hwm
  · intro h v hwv ⟨us, hus, heq⟩
    apply le_antisymm _ hwv
    apply OMA.aux_mo w h us hus v
    rw [heq]
    exact inf_le_left
