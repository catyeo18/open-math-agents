import OMAStatements.S_arxiv_1804_08475
import Mathlib

namespace OMA.P_arxiv_1804_08475

theorem conj_commute {Γ G Y : Type*} [Group Γ] [Group G]
    (σ : Γ →* MulAut G) (μ : Γ →* Equiv.Perm Y) (l : G →* Equiv.Perm Y)
    (hcompat : ∀ s g, μ s * l g = l (σ s g) * μ s)
    (a : Γ → Equiv.Perm Y)
    (hcomm : ∀ s g, Commute (a s) (l g)) (s t : Γ) (g : G) :
    Commute (μ s * a t * (μ s)⁻¹) (l g) := by
  have hg : l g = μ s * l ((σ s).symm g) * (μ s)⁻¹ := by
    rw [hcompat, MulEquiv.apply_symm_apply]
    group
  rw [hg]
  have h := (hcomm t ((σ s).symm g)).eq
  unfold Commute SemiconjBy
  calc μ s * a t * (μ s)⁻¹ * (μ s * l ((σ s).symm g) * (μ s)⁻¹)
      = μ s * (a t * l ((σ s).symm g)) * (μ s)⁻¹ := by group
    _ = μ s * (l ((σ s).symm g) * a t) * (μ s)⁻¹ := by rw [h]
    _ = μ s * l ((σ s).symm g) * (μ s)⁻¹ * (μ s * a t * (μ s)⁻¹) := by group

theorem prod_formula {Γ G Y : Type*} [Group Γ] [Group G]
    (σ : Γ →* MulAut G) (μ : Γ →* Equiv.Perm Y) (l : G →* Equiv.Perm Y)
    (hcompat : ∀ s g, μ s * l g = l (σ s g) * μ s)
    (c : Γ → G) (a : Γ → Equiv.Perm Y)
    (hcomm : ∀ s g, Commute (a s) (l g)) (s t : Γ) :
    (a s * l (c s) * μ s) * (a t * l (c t) * μ t) =
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
  have hB := (conj_commute σ μ l hcompat a hcomm s t (c s)).eq
  have h2 := hcompat s (c t)
  rw [map_mul μ, map_mul l]
  calc a s * l (c s) * μ s * (a t * l (c t) * μ t)
      = a s * l (c s) * (μ s * a t * (μ s)⁻¹) * (μ s * l (c t)) * μ t := by group
    _ = a s * (l (c s) * (μ s * a t * (μ s)⁻¹)) * (l (σ s (c t)) * μ s) * μ t := by
        rw [h2]; group
    _ = a s * ((μ s * a t * (μ s)⁻¹) * l (c s)) * (l (σ s (c t)) * μ s) * μ t := by
        rw [hB]
    _ = a s * (μ s * a t * (μ s)⁻¹) * (l (c s) * l (σ s (c t))) * (μ s * μ t) := by
        group

theorem step_iff {Γ G Y : Type*} [Group Γ] [Group G]
    (σ : Γ →* MulAut G) (μ : Γ →* Equiv.Perm Y) (l : G →* Equiv.Perm Y)
    (hcompat : ∀ s g, μ s * l g = l (σ s g) * μ s)
    (c : Γ → G) (a : Γ → Equiv.Perm Y)
    (hcomm : ∀ s g, Commute (a s) (l g)) (s t : Γ) :
    (a (s * t) * l (c (s * t)) * μ (s * t) =
      (a s * l (c s) * μ s) * (a t * l (c t) * μ t)) ↔
      a s * (μ s * a t * (μ s)⁻¹) *
        l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ = 1 := by
  rw [prod_formula σ μ l hcompat c a hcomm s t, mul_right_cancel_iff,
    map_mul l (c s * σ s (c t)), map_inv, ← mul_assoc (a s * (μ s * a t * (μ s)⁻¹))]
  constructor
  · intro h
    rw [← h]
    group
  · intro h
    have h' : a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) =
        a (s * t) * l (c (s * t)) := by
      calc a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t))
          = (a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) *
              (l (c (s * t)))⁻¹ * (a (s * t))⁻¹) * (a (s * t) * l (c (s * t))) := by
            group
        _ = a (s * t) * l (c (s * t)) := by rw [h, one_mul]
    exact h'.symm

theorem solution_main : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    rw [← step_iff σ μ l hcompat c a hcomm s t, ← hμ₀, ← hμ₀, ← hμ₀, map_mul]
  · intro h
    refine ⟨MonoidHom.mk' (fun s => a s * l (c s) * μ s) ?_, fun s => rfl⟩
    intro s t
    exact (step_iff σ μ l hcompat c a hcomm s t).2 (h s t)

end OMA.P_arxiv_1804_08475

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main :=
  OMA.P_arxiv_1804_08475.solution_main
