import OMAStatements.S_mo_333463
import Mathlib

open CategoryTheory CategoryTheory.Limits MonoidalCategory

lemma unit_end_comm {C : Type*} [Category C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    f ≫ g = g ≫ f := by
  have hl : ∀ h : 𝟙_ C ⟶ 𝟙_ C, h = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ h) ≫ (λ_ (𝟙_ C)).hom := by
    intro h; simp
  have hr : ∀ h : 𝟙_ C ⟶ 𝟙_ C, h = (ρ_ (𝟙_ C)).inv ≫ (h ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
    intro h; simp
  have hl' : ∀ h : 𝟙_ C ⟶ 𝟙_ C, h = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ h) ≫ (ρ_ (𝟙_ C)).hom := by
    intro h
    have e1 : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := unitors_equal
    have e2 : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := unitors_inv_equal
    rw [← e1, ← e2]; exact hl h
  calc f ≫ g = ((ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) ≫
        ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom) := by rw [← hr f, ← hl' g]
    _ = (ρ_ (𝟙_ C)).inv ≫ ((f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g)) ≫ (ρ_ (𝟙_ C)).hom := by simp
    _ = (ρ_ (𝟙_ C)).inv ≫ ((𝟙_ C ◁ g) ≫ (f ▷ 𝟙_ C)) ≫ (ρ_ (𝟙_ C)).hom := by
        rw [whisker_exchange]
    _ = ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom) ≫
        ((ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) := by simp
    _ = g ≫ f := by rw [← hr f, ← hl' g]

theorem OMA.solution : type_of% @OMA.S_mo_333463.main := by
  intro K _ C _ _ _ _ _ n S _ hS φ
  have hcomm : ∀ f g : End (𝟙_ C), f * g = g * f := by
    intro f g
    rw [End.mul_def, End.mul_def]
    exact unit_end_comm g f
  refine ⟨hcomm, ?_⟩
  letI : CommRing (End (𝟙_ C)) := { (inferInstance : Ring (End (𝟙_ C))) with mul_comm := hcomm }
  have hart : IsArtinianRing (End (𝟙_ C)) := IsArtinianRing.of_finite K (End (𝟙_ C))
  have hred : IsReduced (End (𝟙_ C)) := by
    constructor
    rintro f ⟨k, hk⟩
    -- transport to the biproduct
    let g : End (⨁ S) := φ.conj f
    have hgk : g ^ k = 0 := by
      show (φ.conj f) ^ k = 0
      rw [← map_pow, hk, Iso.conj_apply]
      simp
    have hcomm' : ∀ a b : End (⨁ S), a * b = b * a := by
      intro a b
      have := hcomm (φ.conj.symm a) (φ.conj.symm b)
      have := congrArg φ.conj this
      simpa [map_mul] using this
    have hoff : ∀ i j, i ≠ j → biproduct.ι S i ≫ g ≫ biproduct.π S j = 0 := by
      intro i j hij
      have hc := hcomm' (biproduct.π S j ≫ biproduct.ι S j) g
      rw [End.mul_def, End.mul_def] at hc
      calc biproduct.ι S i ≫ g ≫ biproduct.π S j
          = biproduct.ι S i ≫ (g ≫ biproduct.π S j ≫ biproduct.ι S j) ≫ biproduct.π S j := by
            simp
        _ = biproduct.ι S i ≫ (biproduct.π S j ≫ biproduct.ι S j ≫ g) ≫ biproduct.π S j := by
            rw [hc]; simp only [Category.assoc]
        _ = 0 := by
            simp only [Category.assoc]
            rw [biproduct.ι_π_ne_assoc _ hij, zero_comp]
    let d : ∀ i, End (S i) := fun i => biproduct.ι S i ≫ g ≫ biproduct.π S i
    have hdiag : ∀ i, biproduct.ι S i ≫ g = d i ≫ biproduct.ι S i := by
      intro i
      calc biproduct.ι S i ≫ g = biproduct.ι S i ≫ g ≫ 𝟙 (⨁ S) := by simp
        _ = ∑ j, (biproduct.ι S i ≫ g ≫ biproduct.π S j) ≫ biproduct.ι S j := by
            rw [← biproduct.total, Preadditive.comp_sum, Preadditive.comp_sum]
            simp
        _ = d i ≫ biproduct.ι S i := by
            rw [Finset.sum_eq_single i]
            · intro j _ hj; rw [hoff i j (Ne.symm hj), zero_comp]
            · intro h; exact absurd (Finset.mem_univ i) h
    have hpow : ∀ i (m : ℕ), biproduct.ι S i ≫ (g ^ m : End (⨁ S)) =
        (d i ^ m : End (S i)) ≫ biproduct.ι S i := by
      intro i m
      induction m with
      | zero => simp [End.one_def]
      | succ m ih =>
        rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc, hdiag, Category.assoc,
          ih]
        simp only [d, Category.assoc]
    have hd0 : ∀ i, d i = 0 := by
      intro i
      by_contra hne
      have hiso : IsIso (d i) := isIso_of_hom_simple hne
      have hz : (d i ^ k : End (S i)) = 0 := by
        have h1 := hpow i k
        rw [hgk, comp_zero] at h1
        have h2 := congrArg (· ≫ biproduct.π S i) h1
        simp only [zero_comp, Category.assoc, biproduct.ι_π_self, Category.comp_id] at h2
        exact h2.symm
      have hnz : ∀ m : ℕ, (d i ^ m : End (S i)) ≠ 0 := by
        intro m
        induction m with
        | zero => simpa [End.one_def] using id_nonzero (S i)
        | succ m ih =>
          intro h
          rw [pow_succ, End.mul_def] at h
          apply ih
          rw [← cancel_epi (d i), h, comp_zero]
      exact hnz k hz
    have hg0 : g = 0 := by
      apply biproduct.hom_ext'
      intro i
      rw [hdiag, hd0, zero_comp, comp_zero]
    have : f = φ.conj.symm g := by simp [g]
    rw [this, hg0]
    simp [Iso.conj_apply]
  exact IsArtinianRing.isSemisimpleRing_of_isReduced (End (𝟙_ C))
