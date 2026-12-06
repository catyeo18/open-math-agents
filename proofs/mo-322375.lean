import OMAStatements.S_mo_322375

open OMA.S_mo_322375
open scoped BigOperators InnerProductSpace

namespace KernelConstruction

noncomputable def gram {X : Type} (K : Matrix X X ℝ) :
    (X →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun i => Finsupp.linearCombination ℝ (fun j => K i j))

lemma gram_apply {X : Type} (K : Matrix X X ℝ) (f g : X →₀ ℝ) :
    gram K f g = f.sum (fun i a => g.sum (fun j b => a * (b * K i j))) := by
  simp [gram, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Finset.mul_sum, smul_eq_mul]

lemma gram_comm {X : Type} {K : Matrix X X ℝ} (hK : K.PosSemidef) (f g : X →₀ ℝ) :
    gram K f g = gram K g f := by
  rw [gram_apply, gram_apply, Finsupp.sum_comm f g]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have h : K i j = K j i := by simpa using hK.isHermitian.apply j i
  change f i * (g j * K i j) = g j * (f i * K j i)
  rw [h]
  ring

lemma gram_nonneg {X : Type} {K : Matrix X X ℝ} (hK : K.PosSemidef) (f : X →₀ ℝ) :
    0 ≤ gram K f f := by
  simpa [gram_apply, mul_comm, mul_left_comm, mul_assoc] using hK.2 f

noncomputable abbrev gramCore {X : Type} {K : Matrix X X ℝ} (hK : K.PosSemidef) :
    PreInnerProductSpace.Core ℝ (X →₀ ℝ) where
  toInner := ⟨fun f g => gram K f g⟩
  conj_inner_symm f g := by simpa using gram_comm hK g f
  re_inner_nonneg f := gram_nonneg hK f
  add_left f g k := by
    change gram K (f + g) k = gram K f k + gram K g k
    simp
  smul_left f g r := by
    change gram K (r • f) g = _ * gram K f g
    simp [LinearMap.smul_apply, smul_eq_mul]

lemma separating {X H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : X → H) (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤)
    (f : H) (hf : ∀ x, ⟪v x, f⟫_ℝ = 0) : f = 0 := by
  let L : H →L[ℝ] ℝ := innerSL ℝ f
  have hspan : Submodule.span ℝ (Set.range v) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change ⟪f, v x⟫_ℝ = 0
    rw [real_inner_comm]
    exact hf x
  have hc := Submodule.topologicalClosure_minimal _ hspan L.isClosed_ker
  rw [hv] at hc
  have hh : f ∈ L.ker := hc Submodule.mem_top
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp hh

noncomputable abbrev realize {X H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : X → H) (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤) :
    RKHS ℝ H X ℝ where
  coeCLM := ContinuousLinearMap.pi fun x => innerSL ℝ (v x)
  coeCLM_injective := by
    intro f g h
    apply sub_eq_zero.mp
    apply separating v hv
    intro x
    rw [inner_sub_right, sub_eq_zero]
    exact congrFun h x

lemma realize_apply {X H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : X → H) (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤)
    (f : H) (x : X) :
    letI := realize v hv
    f x = ⟪v x, f⟫_ℝ := rfl

lemma realize_kerFun {X H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : X → H)
    (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤) (x : X) :
    letI := realize v hv
    RKHS.kerFun H x 1 = v x := by
  letI := realize v hv
  apply sub_eq_zero.mp
  apply separating v hv
  intro y
  rw [inner_sub_right, sub_eq_zero, RKHS.inner_kerFun]
  simp [realize_apply v hv, real_inner_comm]

end KernelConstruction

open UniformSpace KernelConstruction

theorem OMA.solution : type_of% @OMA.S_mo_322375.main := by
  classical
  intro X K hK
  let F := X →₀ ℝ
  let c : PreInnerProductSpace.Core ℝ F := gramCore hK
  letI : PreInnerProductSpace.Core ℝ F := c
  letI : SeminormedAddCommGroup F := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ F := InnerProductSpace.ofCore c
  let H := Completion F
  let J : F →L[ℝ] H := Completion.toComplL
  let v : X → H := fun x => J (Finsupp.single x 1)
  have hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
    let S := Submodule.span ℝ (Set.range v)
    have hJ (f : F) : J f ∈ S := by
      have hsum : (∑ i ∈ f.support, Finsupp.single i (f i)) = f :=
        Finsupp.sum_single f
      nth_rw 1 [← hsum]
      rw [map_sum]
      apply Submodule.sum_mem
      intro i hi
      have hsingle : Finsupp.single i (f i) = f i • Finsupp.single i (1 : ℝ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_smul]
      exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hd : DenseRange (fun f : F => (f : H)) := Completion.denseRange_coe
    apply top_unique
    intro z hz
    change z ∈ (S.topologicalClosure : Set H)
    rw [Submodule.topologicalClosure_coe]
    apply closure_mono _ (hd z)
    rintro _ ⟨f, rfl⟩
    exact hJ f
  have hgram (x y : X) : ⟪v x, v y⟫_ℝ = K x y := by
    change ⟪(↑(Finsupp.single x (1 : ℝ) : F) : H),
      (↑(Finsupp.single y (1 : ℝ) : F) : H)⟫_ℝ = K x y
    rw [Completion.inner_coe]
    change gram K (Finsupp.single x 1) (Finsupp.single y 1) = K x y
    rw [gram_apply, Finsupp.sum_single_index]
    · rw [Finsupp.sum_single_index] <;> simp
    · simp
  letI inst : RKHS ℝ H X ℝ := realize v hv
  have hker (x : X) : RKHS.kerFun H x 1 = v x := realize_kerFun v hv x
  refine ⟨H, inferInstance, inferInstance, inferInstance, inst, ?_, ?_, ?_⟩
  · intro x y
    rw [hker, realize_apply v hv]
    exact hgram x y
  · simpa only [hker] using hv
  · intro m n x y a b
    simp only [hker]
    rw [sum_inner (𝕜 := ℝ) (E := H)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum (𝕜 := ℝ) (E := H)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_smul_left, real_inner_smul_right, hgram, mul_assoc]
