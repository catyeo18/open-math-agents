import OMAStatements.S_mo_471104

/-!
# Proof of OMA.S_mo_471104.main

For any family `f : ∀ i, Y i → X` from uniform spaces `(Y i, U i)` to a type `X`,
the sets `R : SetRel X X` containing `E 0` for some reflexive, symmetric
composition-square chain `E : ℕ → SetRel X X` whose pullbacks along every `f i`
are entourages form a filter `ℱ`. Shifting an entourage chain by `n ↦ E (n + 1)`
verifies the composition axiom of `UniformSpace.Core`, defining a uniformity `V`
on `X` with `@uniformity X V = ℱ`.

Every `f i` is uniformly continuous into `(X, V)` by the pullback condition at `n = 0`.
Conversely, if `W` is any uniformity on `X` making every `f i` uniformly continuous,
any `R ∈ @uniformity X W` initiates a symmetric entourage chain inside `@uniformity X W`
by repeatedly extracting symmetric square-root entourages, proving
`@uniformity X V ≤ @uniformity X W`.
-/

open Filter
open scoped SetRel Uniformity

namespace MO471104Proof

open OMA.S_mo_471104

universe u v w

private lemma chain_univ {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) :
    IsEntourageChain U f (fun _ => (Set.univ : SetRel X X)) := by
  refine ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, ?_, ?_⟩
  · intro _ p _
    trivial
  · intro _ _
    exact Filter.univ_mem

private lemma chain_inter {X : Type u} {I : Type v} {Y : I → Type w}
    {U : ∀ i, UniformSpace (Y i)} {f : ∀ i, Y i → X}
    {E₁ E₂ : ℕ → SetRel X X}
    (h₁ : IsEntourageChain U f E₁) (h₂ : IsEntourageChain U f E₂) :
    IsEntourageChain U f (fun n => E₁ n ∩ E₂ n) := by
  refine ⟨fun n x => ⟨h₁.1 n x, h₂.1 n x⟩,
    fun n x y h => ⟨h₁.2.1 n x y h.1, h₂.2.1 n x y h.2⟩, ?_, ?_⟩
  · intro n p hp
    rcases hp with ⟨y, hy₁, hy₂⟩
    exact ⟨h₁.2.2.1 n ⟨y, hy₁.1, hy₂.1⟩, h₂.2.2.1 n ⟨y, hy₁.2, hy₂.2⟩⟩
  · intro n i
    exact Filter.inter_mem (h₁.2.2.2 n i) (h₂.2.2.2 n i)

private lemma chain_shift {X : Type u} {I : Type v} {Y : I → Type w}
    {U : ∀ i, UniformSpace (Y i)} {f : ∀ i, Y i → X}
    {E : ℕ → SetRel X X} (h : IsEntourageChain U f E) :
    IsEntourageChain U f (fun n => E (n + 1)) :=
  ⟨fun n x => h.1 (n + 1) x,
   fun n x y hxy => h.2.1 (n + 1) x y hxy,
   fun n => h.2.2.1 (n + 1),
   fun n i => h.2.2.2 (n + 1) i⟩

private noncomputable def finalFilter {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : Filter (X × X) where
  sets := { R : SetRel X X | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R }
  univ_sets := ⟨fun _ => Set.univ, chain_univ U f, Set.subset_univ _⟩
  sets_of_superset := by
    rintro R S ⟨E, hE, hsub⟩ hRS
    exact ⟨E, hE, hsub.trans hRS⟩
  inter_sets := by
    rintro R S ⟨E₁, hE₁, hsub₁⟩ ⟨E₂, hE₂, hsub₂⟩
    exact ⟨fun n => E₁ n ∩ E₂ n, chain_inter hE₁ hE₂,
      Set.inter_subset_inter hsub₁ hsub₂⟩

private noncomputable def finalCore {X : Type u} {I : Type v} {Y : I → Type w}
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : UniformSpace.Core X where
  uniformity := finalFilter U f
  refl := by
    intro R hR
    rcases hR with ⟨E, hE, hsub⟩
    rintro ⟨x, y⟩ (hxy : x = y)
    subst hxy
    exact hsub (hE.1 0 x)
  symm := by
    intro R hR
    rcases hR with ⟨E, hE, hsub⟩
    refine ⟨E, hE, ?_⟩
    rintro ⟨x, y⟩ hxy
    exact hsub (hE.2.1 0 x y hxy)
  comp := by
    intro R hR
    rcases hR with ⟨E, hE, hsub⟩
    have hE1 : E 1 ∈ finalFilter U f := ⟨fun n => E (n + 1), chain_shift hE, Set.Subset.rfl⟩
    exact Filter.mem_of_superset (Filter.mem_lift' hE1) (Set.Subset.trans (hE.2.2.1 0) hsub)

private lemma symm_root_mem {X : Type u} (W : UniformSpace X)
    {A : SetRel X X} (hA : A ∈ @uniformity X W) :
    ∃ B : SetRel X X, B ∈ @uniformity X W ∧ (∀ x y, (x, y) ∈ B → (y, x) ∈ B) ∧ B ○ B ⊆ A := by
  let _W := W
  obtain ⟨S, hS, hSS⟩ := comp_mem_uniformity_sets hA
  refine ⟨S ∩ Prod.swap ⁻¹' S, Filter.inter_mem hS (W.symm hS), ?_, ?_⟩
  · intro x y hxy
    exact ⟨hxy.2, hxy.1⟩
  · intro p hp
    rcases hp with ⟨y, hy₁, hy₂⟩
    exact hSS ⟨y, hy₁.1, hy₂.1⟩

theorem proof_main :
    ∀ (X : Type u) (I : Type v) (Y : I → Type w)
      (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X),
      ∃ V : UniformSpace X,
        (∀ i, @UniformContinuous (Y i) X (U i) V (f i)) ∧
        (∀ W : UniformSpace X, (∀ i, @UniformContinuous (Y i) X (U i) W (f i)) →
          @uniformity X V ≤ @uniformity X W) ∧
        ∀ R : SetRel X X, R ∈ @uniformity X V ↔
          ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R := by
  intro X I Y U f
  let V : UniformSpace X := UniformSpace.ofCore (finalCore U f)
  have hV_eq : @uniformity X V = finalFilter U f := rfl
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i
    change Filter.Tendsto (fun p : Y i × Y i => (f i p.1, f i p.2))
      (@uniformity (Y i) (U i)) (@uniformity X V)
    rw [hV_eq]
    intro R hR
    rcases hR with ⟨E, hE, hsub⟩
    exact Filter.mem_of_superset (hE.2.2.2 0 i) (Set.preimage_mono hsub)
  · intro W hW R hR
    let _W := W
    rw [hV_eq]
    let SymmEnt := { A : SetRel X X // A ∈ @uniformity X W ∧ ∀ x y, (x, y) ∈ A → (y, x) ∈ A }
    let base : SymmEnt :=
      ⟨R ∩ Prod.swap ⁻¹' R, Filter.inter_mem hR (W.symm hR), fun x y hxy => ⟨hxy.2, hxy.1⟩⟩
    let step : SymmEnt → SymmEnt := fun S =>
      let h := symm_root_mem W S.2.1
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
    let E_seq : ℕ → SymmEnt := fun n => Nat.rec base (fun _ prev => step prev) n
    let E : ℕ → SetRel X X := fun n => (E_seq n).1
    have hE_mem : ∀ n, E n ∈ @uniformity X W := fun n => (E_seq n).2.1
    have hE_symm : ∀ n x y, (x, y) ∈ E n → (y, x) ∈ E n :=
      fun n => (E_seq n).2.2
    have hE_refl : ∀ n x, (x, x) ∈ E n := fun n x =>
      @refl_mem_uniformity X W x (E n) (hE_mem n)
    have hE_comp : ∀ n, E (n + 1) ○ E (n + 1) ⊆ E n := fun n =>
      (Classical.choose_spec (symm_root_mem W (E_seq n).2.1)).2.2
    have hE_pull : ∀ n i, (fun p : Y i × Y i => (f i p.1, f i p.2)) ⁻¹' E n ∈
        @uniformity (Y i) (U i) := by
      intro n i
      exact hW i (hE_mem n)
    refine ⟨E, ⟨hE_refl, hE_symm, hE_comp, hE_pull⟩, ?_⟩
    dsimp [E, base]
    exact Set.inter_subset_left
  · intro R
    rw [hV_eq]
    rfl

end MO471104Proof

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := MO471104Proof.proof_main
