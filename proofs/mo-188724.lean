import OMAStatements.S_mo_188724

/-!
# Proof of OMA.S_mo_188724.main

Proves Kolmogorov's minimal count `(∏ i, (r i + 1)) - (1 + ∑ i, r i)` of independence equations
for `n > 0` finite experiments with `r i + 1` outcomes each:
1. Witness `S` as the set of joint outcomes `x` with at least two nonzero coordinates. Its
   complement partitions into the zero vector `0` and the disjoint union over `i : Fin n` of
   weight-`1` vectors `Function.update 0 i a.succ`, giving `(Sᶜ).card = 1 + ∑ i, r i` and
   `S.card = (∏ i, (r i + 1)) - (1 + ∑ i, r i)`.
2. Sufficiency of `S`: comparing `p` against `q x := ∏ i, marginal p i (x i)` shows `d := p - q`
   has total sum `0`, all marginals `0`, and vanishes on `S`; marginal equations isolate weight-`1`
   cells and the total-sum equation isolates the `0` cell.
3. Minimality: the linear kernel `Z` of total sum and all `∑ i, r i` nonzero marginals satisfies
   `S.card ≤ Module.finrank ℝ Z`. Any `T` with `T.card < S.card` admits a nonzero `d ∈ Z` vanishing
   on `T`, and perturbing the uniform distribution `1 / N` by `ε • d` yields a valid nonnegative
   table agreeing with its marginals product on `T` yet differing at a support point of `d`.
-/

namespace OMA.P_mo_188724

open Finset BigOperators
open OMA.S_mo_188724

private def weight {n : ℕ} {r : Fin n → ℕ} (x : Joint n r) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ 0).card

private def mkOne {n : ℕ} {r : Fin n → ℕ} (i : Fin n) (a : Fin (r i)) : Joint n r :=
  Function.update (fun _ => 0) i a.succ

private lemma joint_card {n : ℕ} (r : Fin n → ℕ) :
    Fintype.card (Joint n r) = ∏ i : Fin n, (r i + 1) := by
  simp [Joint, Fintype.card_pi]

private lemma sum_marginal {n : ℕ} {r : Fin n → ℕ} (p : Joint n r → ℝ) (i : Fin n) :
    ∑ a : Fin (r i + 1), marginal p i a = ∑ x : Joint n r, p x := by
  unfold marginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

private lemma marginal_prod {n : ℕ} {r : Fin n → ℕ} (p : Joint n r → ℝ)
    (hsum : ∑ x : Joint n r, p x = 1) (i₀ : Fin n) (a₀ : Fin (r i₀ + 1)) :
    marginal (fun x => ∏ i : Fin n, marginal p i (x i)) i₀ a₀ = marginal p i₀ a₀ := by
  change (∑ x : Joint n r, if x i₀ = a₀ then ∏ i : Fin n, marginal p i (x i) else 0) =
    marginal p i₀ a₀
  let sel : ∀ i : Fin n, Fin (r i + 1) → ℝ := fun i a =>
    if h : i = i₀ then (if h ▸ a = a₀ then marginal p i a else 0) else marginal p i a
  have hrew : ∀ x : Joint n r,
      (if x i₀ = a₀ then ∏ i : Fin n, marginal p i (x i) else 0) = ∏ i : Fin n, sel i (x i) := by
    intro x
    by_cases hx : x i₀ = a₀
    · rw [if_pos hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [sel]
      by_cases hi : i = i₀
      · subst hi
        simp [hx]
      · simp [hi]
    · rw [if_neg hx]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      dsimp [sel]
      rw [dif_pos rfl, if_neg hx]
  have hrew_sum : (∑ x : Joint n r, if x i₀ = a₀ then ∏ i : Fin n, marginal p i (x i) else 0) =
      ∑ x : Joint n r, ∏ i : Fin n, sel i (x i) :=
    Finset.sum_congr rfl fun x _ => hrew x
  rw [hrew_sum, ← Fintype.prod_sum sel]
  have hfac : ∀ i : Fin n, (∑ a : Fin (r i + 1), sel i a) = if i = i₀ then marginal p i₀ a₀ else 1 := by
    intro i
    dsimp [sel]
    by_cases hi : i = i₀
    · subst hi
      have hsub : (∑ a : Fin (r i + 1), if h : i = i then (if h ▸ a = a₀ then marginal p i a else 0) else marginal p i a) =
          ∑ a : Fin (r i + 1), (if a = a₀ then marginal p i a else 0) :=
        Finset.sum_congr rfl fun a _ => by rw [dif_pos rfl]
      rw [hsub]
      simp
    · have hsub : (∑ a : Fin (r i + 1), if h : i = i₀ then (if h ▸ a = a₀ then marginal p i a else 0) else marginal p i a) =
          ∑ a : Fin (r i + 1), marginal p i a :=
        Finset.sum_congr rfl fun a _ => by rw [dif_neg hi]
      rw [hsub, if_neg hi, sum_marginal, hsum]
  have hprod_fac : (∏ i : Fin n, ∑ a : Fin (r i + 1), sel i a) =
      ∏ i : Fin n, (if i = i₀ then marginal p i₀ a₀ else 1) :=
    Finset.prod_congr rfl fun i _ => hfac i
  rw [hprod_fac]
  simp

private lemma marginal_sub {n : ℕ} {r : Fin n → ℕ} (p q : Joint n r → ℝ) (i : Fin n)
    (a : Fin (r i + 1)) :
    marginal (fun x => p x - q x) i a = marginal p i a - marginal q i a := by
  unfold marginal
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

private lemma marginal_add {n : ℕ} {r : Fin n → ℕ} (p q : Joint n r → ℝ) (i : Fin n)
    (a : Fin (r i + 1)) :
    marginal (fun x => p x + q x) i a = marginal p i a + marginal q i a := by
  unfold marginal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

private lemma marginal_smul {n : ℕ} {r : Fin n → ℕ} (c : ℝ) (p : Joint n r → ℝ) (i : Fin n)
    (a : Fin (r i + 1)) :
    marginal (fun x => c * p x) i a = c * marginal p i a := by
  unfold marginal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

private lemma weight_zero_iff {n : ℕ} {r : Fin n → ℕ} (x : Joint n r) :
    weight x = 0 ↔ x = fun _ => 0 := by
  unfold weight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · intro h i _ hne
    exact hne (congr_fun h i)

private lemma weight_mkOne {n : ℕ} {r : Fin n → ℕ} (i₀ : Fin n) (a : Fin (r i₀)) :
    weight (mkOne i₀ a) = 1 := by
  unfold weight mkOne
  have hfil : (Finset.univ.filter fun i => mkOne i₀ a i ≠ 0) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hi : i = i₀
    · subst hi
      dsimp [mkOne]
      rw [Function.update_self]
      exact iff_of_true (Fin.succ_ne_zero a) rfl
    · dsimp [mkOne]
      rw [Function.update_of_ne hi]
      exact iff_of_false (not_not.mpr rfl) hi
  change (Finset.univ.filter fun i => mkOne i₀ a i ≠ 0).card = 1
  rw [hfil, Finset.card_singleton]

private lemma mkOne_inj {n : ℕ} {r : Fin n → ℕ} (i₀ : Fin n) :
    Function.Injective (mkOne (r := r) i₀) := by
  intro a b hab
  have := congr_fun hab i₀
  dsimp [mkOne] at this
  rw [Function.update_self, Function.update_self] at this
  exact Fin.succ_inj.mp this

private lemma mkOne_ne_of_ne {n : ℕ} {r : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j)
    (a : Fin (r i)) (b : Fin (r j)) :
    mkOne i a ≠ mkOne j b := by
  intro hab
  have hval := congr_fun hab i
  dsimp [mkOne] at hval
  rw [Function.update_self, Function.update_of_ne hij] at hval
  exact Fin.succ_ne_zero a hval

private lemma weight_one_mem_biUnion {n : ℕ} {r : Fin n → ℕ} (x : Joint n r) (hx : weight x = 1) :
    ∃ i₀ : Fin n, ∃ a : Fin (r i₀), x = mkOne i₀ a := by
  rcases Finset.card_eq_one.mp hx with ⟨i₀, hi₀⟩
  have hne0 : x i₀ ≠ 0 := by
    have hmem : i₀ ∈ Finset.univ.filter fun i => x i ≠ 0 := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hmem).2
  have hpos : 0 < (x i₀).val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
  let a : Fin (r i₀) := ⟨(x i₀).val - 1, by have := (x i₀).isLt; omega⟩
  refine ⟨i₀, a, ?_⟩
  funext j
  dsimp [mkOne]
  by_cases hj : j = i₀
  · subst hj
    rw [Function.update_self]
    apply Fin.ext
    simp [a]
    omega
  · rw [Function.update_of_ne hj]
    by_contra hnz
    have hmem : j ∈ Finset.univ.filter fun i => x i ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hj hmem

private lemma uniform_marginal {n : ℕ} (r : Fin n → ℕ) (i : Fin n) (a : Fin (r i + 1)) :
    marginal (fun _ : Joint n r => (1 : ℝ) / Fintype.card (Joint n r)) i a = 1 / ((r i : ℝ) + 1) := by
  have hsum_ind : (∑ x : Joint n r, if x i = a then (1 : ℝ) else 0) * ((r i : ℝ) + 1) =
      (Fintype.card (Joint n r) : ℝ) := by
    let sel : ∀ j : Fin n, Fin (r j + 1) → ℝ := fun j b =>
      if h : j = i then (if h ▸ b = a then 1 else 0) else 1
    have hrew : ∀ x : Joint n r, (if x i = a then (1 : ℝ) else 0) = ∏ j : Fin n, sel j (x j) := by
      intro x
      by_cases hx : x i = a
      · rw [if_pos hx]
        symm
        refine Finset.prod_eq_one fun j _ => ?_
        dsimp [sel]
        by_cases hj : j = i
        · subst hj; simp [hx]
        · simp [hj]
      · rw [if_neg hx]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp [sel]
        simp [hx]
    simp_rw [hrew]
    rw [← Fintype.prod_sum sel]
    have hfac : ∀ j : Fin n, (∑ b : Fin (r j + 1), sel j b) =
        if j = i then (1 : ℝ) else ((r j : ℝ) + 1) := by
      intro j
      dsimp [sel]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp_rw [hfac]
    have hmul : (∏ j : Fin n, if j = i then (1 : ℝ) else ((r j : ℝ) + 1)) * ((r i : ℝ) + 1) =
        ∏ j : Fin n, ((r j : ℝ) + 1) := by
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun j => if j = i then (1 : ℝ) else ((r j : ℝ) + 1)) (Finset.mem_univ i)
      have hsplit2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun j => ((r j : ℝ) + 1)) (Finset.mem_univ i)
      have heq : (∏ j ∈ Finset.univ.erase i, if j = i then (1 : ℝ) else ((r j : ℝ) + 1)) =
          ∏ j ∈ Finset.univ.erase i, ((r j : ℝ) + 1) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hjne]
      rw [← hsplit, if_pos rfl, one_mul, heq, mul_comm, ← hsplit2]
    rw [hmul, joint_card]
    push_cast
    rfl
  have hN0 : (Fintype.card (Joint n r) : ℝ) ≠ 0 := by
    rw [joint_card]
    push_cast
    exact (Finset.prod_pos fun j _ => by positivity).ne'
  have hri0 : ((r i : ℝ) + 1) ≠ 0 := by positivity
  unfold marginal
  have hnum : (∑ x : Joint n r, if x i = a then (1 : ℝ) / Fintype.card (Joint n r) else 0) =
      (∑ x : Joint n r, if x i = a then (1 : ℝ) else 0) / Fintype.card (Joint n r) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hnum, div_eq_div_iff hN0 hri0]
  simpa only [one_mul] using hsum_ind

theorem main : ∀ (n : ℕ), 0 < n → ∀ (r : Fin n → ℕ),
    ∃ S : Finset (Joint n r), Sufficient S ∧
      S.card = (∏ i, (r i + 1)) - (1 + ∑ i, r i) ∧
      ∀ T : Finset (Joint n r), Sufficient T → S.card ≤ T.card := by
  classical
  intro n _ r
  let S : Finset (Joint n r) := Finset.univ.filter fun x => 2 ≤ weight x
  let Z1 : Finset (Joint n r) :=
    Finset.univ.biUnion fun i : Fin n => Finset.univ.image (mkOne (r := r) i)
  have hZ1_iff : ∀ x : Joint n r, x ∈ Z1 ↔ weight x = 1 := by
    intro x
    simp only [Z1, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, a, rfl⟩
      exact weight_mkOne i a
    · intro hx
      rcases weight_one_mem_biUnion x hx with ⟨i, a, rfl⟩
      exact ⟨i, a, rfl⟩
  have hZ1_card : Z1.card = ∑ i : Fin n, r i := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (mkOne_inj i), Finset.card_fin]
    · intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨a, rfl⟩
      rcases hx2 with ⟨b, hab⟩
      exact mkOne_ne_of_ne hij a b hab.symm
  have hSc : Sᶜ = insert (fun _ => 0) Z1 := by
    ext x
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
      Finset.mem_insert, hZ1_iff, ← weight_zero_iff x]
    omega
  have h0_not : (fun _ : Fin n => (0 : Fin (r _ + 1))) ∉ Z1 := by
    rw [hZ1_iff]
    have hw0 : weight (fun i : Fin n => (0 : Fin (r i + 1))) = 0 :=
      (weight_zero_iff _).mpr rfl
    omega
  have hSc_card : Sᶜ.card = 1 + ∑ i : Fin n, r i := by
    rw [hSc, Finset.card_insert_of_notMem h0_not, hZ1_card, add_comm]
  have hS_card : S.card = (∏ i, (r i + 1)) - (1 + ∑ i, r i) := by
    have htot : S.card + Sᶜ.card = ∏ i, (r i + 1) := by
      rw [Finset.card_add_card_compl, joint_card]
    omega
  have hS_suff : Sufficient S := by
    intro p _ hpsum hpS
    let q : Joint n r → ℝ := fun x => ∏ i : Fin n, marginal p i (x i)
    let d : Joint n r → ℝ := fun x => p x - q x
    have hq_sum : ∑ x : Joint n r, q x = 1 := by
      dsimp [q]
      rw [← Fintype.prod_sum (fun i a => marginal p i a)]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [sum_marginal, hpsum]
    have hd_sum : ∑ x : Joint n r, d x = 0 := by
      simp [d, Finset.sum_sub_distrib, hpsum, hq_sum]
    have hd_marg : ∀ i a, marginal d i a = 0 := by
      intro i a
      rw [marginal_sub, marginal_prod p hpsum i a, sub_self]
    have hd_S : ∀ x ∈ S, d x = 0 := by
      intro x hx
      dsimp [d, q]
      rw [hpS x hx, sub_self]
    have hd_w1 : ∀ x : Joint n r, weight x = 1 → d x = 0 := by
      intro x hx
      rcases weight_one_mem_biUnion x hx with ⟨i₀, a₀, rfl⟩
      have hm := hd_marg i₀ a₀.succ
      unfold marginal at hm
      have hsingle : ∀ y : Joint n r,
          (if y i₀ = a₀.succ then d y else 0) = if y = mkOne i₀ a₀ then d y else 0 := by
        intro y
        by_cases hy : y = mkOne i₀ a₀
        · subst hy
          simp [mkOne, Function.update_self]
        · rw [if_neg hy]
          by_cases hy0 : y i₀ = a₀.succ
          · rw [if_pos hy0]
            have hexj : ∃ j : Fin n, j ≠ i₀ ∧ y j ≠ 0 := by
              by_contra hnone
              push Not at hnone
              apply hy
              funext j
              dsimp [mkOne]
              by_cases hj : j = i₀
              · subst hj; rw [Function.update_self]; exact hy0
              · rw [Function.update_of_ne hj]; exact hnone j hj
            rcases hexj with ⟨j, hji, hj0⟩
            have hyS : y ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              have hsub : ({i₀, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun k => y k ≠ 0 := by
                intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0 ▸ Fin.succ_ne_zero a₀⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
              have hcard2 : ({i₀, j} : Finset (Fin n)).card = 2 := Finset.card_pair hji.symm
              exact hcard2 ▸ Finset.card_le_card hsub
            exact hd_S y hyS
          · rw [if_neg hy0]
      simp_rw [hsingle] at hm
      simpa using hm
    have hd_w0 : d (fun _ => 0) = 0 := by
      have hm := hd_sum
      have hall : ∀ y : Joint n r, y ≠ (fun _ => 0) → d y = 0 := by
        intro y hy
        have hpos : 1 ≤ weight y := by
          have hw0 : weight y ≠ 0 := fun h => hy ((weight_zero_iff y).mp h)
          omega
        rcases Nat.eq_or_lt_of_le hpos with hw1 | hw2
        · exact hd_w1 y hw1.symm
        · exact hd_S y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin n => (0 : Fin (r _ + 1))))] at hm
      have hrest : ∑ y ∈ Finset.univ.erase (fun _ => 0), d y = 0 :=
        Finset.sum_eq_zero fun y hy => hall y (Finset.mem_erase.mp hy).1
      rw [hrest, add_zero] at hm
      exact hm
    intro x
    have : d x = 0 := by
      rcases Nat.lt_trichotomy (weight x) 1 with hw0 | hw1 | hw2
      · have hx0 : weight x = 0 := Nat.lt_one_iff.mp hw0
        rw [(weight_zero_iff x).mp hx0]
        exact hd_w0
      · exact hd_w1 x hw1
      · exact hd_S x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩)
    exact sub_eq_zero.mp this
  have hS_min : ∀ T : Finset (Joint n r), Sufficient T → S.card ≤ T.card := by
    intro T hT
    by_contra hlt
    have hT_lt : T.card < S.card := Nat.lt_of_not_le hlt
    let W := Unit ⊕ (Σ i : Fin n, Fin (r i))
    let M : (Joint n r → ℝ) →ₗ[ℝ] (W → ℝ) :=
      { toFun := fun d w => match w with
          | Sum.inl () => ∑ x : Joint n r, d x
          | Sum.inr ⟨i, a⟩ => marginal d i a.succ
        map_add' := fun d₁ d₂ => by
          ext w
          rcases w with ⟨⟩ | ⟨i, a⟩
          · simp [Finset.sum_add_distrib]
          · exact marginal_add d₁ d₂ i a.succ
        map_smul' := fun c d => by
          ext w
          rcases w with ⟨⟩ | ⟨i, a⟩
          · simp [Finset.mul_sum]
          · exact marginal_smul c d i a.succ }
    let Z := LinearMap.ker M
    have hW_card : Fintype.card W = 1 + ∑ i : Fin n, r i := by
      simp [W, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have hZ_dim : S.card ≤ Module.finrank ℝ Z := by
      have hrk := LinearMap.finrank_range_add_finrank_ker M
      have hrange : Module.finrank ℝ (LinearMap.range M) ≤ 1 + ∑ i : Fin n, r i := by
        calc
          Module.finrank ℝ (LinearMap.range M) ≤ Module.finrank ℝ (W → ℝ) := Submodule.finrank_le _
          _ = Fintype.card W := Module.finrank_pi ℝ
          _ = 1 + ∑ i : Fin n, r i := hW_card
      have hV : Module.finrank ℝ (Joint n r → ℝ) = ∏ i, (r i + 1) := by
        rw [Module.finrank_pi, joint_card]
      rw [hS_card]
      change Module.finrank ℝ (LinearMap.range M) + Module.finrank ℝ Z =
        Module.finrank ℝ (Joint n r → ℝ) at hrk
      omega
    let res : Z →ₗ[ℝ] (T → ℝ) :=
      { toFun := fun d x => d.1 x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker res) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker res
      have hrange : Module.finrank ℝ (LinearMap.range res) ≤ T.card := by
        calc
          Module.finrank ℝ (LinearMap.range res) ≤ Module.finrank ℝ (T → ℝ) := Submodule.finrank_le _
          _ = T.card := by simp
      omega
    have hker_ne : LinearMap.ker res ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨dZ, hdZ_ker, hdZ_ne⟩
    let d : Joint n r → ℝ := dZ.1
    have hd_ne : d ≠ 0 := fun h => hdZ_ne (Subtype.ext h)
    have hd_mem : d ∈ Z := dZ.2
    have hd_sum : ∑ x : Joint n r, d x = 0 := by
      have := congr_fun (LinearMap.mem_ker.mp hd_mem) (Sum.inl ())
      simpa [M] using this
    have hd_marg_succ : ∀ i (a : Fin (r i)), marginal d i a.succ = 0 := by
      intro i a
      have := congr_fun (LinearMap.mem_ker.mp hd_mem) (Sum.inr ⟨i, a⟩)
      simpa [M] using this
    have hd_marg : ∀ i (a : Fin (r i + 1)), marginal d i a = 0 := by
      intro i a
      refine Fin.cases ?_ (fun a' => hd_marg_succ i a') a
      have htot := sum_marginal d i
      rw [Fin.sum_univ_succ, hd_sum] at htot
      have hrest : ∑ a' : Fin (r i), marginal d i a'.succ = 0 :=
        Finset.sum_eq_zero fun a' _ => hd_marg_succ i a'
      linarith
    have hd_T : ∀ x ∈ T, d x = 0 := by
      intro x hx
      have := congr_fun (LinearMap.mem_ker.mp hdZ_ker) ⟨x, hx⟩
      simpa [res] using this
    let N : ℝ := Fintype.card (Joint n r)
    have hN_pos : 0 < N := by
      dsimp [N]
      rw [joint_card]
      push_cast
      exact Finset.prod_pos fun i _ => by positivity
    let C : ℝ := (∑ x : Joint n r, |d x|) + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ ∑ x : Joint n r, |d x| := Finset.sum_nonneg fun x _ => abs_nonneg _
      linarith
    let ε : ℝ := 1 / (N * C)
    have hε_pos : 0 < ε := div_pos one_pos (mul_pos hN_pos hC_pos)
    let p : Joint n r → ℝ := fun x => 1 / N + ε * d x
    have hp_nonneg : ∀ x, 0 ≤ p x := by
      intro x
      have hdx : |d x| ≤ C := by
        have h1 : |d x| ≤ ∑ y : Joint n r, |d y| :=
          Finset.single_le_sum (fun y _ => abs_nonneg (d y)) (Finset.mem_univ x)
        linarith
      have hprod : |ε * d x| ≤ 1 / N := by
        rw [abs_mul, abs_of_pos hε_pos]
        calc
          ε * |d x| ≤ ε * C := mul_le_mul_of_nonneg_left hdx hε_pos.le
          _ = 1 / N := by dsimp [ε]; field_simp [hN_pos.ne', hC_pos.ne']
      have hneg := neg_le_of_abs_le hprod
      dsimp [p]
      linarith
    have hp_sum : ∑ x : Joint n r, p x = 1 := by
      simp only [p, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hd_sum, mul_zero, add_zero]
      dsimp [N]
      field_simp [hN_pos.ne']
    have hp_marg : ∀ i a, marginal p i a = 1 / ((r i : ℝ) + 1) := by
      intro i a
      have heq : p = fun x => (1 / N) + ε * d x := rfl
      rw [heq, marginal_add, marginal_smul, hd_marg i a, mul_zero, add_zero]
      exact uniform_marginal r i a
    have hprod_unif : ∀ x : Joint n r, (∏ i : Fin n, marginal p i (x i)) = 1 / N := by
      intro x
      simp_rw [hp_marg]
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      congr 1
      dsimp [N]
      rw [joint_card]
      push_cast
      rfl
    have hp_T : ∀ x ∈ T, p x = ∏ i : Fin n, marginal p i (x i) := by
      intro x hx
      rw [hprod_unif x]
      simp [p, hd_T x hx]
    have hp_all := hT p hp_nonneg hp_sum hp_T
    have hex_nz : ∃ x₀ : Joint n r, d x₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hd_ne (funext hnone)
    rcases hex_nz with ⟨x₀, hx₀⟩
    have hfx₀ := hp_all x₀
    rw [hprod_unif x₀] at hfx₀
    dsimp [p] at hfx₀
    have hmul0 : ε * d x₀ = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hε0 | hdx0
    · exact hε_pos.ne' hε0
    · exact hx₀ hdx0
  exact ⟨S, hS_suff, hS_card, hS_min⟩

end OMA.P_mo_188724

theorem OMA.solution : type_of% @OMA.S_mo_188724.main :=
  OMA.P_mo_188724.main
