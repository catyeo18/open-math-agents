import OMAStatements.S_mo_105395
import Mathlib

namespace R105395

open OMA.S_mo_105395 Filter Topology

section part1

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma inner_S (m : ℕ → H) (c : ℝ) (hm1 : ∀ k, inner ℝ (m k) (m k) = 1)
    (hmc : ∀ k l, k ≠ l → inner ℝ (m k) (m l) = c) (N M : ℕ) (h : N ≤ M) :
    inner ℝ (∑ k ∈ Finset.range (N + 1), m k) (∑ l ∈ Finset.range (M + 1), m l) =
      ((N : ℝ) + 1) * (1 + M * c) := by
  rw [sum_inner]
  have hrow : ∀ k ∈ Finset.range (N + 1),
      inner ℝ (m k) (∑ l ∈ Finset.range (M + 1), m l) = 1 + M * c := by
    intro k hk
    have hkM : k ∈ Finset.range (M + 1) := by
      rw [Finset.mem_range] at hk ⊢; omega
    rw [inner_sum, ← Finset.add_sum_erase _ _ hkM, hm1]
    rw [Finset.sum_congr rfl (fun l hl => hmc k l (Finset.ne_of_mem_erase hl).symm),
      Finset.sum_const, Finset.card_erase_of_mem hkM, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

lemma B_inner (m : ℕ → H) (c : ℝ) (hm1 : ∀ k, inner ℝ (m k) (m k) = 1)
    (hmc : ∀ k l, k ≠ l → inner ℝ (m k) (m l) = c) (N M : ℕ) (h : N ≤ M) :
    inner ℝ (((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), m k)
      (((M : ℝ) + 1)⁻¹ • ∑ l ∈ Finset.range (M + 1), m l) = (1 + M * c) / ((M : ℝ) + 1) := by
  rw [real_inner_smul_left, real_inner_smul_right, inner_S m c hm1 hmc N M h]
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (M : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma B_dist_sq (m : ℕ → H) (c : ℝ) (hm1 : ∀ k, inner ℝ (m k) (m k) = 1)
    (hmc : ∀ k l, k ≠ l → inner ℝ (m k) (m l) = c) (N M : ℕ) (h : N ≤ M) :
    ‖((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), m k -
      ((M : ℝ) + 1)⁻¹ • ∑ l ∈ Finset.range (M + 1), m l‖ ^ 2 =
      (1 - c) / ((N : ℝ) + 1) - (1 - c) / ((M : ℝ) + 1) := by
  rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    B_inner m c hm1 hmc N M h, B_inner m c hm1 hmc N N le_rfl, B_inner m c hm1 hmc M M le_rfl]
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (M : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end part1

lemma part1 {I H : Type} [Infinite I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v n : I → H) (c : ℝ) (hF : FacetNormals v n)
    (hc : ∀ i j, i ≠ j → inner ℝ (n i) (n j) = c) : c = 0 := by
  classical
  obtain ⟨hdir, hnorm, hfacet, -⟩ := hF
  let f := Infinite.natEmbedding I
  let m : ℕ → H := fun k => n (f k)
  have hm1 : ∀ k, inner ℝ (m k) (m k) = 1 := by
    intro k
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hmc : ∀ k l, k ≠ l → inner ℝ (m k) (m l) = c := fun k l hkl =>
    hc _ _ (fun h => hkl (f.injective h))
  let B : ℕ → H := fun N => ((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), m k
  have hd : ∀ N M, N ≤ M → dist (B N) (B M) ^ 2 ≤ |1 - c| / ((N : ℝ) + 1) := by
    intro N M h
    rw [dist_eq_norm, B_dist_sq m c hm1 hmc N M h]
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h3 : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
    have h4 : 0 ≤ 1 / ((N : ℝ) + 1) - 1 / ((M : ℝ) + 1) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le h1 h3
    have h5 : 1 / ((N : ℝ) + 1) - 1 / ((M : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      have : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
      linarith
    calc (1 - c) / ((N : ℝ) + 1) - (1 - c) / ((M : ℝ) + 1)
        = (1 - c) * (1 / ((N : ℝ) + 1) - 1 / ((M : ℝ) + 1)) := by ring
      _ ≤ |1 - c| * (1 / ((N : ℝ) + 1) - 1 / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h4
      _ ≤ |1 - c| * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ = |1 - c| / ((N : ℝ) + 1) := by ring
  have hcauchy : CauchySeq B := by
    refine cauchySeq_of_le_tendsto_0 (fun N => Real.sqrt (|1 - c| / ((N : ℝ) + 1))) ?_ ?_
    · intro a b N ha hb
      rcases le_total a b with hab | hab
      · rw [← Real.sqrt_sq dist_nonneg]
        apply Real.sqrt_le_sqrt
        refine (hd a b hab).trans ?_
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        exact_mod_cast Nat.succ_le_succ ha
      · rw [dist_comm, ← Real.sqrt_sq dist_nonneg]
        apply Real.sqrt_le_sqrt
        refine (hd b a hab).trans ?_
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        exact_mod_cast Nat.succ_le_succ hb
    · have : Tendsto (fun N : ℕ => |1 - c| / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have := h.const_mul (|1 - c|)
        rw [mul_zero] at this
        exact this.congr (fun N => by ring)
      have h2 := this.sqrt
      simpa using h2
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the norm of g
  have hnormB : ∀ N, ‖B N‖ ^ 2 = c + (1 - c) / ((N : ℝ) + 1) := by
    intro N
    rw [← real_inner_self_eq_norm_sq, B_inner m c hm1 hmc N N le_rfl]
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hg2 : ‖g‖ ^ 2 = c := by
    have t1 : Tendsto (fun N => ‖B N‖ ^ 2) atTop (𝓝 (‖g‖ ^ 2)) :=
      (hg.norm).pow 2
    have t2 : Tendsto (fun N => ‖B N‖ ^ 2) atTop (𝓝 c) := by
      simp only [hnormB]
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have := (h.const_mul (1 - c)).const_add c
      rw [mul_zero, add_zero] at this
      exact this.congr (fun N => by ring)
    exact tendsto_nhds_unique t1 t2
  -- g is orthogonal to every difference
  have hperp : ∀ a b : I, inner ℝ g (v a - v b) = 0 := by
    intro a b
    set w := v a - v b with hw
    have hzero : ∀ k, f k ≠ a → f k ≠ b → inner ℝ (m k) w = 0 := by
      intro k hka hkb
      refine (hfacet (f k) w).1 ?_
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨a, fun h => hka (Set.mem_singleton_iff.1 h).symm, b,
        fun h => hkb (Set.mem_singleton_iff.1 h).symm, rfl⟩
    have hbound : ∀ N, |inner ℝ (B N) w| ≤ 2 * ‖w‖ / ((N : ℝ) + 1) := by
      intro N
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      simp only [B]
      rw [real_inner_smul_left, abs_mul, abs_inv, abs_of_pos hN, sum_inner]
      let s := (Finset.range (N + 1)).filter (fun k => f k = a ∨ f k = b)
      have hsum : ∑ k ∈ Finset.range (N + 1), inner ℝ (m k) w =
          ∑ k ∈ s, inner ℝ (m k) w := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs with h
        · rfl
        · push Not at h
          exact hzero k h.1 h.2
      have hcard : s.card ≤ 2 := by
        have : s.card ≤ ({a, b} : Finset I).card := by
          apply Finset.card_le_card_of_injOn f
          · intro k hk
            simp only [s, Finset.coe_filter] at hk
            rcases hk.2 with h | h
            · rw [h]; simp
            · rw [h]; simp
          · intro k _ l _ h
            exact f.injective h
        exact this.trans Finset.card_le_two
      have habs : |∑ k ∈ s, inner ℝ (m k) w| ≤ s.card * ‖w‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ k ∈ s, |inner ℝ (m k) w| ≤ ‖w‖ := by
          intro k _
          refine (abs_real_inner_le_norm _ _).trans ?_
          have : ‖m k‖ = 1 := hnorm _
          rw [this, one_mul]
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
      have hc2 : (s.card : ℝ) ≤ 2 := by exact_mod_cast hcard
      calc ((N : ℝ) + 1)⁻¹ * |∑ k ∈ s, inner ℝ (m k) w|
          ≤ ((N : ℝ) + 1)⁻¹ * (s.card * ‖w‖) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ ≤ ((N : ℝ) + 1)⁻¹ * (2 * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hw0) (by positivity)
        _ = 2 * ‖w‖ / ((N : ℝ) + 1) := by ring
    have t1 : Tendsto (fun N => inner ℝ (B N) w) atTop (𝓝 (inner ℝ g w)) :=
      hg.inner tendsto_const_nhds
    have t2 : Tendsto (fun N => inner ℝ (B N) w) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => 2 * ‖w‖ / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have := h.const_mul (2 * ‖w‖)
        rw [mul_zero] at this
        exact this.congr (fun N => by ring)
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact squeeze_zero (fun N => abs_nonneg _) hbound h0
    exact tendsto_nhds_unique t1 t2
  have hgg : inner ℝ g g = 0 := by
    have hle : directions v Set.univ ≤ LinearMap.ker ((innerSL ℝ g : H →L[ℝ] ℝ) : H →ₗ[ℝ] ℝ) := by
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]
        rintro x ⟨a, -, b, -, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply]
        exact hperp a b
      · exact (innerSL ℝ g).isClosed_ker
    have hmem : g ∈ directions v Set.univ := by rw [hdir]; trivial
    have := hle hmem
    simpa using this
  rw [real_inner_self_eq_norm_sq] at hgg
  linarith

end R105395
namespace R105395

open OMA.S_mo_105395 Filter Topology

noncomputable def aa (k j : ℕ) : ℝ := if j = 0 then (k : ℝ) + 2 else 1

noncomputable def vv (k j : ℕ) : Model := lp.single 2 j (aa k j)

noncomputable def ee (j : ℕ) : Model := lp.single 2 j (1 : ℝ)

lemma aa_pos (k j : ℕ) : 0 < aa k j := by
  unfold aa; split_ifs <;> positivity

lemma coord (j : ℕ) (r : ℝ) (y : Model) : inner ℝ (lp.single 2 j r) y = r * y j := by
  rw [lp.inner_single_left]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma single_apply' (j m : ℕ) (r : ℝ) : (lp.single 2 j r : Model) m = if m = j then r else 0 := by
  rw [lp.single_apply]
  by_cases h : m = j
  · subst h; simp
  · simp [h]

lemma vdiff (k j l : ℕ) (y : Model) :
    inner ℝ (vv k j - vv k l) y = aa k j * y j - aa k l * y l := by
  rw [inner_sub_left, vv, vv, coord, coord]

/-- the key decay lemma -/
lemma zeroes (k i : ℕ) (y : Model)
    (hy : ∀ j l, j ≠ i → l ≠ i → aa k j * y j = aa k l * y l) :
    ∀ m, m ≠ i → y m = 0 := by
  let J : ℕ → ℕ := fun t => t + i + 2
  have hJi : ∀ t, J t ≠ i := fun t => by simp only [J]; omega
  have hJa : ∀ t, aa k (J t) = 1 := fun t => by
    simp only [aa, J]; rw [if_neg (by omega)]
  have hconst : ∀ t, y (J t) = y (J 0) := by
    intro t
    have := hy (J t) (J 0) (hJi t) (hJi 0)
    rwa [hJa, hJa, one_mul, one_mul] at this
  have hsum : Summable (fun j => ‖y j‖ ^ ((2 : ENNReal).toReal)) :=
    (lp.memℓp y).summable (by norm_num)
  have ht := hsum.tendsto_atTop_zero
  have hJt : Tendsto J atTop atTop := by
    apply tendsto_atTop_mono (fun t => (by simp only [J]; omega : t ≤ J t))
    exact tendsto_id
  have h2 := ht.comp hJt
  have h3 : (fun t => ‖y (J t)‖ ^ ((2 : ENNReal).toReal)) =
      fun _ => ‖y (J 0)‖ ^ ((2 : ENNReal).toReal) := by
    funext t
    rw [hconst t]
  have h4 : Tendsto (fun t => ‖y (J t)‖ ^ ((2 : ENNReal).toReal)) atTop (𝓝 0) := h2
  rw [h3, tendsto_const_nhds_iff] at h4
  have h5 : y (J 0) = 0 := by
    have h6 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
    rw [h6, Real.rpow_two, sq_eq_zero_iff, norm_eq_zero] at h4
    exact h4
  intro m hm
  have := hy m (J 0) hm (hJi 0)
  rw [h5, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (aa_pos k m).ne'

lemma perp_of {D : Set Model} {y : Model} (h : ∀ u ∈ D, inner ℝ u y = 0) :
    y ∈ (Submodule.span ℝ D)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x z _ _ hx hz => rw [inner_add_left, hx, hz, add_zero]
  | smul r x _ hx => rw [real_inner_smul_left, hx, mul_zero]

lemma perp_iff (k : ℕ) (s : Set ℕ) (y : Model) :
    y ∈ (Submodule.span ℝ {x | ∃ i ∈ s, ∃ j ∈ s, x = vv k i - vv k j})ᗮ ↔
      ∀ j ∈ s, ∀ l ∈ s, aa k j * y j = aa k l * y l := by
  constructor
  · intro hy j hj l hl
    rw [Submodule.mem_orthogonal] at hy
    have := hy (vv k j - vv k l) (Submodule.subset_span ⟨j, hj, l, hl, rfl⟩)
    rw [vdiff] at this
    linarith
  · intro h
    apply perp_of
    rintro _ ⟨j, hj, l, hl, rfl⟩
    rw [vdiff, h j hj l hl, sub_self]

lemma facet (k i : ℕ) (x : Model) :
    x ∈ directions (vv k) ({i}ᶜ : Set ℕ) ↔ inner ℝ (ee i) x = 0 := by
  unfold directions
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  constructor
  · intro hx
    apply hx
    rw [perp_iff]
    intro j hj l hl
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hj hl
    simp only [ee, single_apply', if_neg hj, if_neg hl, mul_zero]
  · intro hx u hu
    rw [perp_iff] at hu
    have hz := zeroes k i u (fun j l hj hl => hu j hj l hl)
    have hu' : u = (u i) • ee i := by
      ext m
      simp only [ee, lp.coeFn_smul, Pi.smul_apply, single_apply', smul_eq_mul]
      by_cases hm : m = i
      · subst hm; simp
      · rw [hz m hm, if_neg hm, mul_zero]
    rw [hu', real_inner_smul_left, hx, mul_zero]

lemma dir_top (k : ℕ) : directions (vv k) Set.univ = ⊤ := by
  unfold directions
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  have hbot : (Submodule.span ℝ {x | ∃ i ∈ (Set.univ : Set ℕ), ∃ j ∈ (Set.univ : Set ℕ),
      x = vv k i - vv k j})ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [perp_iff] at hy
    have h0 := zeroes k 0 y (fun j l _ _ => hy j trivial l trivial)
    have h1 := zeroes k 1 y (fun j l _ _ => hy j trivial l trivial)
    ext m
    by_cases hm : m = 0
    · subst hm; rw [h1 0 (by norm_num)]; rfl
    · rw [h0 m hm]; rfl
  rw [hbot, Submodule.bot_orthogonal_eq_top]

lemma fn (k : ℕ) : FacetNormals (vv k) ee := by
  refine ⟨dir_top k, ?_, ?_, ?_⟩
  · intro i
    rw [ee, lp.norm_single (by norm_num)]
    simp
  · intro i x
    exact facet k i x
  · intro i j hij
    rw [ee, coord, vv, vv]
    simp [single_apply', Ne.symm hij]
    exact aa_pos k i

lemma ee_orth (i j : ℕ) (h : i ≠ j) : inner ℝ (ee i) (ee j) = 0 := by
  rw [ee, coord, ee, single_apply', if_neg h, mul_zero]

lemma dist_sq (k i j : ℕ) (h : i ≠ j) :
    dist (vv k i) (vv k j) ^ 2 = aa k i ^ 2 + aa k j ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, vdiff]
  simp [vv, single_apply', h, Ne.symm h]
  ring

lemma part2 : ∃ v n : ℕ → ℕ → Model,
      (∀ k, FacetNormals (v k) (n k) ∧
        ∀ i j, i ≠ j → inner ℝ (n k i) (n k j) = 0) ∧
      ∀ k l, k ≠ l → ¬ ∃ e : ℕ ≃ ℕ,
        ∀ i j, dist (v k i) (v k j) = dist (v l (e i)) (v l (e j)) := by
  refine ⟨vv, fun _ => ee, fun k => ⟨fn k, ee_orth⟩, ?_⟩
  rintro k l hkl ⟨e, he⟩
  have hne : e.symm 0 ≠ e.symm 1 := fun h => by simpa using e.symm.injective h
  have hd := he (e.symm 0) (e.symm 1)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hd
  have hd2 : dist (vv k (e.symm 0)) (vv k (e.symm 1)) ^ 2 = dist (vv l 0) (vv l 1) ^ 2 := by
    rw [hd]
  rw [dist_sq k _ _ hne, dist_sq l 0 1 (by norm_num)] at hd2
  have hl0 : aa l 0 = (l : ℝ) + 2 := by simp [aa]
  have hl1 : aa l 1 = 1 := by simp [aa]
  rw [hl0, hl1] at hd2
  have hk : (k : ℝ) ≠ (l : ℝ) := by exact_mod_cast hkl
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA0 : ∀ q : ℕ, aa q 0 = (q : ℝ) + 2 := fun q => by simp [aa]
  have hA1 : ∀ q m : ℕ, m ≠ 0 → aa q m = 1 := fun q m hm => by simp [aa, hm]
  by_cases h0 : e.symm 0 = 0
  · have h1 : e.symm 1 ≠ 0 := fun h => hne (h0.trans h.symm)
    rw [h0, hA0, hA1 k _ h1] at hd2
    apply hk
    nlinarith
  · by_cases h1 : e.symm 1 = 0
    · rw [h1, hA0, hA1 k _ h0] at hd2
      apply hk
      nlinarith
    · rw [hA1 k _ h0, hA1 k _ h1] at hd2
      nlinarith

end R105395

theorem OMA.solution : type_of% @OMA.S_mo_105395.main :=
  ⟨fun v n c hF hc => R105395.part1 v n c hF hc, R105395.part2⟩
