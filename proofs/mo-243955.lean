import OMAStatements.S_mo_243955

/-!
# Proof of OMA.S_mo_243955.main

Suppose for contradiction that `m * k ≥ n * (n + 1 - k)` for an edge partition of a
bipartite graph on `Fin n + Fin n` into `m` induced `k`-edge matchings with `3 ≤ k < n`.
For every vertex in an induced `k`-matching, the remaining `k - 1` endpoints on the
opposite side are non-neighbors, so every degree is at most `n + 1 - k`. Equality of the
edge count `m * k` forces every vertex on both sides to have degree `n + 1 - k`, so
for each matching `i` and index `j`, the non-neighborhood of `a i j` equals the image
of `Finset.univ.erase j` under `b i`, and symmetrically for `b i j`.

Picking a matching `i₀`, a vertex `x₀ = a i₀ j₀` is adjacent to any `y₁ ∉ range (b i₀)`,
giving a second matching `i₁` containing `(x₀, y₁) = (a i₁ j₁, b i₁ j₁)`. Since `k ≥ 3`,
there exist distinct `j₂, j₃ ≠ j₁`; their `b i₁`-images lie in the non-neighborhood of `x₀`
and hence equal `b i₀ l₂`, `b i₀ l₃` for distinct `l₂ ≠ l₃`. Using `¬ E (a i₁ j₂) (b i₁ j₃)`
and `E (a i₁ j₂) (b i₁ j₂)` forces `a i₁ j₂ = a i₀ l₂`, whence `i₁ = i₀` by injectivity,
contradicting `y₁ ∉ range (b i₀)`.
-/

namespace MO243955Proof

open scoped BigOperators

theorem proof_main :
    ∀ (n k m : ℕ), 3 ≤ k → k < n → k ∣ n →
      ∀ (E : Fin n → Fin n → Prop) (a b : Fin m → Fin k ↪ Fin n),
        Function.Injective (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)) →
        (∀ x y, E x y ↔ ∃ i j, (a i j, b i j) = (x, y)) →
        (∀ i j l, E (a i j) (b i l) ↔ j = l) →
        m * k < n * (n + 1 - k) := by
  classical
  intro n k m hk3 hkn _ E a b hinj hE hind
  by_contra hnot
  have hge : n * (n + 1 - k) ≤ m * k := le_of_not_gt hnot
  let eFin : Fin m × Fin k → Fin n × Fin n := fun p => (a p.1 p.2, b p.1 p.2)
  let S : Finset (Fin n × Fin n) := Finset.univ.image eFin
  have hS_card : S.card = m * k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hS_mem : ∀ x y : Fin n, (x, y) ∈ S ↔ E x y := by
    intro x y
    rw [Finset.mem_image, hE]
    constructor
    · rintro ⟨⟨i, j⟩, _, hp⟩
      exact ⟨i, j, hp⟩
    · rintro ⟨i, j, hp⟩
      exact ⟨⟨i, j⟩, Finset.mem_univ _, hp⟩
  have hS_eq : S = Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2) := by
    ext ⟨x, y⟩
    simp [hS_mem x y]
  let Nx : Fin n → Finset (Fin n) := fun x => Finset.univ.filter (fun y => E x y)
  let My : Fin n → Finset (Fin n) := fun y => Finset.univ.filter (fun x => E x y)
  let Dx : Fin n → Finset (Fin n) := fun x => Finset.univ.filter (fun y => ¬ E x y)
  let Dy : Fin n → Finset (Fin n) := fun y => Finset.univ.filter (fun x => ¬ E x y)
  have hS_row : S.card = ∑ x : Fin n, (Nx x).card := by
    rw [hS_eq, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Finset.card_filter (fun y => E x y) Finset.univ).symm
  have hS_col : S.card = ∑ y : Fin n, (My y).card := by
    rw [hS_eq, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (Finset.card_filter (fun x => E x y) Finset.univ).symm
  have hpart : ∀ (P : Fin n → Prop),
      (Finset.univ.filter P).card + (Finset.univ.filter (fun z => ¬ P z)).card = n := by
    intro P
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _z : Fin n, 1
    · exact Finset.sum_congr rfl fun z _ => by by_cases hz : P z <;> simp [hz]
    · simp
  have hNx_add : ∀ x : Fin n, (Nx x).card + (Dx x).card = n := fun x => hpart _
  have hMy_add : ∀ y : Fin n, (My y).card + (Dy y).card = n := fun y => hpart _
  have hNx_le : ∀ x : Fin n, (Nx x).card ≤ n + 1 - k := by
    intro x
    by_cases hne : (Nx x).Nonempty
    · rcases hne with ⟨y, hy⟩
      have hExy : E x y := (Finset.mem_filter.mp hy).2
      rcases (hE x y).mp hExy with ⟨i, j, hij⟩
      have hx : a i j = x := congrArg Prod.fst hij
      have hsub : (Finset.univ.erase j).image (b i) ⊆ Dx x := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hx, hind]
        exact hlj.symm
      have hcard_le : k - 1 ≤ (Dx x).card := by
        have himg : ((Finset.univ.erase j).image (b i)).card = k - 1 := by
          rw [Finset.card_image_of_injective _ (b i).injective,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [← himg]
        exact Finset.card_le_card hsub
      have hadd := hNx_add x
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hMy_le : ∀ y : Fin n, (My y).card ≤ n + 1 - k := by
    intro y
    by_cases hne : (My y).Nonempty
    · rcases hne with ⟨x, hx⟩
      have hExy : E x y := (Finset.mem_filter.mp hx).2
      rcases (hE x y).mp hExy with ⟨i, j, hij⟩
      have hy : b i j = y := congrArg Prod.snd hij
      have hsub : (Finset.univ.erase j).image (a i) ⊆ Dy y := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hy, hind]
        exact hlj
      have hcard_le : k - 1 ≤ (Dy y).card := by
        have himg : ((Finset.univ.erase j).image (a i)).card = k - 1 := by
          rw [Finset.card_image_of_injective _ (a i).injective,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [← himg]
        exact Finset.card_le_card hsub
      have hadd := hMy_add y
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hsum_row : ∑ x : Fin n, (Nx x).card = ∑ _x : Fin n, (n + 1 - k) := by
    have hle : ∑ x : Fin n, (Nx x).card ≤ ∑ _x : Fin n, (n + 1 - k) :=
      Finset.sum_le_sum fun x _ => hNx_le x
    have hconst : ∑ _x : Fin n, (n + 1 - k) = n * (n + 1 - k) := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [← hS_row, hS_card] at hle ⊢
    omega
  have hsum_col : ∑ y : Fin n, (My y).card = ∑ _y : Fin n, (n + 1 - k) := by
    have hle : ∑ y : Fin n, (My y).card ≤ ∑ _y : Fin n, (n + 1 - k) :=
      Finset.sum_le_sum fun y _ => hMy_le y
    have hconst : ∑ _y : Fin n, (n + 1 - k) = n * (n + 1 - k) := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [← hS_col, hS_card] at hle ⊢
    omega
  have hNx_eq : ∀ x : Fin n, (Nx x).card = n + 1 - k := by
    have h := (Finset.sum_eq_sum_iff_of_le fun x _ => hNx_le x).mp hsum_row
    exact fun x => h x (Finset.mem_univ x)
  have hMy_eq : ∀ y : Fin n, (My y).card = n + 1 - k := by
    have h := (Finset.sum_eq_sum_iff_of_le fun y _ => hMy_le y).mp hsum_col
    exact fun y => h y (Finset.mem_univ y)
  have hDx_card : ∀ x : Fin n, (Dx x).card = k - 1 := fun x => by
    have h1 := hNx_add x
    have h2 := hNx_eq x
    omega
  have hDy_card : ∀ y : Fin n, (Dy y).card = k - 1 := fun y => by
    have h1 := hMy_add y
    have h2 := hMy_eq y
    omega
  have hDx_eq : ∀ i j, Dx (a i j) = (Finset.univ.erase j).image (b i) := by
    intro i j
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hind]
      exact (Finset.mem_erase.mp hl).1.symm
    · rw [hDx_card, Finset.card_image_of_injective _ (b i).injective,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hDy_eq : ∀ i j, Dy (b i j) = (Finset.univ.erase j).image (a i) := by
    intro i j
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hind]
      exact (Finset.mem_erase.mp hl).1
    · rw [hDy_card, Finset.card_image_of_injective _ (a i).injective,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hm_pos : 0 < m := by
    have hpos : 0 < n * (n + 1 - k) := Nat.mul_pos (by omega) (by omega)
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, zero_mul] at hge
    omega
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  let x₀ : Fin n := a i₀ j₀
  let Y₀ : Finset (Fin n) := Finset.univ.image (b i₀)
  have hY₀_card : Y₀.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_image_of_injective _ (b i₀).injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fin]
    exact hkn
  obtain ⟨y₁, hy₁_mem⟩ : ∃ y₁ : Fin n, y₁ ∉ Y₀ := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ Y₀ := fun y _ => hall y
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hY₀_card)
  have hE₀₁ : E x₀ y₁ := by
    by_contra hnotE
    have hy₁_Dx : y₁ ∈ Dx x₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotE⟩
    dsimp [x₀] at hy₁_Dx
    rw [hDx_eq i₀ j₀] at hy₁_Dx
    rcases Finset.mem_image.mp hy₁_Dx with ⟨l, _, rfl⟩
    exact hy₁_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  rcases (hE x₀ y₁).mp hE₀₁ with ⟨i₁, j₁, hij₁⟩
  have hx₀_eq : a i₁ j₁ = x₀ := congrArg Prod.fst hij₁
  have hy₁_eq : b i₁ j₁ = y₁ := congrArg Prod.snd hij₁
  have herase_card : 1 < (Finset.univ.erase j₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.one_lt_card.mp herase_card with ⟨j₂, hj₂, j₃, hj₃, hj₂₃⟩
  have hDx_same : (Finset.univ.erase j₁).image (b i₁) = (Finset.univ.erase j₀).image (b i₀) := by
    rw [← hDx_eq i₁ j₁, hx₀_eq, ← hDx_eq i₀ j₀]
  have hb₂_mem : b i₁ j₂ ∈ (Finset.univ.erase j₀).image (b i₀) := by
    rw [← hDx_same]
    exact Finset.mem_image_of_mem _ hj₂
  have hb₃_mem : b i₁ j₃ ∈ (Finset.univ.erase j₀).image (b i₀) := by
    rw [← hDx_same]
    exact Finset.mem_image_of_mem _ hj₃
  rcases Finset.mem_image.mp hb₂_mem with ⟨l₂, _, hl₂_eq⟩
  rcases Finset.mem_image.mp hb₃_mem with ⟨l₃, _, hl₃_eq⟩
  have hnotE₂₃ : ¬ E (a i₁ j₂) (b i₁ j₃) := by
    rw [hind]
    exact hj₂₃
  rw [← hl₃_eq] at hnotE₂₃
  have ha₂_mem : a i₁ j₂ ∈ Dy (b i₀ l₃) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotE₂₃⟩
  rw [hDy_eq i₀ l₃] at ha₂_mem
  rcases Finset.mem_image.mp ha₂_mem with ⟨t, _, ht_eq⟩
  have hE₂₂ : E (a i₁ j₂) (b i₁ j₂) := (hind i₁ j₂ j₂).mpr rfl
  rw [← ht_eq, ← hl₂_eq, hind] at hE₂₂
  subst hE₂₂
  have hpair : eFin (i₀, t) = eFin (i₁, j₂) := Prod.ext ht_eq hl₂_eq
  have heq : (i₀, t) = (i₁, j₂) := hinj hpair
  have hi_eq : i₀ = i₁ := congrArg Prod.fst heq
  rw [← hi_eq] at hy₁_eq
  exact hy₁_mem (by rw [← hy₁_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j₁))

end MO243955Proof

theorem OMA.solution : type_of% @OMA.S_mo_243955.main := MO243955Proof.proof_main
