import OMAStatements.S_mo_77907
import Mathlib

namespace OMA.P77907
open OMA.S_mo_77907 Finset

theorem le_cn {V C : Type*} [Fintype V] (f : V → V → C) (c : C) (T : Finset V)
    (h : Mono f c T) : T.card ≤ cliqueNumber f c := by
  classical
  unfold cliqueNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem cn_exists {V C : Type*} [Fintype V] (f : V → V → C) (c : C) :
    ∃ T, Mono f c T ∧ T.card = cliqueNumber f c := by
  classical
  unfold cliqueNumber
  obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_sup _
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (show Mono f c ∅ from fun x hx => absurd hx (Finset.notMem_empty x))⟩⟩
    Finset.card
  exact ⟨T, (Finset.mem_filter.mp hT).2, h.symm⟩

theorem cn_le {V C : Type*} [Fintype V] (f : V → V → C) (c : C) (m : ℕ)
    (h : ∀ T, Mono f c T → T.card ≤ m) : cliqueNumber f c ≤ m := by
  obtain ⟨T, hT, he⟩ := cn_exists f c
  rw [← he]; exact h T hT

theorem cn_prod {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (f : V → V → C) (g : W → W → C) (c : C) :
    cliqueNumber (productColor f g) c = cliqueNumber f c * cliqueNumber g c := by
  classical
  apply le_antisymm
  · apply cn_le
    intro S hS
    classical
    have hA : Mono f c (S.image Prod.fst) := by
      intro a ha a' ha' hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha'
      have hxy : x ≠ y := fun h => hne (by rw [h])
      have := hS x hx y hy hxy
      simp only [productColor, if_neg hne] at this
      exact this
    rw [Finset.card_eq_sum_card_image Prod.fst S]
    calc ∑ a ∈ S.image Prod.fst, (S.filter fun x => x.1 = a).card
        ≤ ∑ a ∈ S.image Prod.fst, cliqueNumber g c := by
          apply Finset.sum_le_sum
          intro a _
          have hinj : Set.InjOn Prod.snd ((S.filter fun x => x.1 = a) : Set (V × W)) := by
            intro x hx y hy hxy
            have h1 := (Finset.mem_filter.mp hx).2
            have h2 := (Finset.mem_filter.mp hy).2
            exact Prod.ext (h1.trans h2.symm) hxy
          rw [← Finset.card_image_of_injOn hinj]
          apply le_cn
          intro b hb b' hb' hne
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
          have h1 := Finset.mem_filter.mp hx
          have h2 := Finset.mem_filter.mp hy
          have hxy : x ≠ y := fun h => hne (by rw [h])
          have := hS x h1.1 y h2.1 hxy
          simp only [productColor, if_pos (h1.2.trans h2.2.symm)] at this
          exact this
      _ = (S.image Prod.fst).card * cliqueNumber g c := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ cliqueNumber f c * cliqueNumber g c :=
          Nat.mul_le_mul_right _ (le_cn f c _ hA)
  · obtain ⟨A, hA, hAc⟩ := cn_exists f c
    obtain ⟨B, hB, hBc⟩ := cn_exists g c
    rw [← hAc, ← hBc, ← Finset.card_product]
    apply le_cn
    intro x hx y hy hne
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
    simp only [productColor]
    split_ifs with h
    · exact hB _ hx2 _ hy2 (fun h' => hne (Prod.ext h h'))
    · exact hA _ hx1 _ hy1 h

theorem cn_pow {V C : Type*} [Fintype V] [DecidableEq V] (h : V → V → C) (d c : C) :
    ∀ t, cliqueNumber (powerColor h d t) c = (cliqueNumber h c) ^ t
  | 0 => by
    rw [pow_zero]
    apply le_antisymm
    · apply cn_le
      intro T _
      have := Finset.card_le_univ T
      have h1 : Fintype.card (Words V 0) = 1 := rfl
      omega
    · have := le_cn (powerColor h d 0) c (Finset.univ : Finset (Words V 0))
        (fun x _ y _ hxy => absurd (Subsingleton.elim (α := PUnit) x y) hxy)
      have h1 : (Finset.univ : Finset (Words V 0)).card = 1 := rfl
      rw [h1] at this
      simpa using this
  | t + 1 => by
    have := cn_pow h d c t
    have h2 := cn_prod (W := Words V t) h (powerColor h d t) c
    rw [pow_succ, ← this, mul_comm]
    exact h2

theorem card_words (r : ℕ) : ∀ t, Fintype.card (Words (Fin r) t) = r ^ t
  | 0 => rfl
  | t + 1 => by
    have := card_words r t
    show Fintype.card (Fin r × Words (Fin r) t) = r ^ (t+1)
    rw [Fintype.card_prod, this, Fintype.card_fin, pow_succ, mul_comm]

theorem symm_pow {V C : Type*} [DecidableEq V] (h : V → V → C) (hs : ∀ x y, h x y = h y x)
    (d : C) : ∀ t (x y : Words V t), powerColor h d t x y = powerColor h d t y x
  | 0 => fun _ _ => rfl
  | t + 1 => fun x y => by
    show productColor h (powerColor h d t) x y = productColor h (powerColor h d t) y x
    simp only [productColor]
    by_cases hxy : x.1 = y.1
    · rw [if_pos hxy, if_pos hxy.symm]; exact symm_pow h hs d t _ _
    · rw [if_neg hxy, if_neg (Ne.symm hxy)]; exact hs _ _

theorem two_bound {V : Type*} [DecidableEq V] (red blue : V → V → Prop)
    (hr : ∀ x y, red x y → red y x) (hb : ∀ x y, blue x y → blue y x) :
    ∀ n a b (S : Finset V), a + b ≤ n →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → red x y ∨ blue x y) →
      (∀ T ⊆ S, PairwiseOn red T → T.card ≤ a) →
      (∀ T ⊆ S, PairwiseOn blue T → T.card ≤ b) → S.card ≤ two a b := by
  intro n
  induction n with
  | zero =>
    intro a b S hab _ hR _
    have ha : a = 0 := by omega
    subst ha
    rcases S.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    · have := hR {v} (Finset.singleton_subset_iff.mpr hv)
        (fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy)
      simp at this
  | succ n ih =>
    intro a b S hab hcol hR hB
    rcases S.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    have single : ∀ (P : V → V → Prop), PairwiseOn P {v} :=
      fun P x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
    match a, b with
    | 0, _ =>
      have := hR {v} (Finset.singleton_subset_iff.mpr hv) (single red)
      simp at this
    | a + 1, 0 =>
      have := hB {v} (Finset.singleton_subset_iff.mpr hv) (single blue)
      simp at this
    | a + 1, b + 1 =>
      classical
      set R := (S.erase v).filter (fun x => red v x) with hRdef
      set B := (S.erase v).filter (fun x => ¬ red v x) with hBdef
      have hcard : S.card = 1 + R.card + B.card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := S.erase v) (fun x => red v x)
        rw [Finset.card_erase_of_mem hv] at h1
        have h2 := Finset.card_pos.mpr ⟨v, hv⟩
        rw [hRdef, hBdef]
        omega
      have hRS : R ⊆ S := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
      have hBS : B ⊆ S := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
      have hR' : R.card ≤ two a (b + 1) := by
        apply ih a (b+1) R (by omega)
        · intro x hx y hy hxy; exact hcol x (hRS hx) y (hRS hy) hxy
        · intro T hT hTr
          have hvT : v ∉ T := fun h => by
            have := (Finset.mem_filter.mp (hT h)).1; simp at this
          have := hR (insert v T) (Finset.insert_subset hv (hT.trans hRS)) (by
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact (Finset.mem_filter.mp (hT hy')).2
            · exact hr _ _ (Finset.mem_filter.mp (hT hx')).2
            · exact hTr x hx' y hy' hxy)
          rw [Finset.card_insert_of_notMem hvT] at this; omega
        · intro T hT hTb; exact hB T (hT.trans hRS) hTb
      have hB' : B.card ≤ two (a + 1) b := by
        apply ih (a+1) b B (by omega)
        · intro x hx y hy hxy; exact hcol x (hBS hx) y (hBS hy) hxy
        · intro T hT hTr; exact hR T (hT.trans hBS) hTr
        · intro T hT hTb
          have hvT : v ∉ T := fun h => by
            have := (Finset.mem_filter.mp (hT h)).1; simp at this
          have hvb : ∀ x ∈ T, blue v x := by
            intro x hx
            have hxB := Finset.mem_filter.mp (hT hx)
            have hne : v ≠ x := fun h => by rw [← h] at hxB; simp at hxB
            rcases hcol v hv x (hBS (hT hx)) hne with h | h
            · exact absurd h hxB.2
            · exact h
          have := hB (insert v T) (Finset.insert_subset hv (hT.trans hBS)) (by
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact hvb y hy'
            · exact hb _ _ (hvb x hx')
            · exact hTb x hx' y hy' hxy)
          rw [Finset.card_insert_of_notMem hvT] at this; omega
      rw [hcard]
      have e : two (a + 1) (b + 1) = 1 + two a (b + 1) + two (a + 1) b := by rw [two]
      rw [e]
      omega

theorem bucket {V K : Type*} [DecidableEq V] [DecidableEq K] (f : V → V → K)
    (hf : ∀ x y, f x y = f y x) (s : ℕ) (hs : ∀ c T, Mono f c T → T.card ≤ s) :
    ∀ q (P : Finset K) (S : Finset V), P.card = q →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y ∈ P) → S.card ≤ bucketBound q s := by
  intro q
  induction q with
  | zero =>
    intro P S hP hS
    rw [Finset.card_eq_zero] at hP; subst hP
    show S.card ≤ 1
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    exact Finset.notMem_empty _ (hS x hx y hy hne)
  | succ q ih =>
    intro P S hP hS
    obtain ⟨j, hj⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
    show S.card ≤ two s (bucketBound q s)
    apply two_bound (fun x y => f x y = j) (fun x y => f x y ∈ P.erase j)
      (fun x y h => (hf y x).trans h) (fun x y h => (hf y x) ▸ h) (s + bucketBound q s) s
      (bucketBound q s) S le_rfl
    · intro x hx y hy hxy
      by_cases h : f x y = j
      · exact Or.inl h
      · exact Or.inr (Finset.mem_erase.mpr ⟨h, hS x hx y hy hxy⟩)
    · intro T _ hT; exact hs j T hT
    · intro T hT hTb
      apply ih (P.erase j) T (by rw [Finset.card_erase_of_mem hj, hP]; rfl)
      intro x hx y hy hxy; exact hTb x hx y hy hxy

theorem bb12 : bucketBound 1 2 = 2 := by
  show two 2 1 = 2
  repeat rw [two]

theorem bb22 : bucketBound 2 2 = 5 := by
  show two 2 (two 2 1) = 5
  repeat rw [two]

theorem base_symm : ∀ x y : Fin 16, base x y = base y x := by decide +kernel

theorem base_tri : ∀ x y z : Fin 16, x ≠ y → y ≠ z → x ≠ z →
    base x y = base x z → base x y = base y z → False := by decide +kernel

theorem base_mono : ∀ c T, Mono base c T → T.card ≤ 2 := by
  intro c T hT
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp h
  exact base_tri a b d hab hbd had ((hT a ha b hb hab).trans (hT a ha d hd had).symm)
    ((hT a ha b hb hab).trans (hT b hb d hd hbd).symm)

theorem merged_cn_false : cliqueNumber merged false = 2 := by
  apply le_antisymm
  · apply cn_le
    intro T hT
    rw [← bb12]
    exact bucket base base_symm 2 base_mono 1 (Finset.univ.filter fun j => merge j = false) T
      (by decide) (fun x hx y hy hxy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT x hx y hy hxy⟩)
  · have h := le_cn merged false ({0, 1} : Finset (Fin 16)) (by unfold Mono PairwiseOn; decide)
    simpa using h

theorem merged_cn_true : cliqueNumber merged true = 5 := by
  apply le_antisymm
  · apply cn_le
    intro T hT
    rw [← bb22]
    exact bucket base base_symm 2 base_mono 2 (Finset.univ.filter fun j => merge j = true) T
      (by decide) (fun x hx y hy hxy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT x hx y hy hxy⟩)
  · have h := le_cn merged true ({0, 3, 5, 9, 14} : Finset (Fin 16)) (by unfold Mono PairwiseOn; decide)
    have h5 : ({0, 3, 5, 9, 14} : Finset (Fin 16)).card = 5 := by decide
    rw [h5] at h; exact h

end OMA.P77907

open OMA.S_mo_77907 OMA.P77907 in
theorem OMA.solution : type_of% @OMA.S_mo_77907.main := by
  refine ⟨?_, base_mono, ?_⟩
  · intro r k₁ k₂ s f hf hs g d t
    have hsym : ∀ x y, regroup f g x y = regroup f g y x := fun x y => by
      simp only [regroup, hf x y]
    refine ⟨card_words r t, symm_pow _ hsym d t, fun c => ⟨cn_pow _ d c t, ?_⟩⟩
    rw [cn_pow _ d c t]
    apply Nat.pow_le_pow_left
    apply cn_le
    intro T hT
    exact bucket f hf s hs _ (Finset.univ.filter fun j => g j = c) T rfl
      (fun x hx y hy hxy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT x hx y hy hxy⟩)
  · intro t
    have hsym : ∀ x y, merged x y = merged y x := fun x y => by
      simp only [merged, regroup, base_symm x y]
    refine ⟨card_words 16 t, symm_pow _ hsym false t, ?_, ?_⟩
    · rw [cn_pow, merged_cn_false]
    · rw [cn_pow, merged_cn_true]
