import OMAStatements.S_mo_509327
import Mathlib

-- Proof of the statement mo-509327 (well-ordered families of curves of every type below omega_2).

namespace P6M509327

open Cardinal OMA.S_mo_509327

theorem curveLt_asymm {S T : Set (ℝ × ℝ)} (h1 : CurveLt S T) (h2 : CurveLt T S) : False := by
  obtain ⟨X, ⟨p, hp, hpX⟩, ⟨q, hq, hqX⟩⟩ := h1.1
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only at hpX hqX
  subst hpX hqX
  have := h1.2 _ _ _ hp hq
  have := h2.2 _ _ _ hq hp
  linarith

theorem curveLt_irrefl {S : Set (ℝ × ℝ)} (h : CurveLt S S) : False := curveLt_asymm h h

abbrev W : Type := (Cardinal.aleph.{0} 1).ord.ToType

theorem mk_W : #W = Cardinal.aleph.{0} 1 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

theorem countable_Iio (w : W) : (Set.Iio w).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one]
  exact Cardinal.mk_Iio_toType_ord_lt w

theorem exists_gt (w : W) : ∃ γ : W, w < γ := by
  by_contra h
  push Not at h
  have hc : (Set.univ : Set W).Countable := by
    have : (Set.univ : Set W) ⊆ insert w (Set.Iio w) := by
      intro γ _
      rcases (h γ).lt_or_eq with h' | h'
      · exact Set.mem_insert_of_mem _ h'
      · exact h' ▸ Set.mem_insert _ _
    exact ((countable_Iio w).insert w).mono this
  have : Countable W := Set.countable_univ_iff.1 hc
  have h1 : #W ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [mk_W] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_aleph_one)

theorem card_le (α : Ordinal.{0}) (hα : α < (Cardinal.aleph.{0} 2).ord) :
    #α.ToType ≤ #W := by
  rw [Cardinal.mk_toType, mk_W]
  have h := Cardinal.lt_ord.1 hα
  have h2 : (2 : Ordinal) = Order.succ 1 := by
    rw [Order.succ_eq_add_one]; norm_num
  rw [h2, Cardinal.aleph_succ] at h
  exact Order.lt_succ_iff.1 h

theorem main_gen (α : Ordinal.{0}) (hα : α < (Cardinal.aleph.{0} 2).ord) :
      ∃ U : Set (Set (ℝ × ℝ)),
        (∀ C ∈ U, IsCurve C) ∧
        (∀ C ∈ U, ∀ C' ∈ U, Prod.fst '' C ⊆ Prod.fst '' C' ∨ Prod.fst '' C' ⊆ Prod.fst '' C) ∧
        (∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → CurveLt C C' ∨ CurveLt C' C) ∧
        ∃ hwo : IsWellOrder U (fun C C' => CurveLt C.1 C'.1),
          @Ordinal.type U (fun C C' => CurveLt C.1 C'.1) hwo = α := by
  classical
  set A := α.ToType
  obtain ⟨e⟩ := (Cardinal.le_def A W).1 (card_le α hα)
  have hWR : #W ≤ #ℝ := by
    rw [mk_W, Cardinal.mk_real]; exact Cardinal.aleph_one_le_continuum
  obtain ⟨x⟩ := (Cardinal.le_def W ℝ).1 hWR
  have hcount : ∀ γ : W, Countable {b : A // e b < γ} := by
    intro γ
    have : Countable (Set.Iio γ) := (countable_Iio γ).to_subtype
    exact Function.Injective.countable (f := fun b : {b : A // e b < γ} =>
      (⟨e b.1, b.2⟩ : Set.Iio γ)) (by
        intro b b' h
        apply Subtype.ext
        exact e.injective (congrArg Subtype.val h))
  have hf : ∀ γ : W, Nonempty ({b : A // e b < γ} ↪o ℝ) := fun γ =>
    haveI := hcount γ
    Order.embedding_from_countable_to_dense _ _
  let f : ∀ γ : W, {b : A // e b < γ} ↪o ℝ := fun γ => Classical.choice (hf γ)
  let C : A → Set (ℝ × ℝ) := fun b =>
    {p | ∃ γ : W, ∃ h : e b < γ, p = (x γ, f γ ⟨b, h⟩)}
  have memC : ∀ b X y, (X, y) ∈ C b ↔ ∃ γ : W, ∃ h : e b < γ, X = x γ ∧ y = f γ ⟨b, h⟩ := by
    intro b X y
    simp only [C, Set.mem_setOf_eq, Prod.mk.injEq]
  have hcurve : ∀ b, IsCurve (C b) := by
    intro b X y1 y2 h1 h2
    obtain ⟨γ1, h1', hX1, hy1⟩ := (memC _ _ _).1 h1
    obtain ⟨γ2, h2', hX2, hy2⟩ := (memC _ _ _).1 h2
    have : γ1 = γ2 := x.injective (hX1.symm.trans hX2)
    subst this
    rw [hy1, hy2]
  have hlt : ∀ b b', b < b' → CurveLt (C b) (C b') := by
    intro b b' hbb
    refine ⟨?_, ?_⟩
    · obtain ⟨γ, hγ⟩ := exists_gt (max (e b) (e b'))
      have h1 : e b < γ := lt_of_le_of_lt (le_max_left _ _) hγ
      have h2 : e b' < γ := lt_of_le_of_lt (le_max_right _ _) hγ
      refine ⟨x γ, ⟨(x γ, f γ ⟨b, h1⟩), (memC _ _ _).2 ⟨γ, h1, rfl, rfl⟩, rfl⟩,
        ⟨(x γ, f γ ⟨b', h2⟩), (memC _ _ _).2 ⟨γ, h2, rfl, rfl⟩, rfl⟩⟩
    · intro X y y' h1 h2
      obtain ⟨γ1, h1', hX1, hy1⟩ := (memC _ _ _).1 h1
      obtain ⟨γ2, h2', hX2, hy2⟩ := (memC _ _ _).1 h2
      have : γ1 = γ2 := x.injective (hX1.symm.trans hX2)
      subst this
      rw [hy1, hy2]
      exact (f γ1).lt_iff_lt.2 (show (⟨b, h1'⟩ : {b : A // e b < γ1}) < ⟨b', h2'⟩ from hbb)
  have hiff : ∀ b b', CurveLt (C b) (C b') ↔ b < b' := by
    intro b b'
    refine ⟨fun h => ?_, hlt b b'⟩
    rcases lt_trichotomy b b' with hb | hb | hb
    · exact hb
    · subst hb; exact (curveLt_irrefl h).elim
    · exact (curveLt_asymm h (hlt _ _ hb)).elim
  have hinj : Function.Injective C := by
    intro b b' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hb | hb
    · have := hlt _ _ hb; rw [h] at this; exact curveLt_irrefl this
    · have := hlt _ _ hb; rw [h] at this; exact curveLt_irrefl this
  let U : Set (Set (ℝ × ℝ)) := Set.range C
  let g : ((· < ·) : A → A → Prop) ↪r (fun C C' : U => CurveLt C.1 C'.1) :=
    { toFun := fun b => ⟨C b, b, rfl⟩
      inj' := by
        intro b b' h
        exact hinj (congrArg Subtype.val h)
      map_rel_iff' := by
        intro b b'
        exact hiff b b' }
  have gsurj : Function.Surjective g := by
    rintro ⟨_, b, rfl⟩
    exact ⟨b, rfl⟩
  let iso := RelIso.ofSurjective g gsurj
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact hcurve b
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩
    have key : ∀ b b' : A, e b ≤ e b' → Prod.fst '' C b' ⊆ Prod.fst '' C b := by
      intro b b' hle
      rintro X ⟨⟨X', y⟩, hp, rfl⟩
      obtain ⟨γ, hγ, hX, -⟩ := (memC _ _ _).1 hp
      have h1 : e b < γ := lt_of_le_of_lt hle hγ
      exact ⟨(x γ, f γ ⟨b, h1⟩), (memC _ _ _).2 ⟨γ, h1, rfl, rfl⟩, hX.symm⟩
    rcases le_total (e b) (e b') with h | h
    · exact Or.inr (key b b' h)
    · exact Or.inl (key b' b h)
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ hne
    rcases lt_trichotomy b b' with hb | hb | hb
    · exact Or.inl (hlt _ _ hb)
    · exact (hne (hb ▸ rfl)).elim
    · exact Or.inr (hlt _ _ hb)
  · have hwo : IsWellOrder U (fun C C' => CurveLt C.1 C'.1) :=
      iso.symm.toRelEmbedding.isWellOrder
    refine ⟨hwo, ?_⟩
    rw [← Ordinal.type_toType α]
    exact Ordinal.type_eq.2 ⟨iso.symm⟩

end P6M509327

theorem OMA.solution : type_of% @OMA.S_mo_509327.main := fun α hα => P6M509327.main_gen α hα
