import OMAStatements.S_mo_107208
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape DerivedCategory

namespace OMA.P107208

variable {A : Type*} [Category* A] [Abelian A]

open scoped Classical in
noncomputable def iotaF (X : CochainComplex A ℤ) (q : ℤ) (j : ℤ) :
    (X.stupidTrunc (embeddingUpIntGE q)).X j ⟶ X.X j :=
  if h : ∃ k, (embeddingUpIntGE q).f k = j then
    (X.stupidTruncXIso (embeddingUpIntGE q) h.choose_spec).hom else 0

lemma iotaF_eq (X : CochainComplex A ℤ) (q : ℤ) (k : ℕ) (j : ℤ)
    (h : (embeddingUpIntGE q).f k = j) :
    iotaF X q j = (X.stupidTruncXIso (embeddingUpIntGE q) h).hom := by
  have hex : ∃ k, (embeddingUpIntGE q).f k = j := ⟨k, h⟩
  rw [iotaF, dif_pos hex]
  have hk : hex.choose = k := (embeddingUpIntGE q).injective_f (by rw [hex.choose_spec, h])
  have key : ∀ (k' : ℕ) (h' : (embeddingUpIntGE q).f k' = j), k' = k →
      (X.stupidTruncXIso (embeddingUpIntGE q) h').hom =
        (X.stupidTruncXIso (embeddingUpIntGE q) h).hom := by
    rintro k' h' rfl; rfl
  exact key _ _ hk

lemma ge_f (q : ℤ) (k : ℕ) : (embeddingUpIntGE q).f k = q + k := rfl

lemma le_f (p : ℤ) (k : ℕ) : (embeddingUpIntLE p).f k = p - k := rfl

lemma iotaF_comm (X : CochainComplex A ℤ) (q : ℤ) (i j : ℤ) :
    (X.stupidTrunc (embeddingUpIntGE q)).d i j ≫ iotaF X q j = iotaF X q i ≫ X.d i j := by
  by_cases hij : (up ℤ).Rel i j
  · by_cases hi : ∃ k, (embeddingUpIntGE q).f k = i
    · obtain ⟨k, hk⟩ := hi
      have hj : (embeddingUpIntGE q).f (k + 1) = j := by
        simp only [ge_f, up_Rel] at hk hij ⊢; push_cast; omega
      rw [iotaF_eq X q k i hk, iotaF_eq X q (k + 1) j hj]
      subst hk hj
      simp only [HomologicalComplex.stupidTruncXIso, HomologicalComplex.stupidTrunc,
        HomologicalComplex.extend_d_eq _ _ rfl rfl, Iso.trans_hom, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [HomologicalComplex.restriction_d_eq X _ rfl rfl]
      simp [HomologicalComplex.restrictionXIso]
    · apply (HomologicalComplex.isZero_stupidTrunc_X X (embeddingUpIntGE q) i
        (by simpa using hi)).eq_of_src
  · simp [HomologicalComplex.shape _ _ _ hij]

noncomputable def iota (X : CochainComplex A ℤ) (q : ℤ) :
    X.stupidTrunc (embeddingUpIntGE q) ⟶ X where
  f j := iotaF X q j
  comm' i j _ := (iotaF_comm X q i j).symm

lemma hasLift (X : CochainComplex A ℤ) (p : ℤ) :
    (embeddingUpIntLE p).HasLift (𝟙 (X.restriction (embeddingUpIntLE p))) := by
  intro j hj i' _
  exfalso
  apply hj.2 (j + 1)
  simp only [le_f, up_Rel]
  push_cast
  ring

noncomputable def pi (X : CochainComplex A ℤ) (p : ℤ) :
    X ⟶ X.stupidTrunc (embeddingUpIntLE p) :=
  (embeddingUpIntLE p).liftExtend (𝟙 _) (hasLift X p)

lemma pi_f (X : CochainComplex A ℤ) (p : ℤ) (k : ℕ) (j : ℤ) (h : (embeddingUpIntLE p).f k = j) :
    (pi X p).f j = (X.stupidTruncXIso (embeddingUpIntLE p) h).inv := by
  rw [pi, ComplexShape.Embedding.liftExtend_f _ _ _ h]
  subst h
  refine Eq.trans ?_ (Iso.trans_inv _ _).symm
  simp only [HomologicalComplex.restrictionXIso, HomologicalComplex.id_f, Category.id_comp,
    eqToIso.inv]
  rfl

lemma iota_pi_zero (X : CochainComplex A ℤ) (q : ℕ) :
    iota X q ≫ pi X ((q : ℤ) - 1) = 0 := by
  ext j
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  by_cases hj : (q : ℤ) ≤ j
  · apply (HomologicalComplex.isZero_stupidTrunc_X X (embeddingUpIntLE ((q : ℤ) - 1)) j ?_).eq_of_tgt
    intro k hk; rw [le_f] at hk; omega
  · apply (HomologicalComplex.isZero_stupidTrunc_X X (embeddingUpIntGE (q : ℤ)) j ?_).eq_of_src
    intro k hk; rw [ge_f] at hk; omega

lemma shortExact (X : CochainComplex A ℤ) (q : ℕ) :
    (ShortComplex.mk (iota X q) (pi X ((q : ℤ) - 1)) (iota_pi_zero X q)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  by_cases hj : (q : ℤ) ≤ j
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (embeddingUpIntGE (q : ℤ)).f k = j :=
      ⟨(j - q).toNat, by rw [ge_f]; omega⟩
    have h3 : IsZero ((X.stupidTrunc (embeddingUpIntLE ((q : ℤ) - 1))).X j) := by
      apply HomologicalComplex.isZero_stupidTrunc_X
      intro k hk; rw [le_f] at hk; omega
    have hg : ((ShortComplex.mk (iota X q) (pi X ((q : ℤ) - 1)) (iota_pi_zero X q)).map
        (HomologicalComplex.eval A (up ℤ) j)).g = 0 := h3.eq_of_tgt _ _
    have : IsIso ((ShortComplex.mk (iota X q) (pi X ((q : ℤ) - 1)) (iota_pi_zero X q)).map
        (HomologicalComplex.eval A (up ℤ) j)).f := by
      show IsIso (iotaF X q j)
      rw [iotaF_eq X q k j hk]; infer_instance
    have : Epi ((ShortComplex.mk (iota X q) (pi X ((q : ℤ) - 1)) (iota_pi_zero X q)).map
        (HomologicalComplex.eval A (up ℤ) j)).g := h3.epi _
    exact ⟨(ShortComplex.exact_iff_epi _ hg).2 inferInstance⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (embeddingUpIntLE ((q : ℤ) - 1)).f k = j :=
      ⟨((q : ℤ) - 1 - j).toNat, by rw [le_f]; omega⟩
    have h1 : IsZero ((X.stupidTrunc (embeddingUpIntGE (q : ℤ))).X j) := by
      apply HomologicalComplex.isZero_stupidTrunc_X
      intro k hk; rw [ge_f] at hk; omega
    have hf : ((ShortComplex.mk (iota X q) (pi X ((q : ℤ) - 1)) (iota_pi_zero X q)).map
        (HomologicalComplex.eval A (up ℤ) j)).f = 0 := h1.eq_of_src _ _
    have : IsIso ((ShortComplex.mk (iota X q) (pi X ((q : ℤ) - 1)) (iota_pi_zero X q)).map
        (HomologicalComplex.eval A (up ℤ) j)).g := by
      show IsIso ((pi X ((q : ℤ) - 1)).f j)
      rw [pi_f X _ k j hk]; infer_instance
    have : Mono ((ShortComplex.mk (iota X q) (pi X ((q : ℤ) - 1)) (iota_pi_zero X q)).map
        (HomologicalComplex.eval A (up ℤ) j)).f := h1.mono _
    exact ⟨(ShortComplex.exact_iff_mono _ hf).2 inferInstance⟩

end OMA.P107208

theorem OMA.solution : type_of% @OMA.S_mo_107208.main := by
  intro A B _ _ _ _ _ _ F _ _ RF _ _ α _ X _ q
  intro tail head
  refine ⟨OMA.P107208.iota X q, OMA.P107208.pi X ((q : ℤ) - 1), ?_, ?_, ?_⟩
  · intro k j h
    exact OMA.P107208.iotaF_eq X q k j h
  · intro k j h
    exact OMA.P107208.pi_f X _ k j h
  · have hS := OMA.P107208.shortExact X q
    refine ⟨RF.map (triangleOfSESδ hS) ≫ (RF.commShiftIso (1 : ℤ)).hom.app _, ?_⟩
    exact RF.map_distinguished _ (triangleOfSES_distinguished hS)
