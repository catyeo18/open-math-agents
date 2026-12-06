import OMAStatements.S_mo_330890

namespace OMA.P_mo_330890

open Finset

private lemma card_powersetCard_filter_superset {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finset V} {R : ℕ} (hPR : P.card ≤ R) :
    ((Finset.univ.powersetCard R).filter (fun T => P ⊆ T)).card =
      (Fintype.card V - P.card).choose (R - P.card) := by
  have hbij : ((Finset.univ.powersetCard R).filter (fun T => P ⊆ T)).card =
      ((Finset.univ \ P).powersetCard (R - P.card)).card := by
    refine Finset.card_bij (fun T _ => T \ P) ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hT
      rcases hT with ⟨hTcard, hPT⟩
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ T) Subset.rfl, ?_⟩
      have hsum := Finset.card_union_of_disjoint (disjoint_sdiff_self_left : Disjoint (T \ P) P)
      rw [Finset.sdiff_union_of_subset hPT] at hsum
      omega
    · intro T1 hT1 T2 hT2 heq
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hT1 hT2
      have h1 := Finset.sdiff_union_of_subset hT1.2
      have h2 := Finset.sdiff_union_of_subset hT2.2
      rw [← h1, ← h2, heq]
    · intro A hA
      rw [mem_powersetCard] at hA
      rcases hA with ⟨hAsub, hAcard⟩
      have hdisj : Disjoint A P := disjoint_of_subset_left hAsub disjoint_sdiff_self_left
      refine ⟨A ∪ P, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj]
      omega
  rw [hbij, Finset.card_powersetCard]
  have hsum : (Finset.univ \ P : Finset V).card + P.card = Fintype.card V := by
    have h1 := Finset.card_union_of_disjoint
      (disjoint_sdiff_self_left : Disjoint (Finset.univ \ P) P)
    rw [Finset.sdiff_union_of_subset (Finset.subset_univ P), Finset.card_univ] at h1
    exact h1.symm
  have hdiff : (Finset.univ \ P : Finset V).card = Fintype.card V - P.card := by omega
  rw [hdiff]

private lemma part1 (k n : ℕ) :
    ∀ R N : ℕ, n ≤ R → R ≤ N → OMA.S_mo_330890.RamseyAt k n R →
      ∀ c : Finset (Fin N) → Bool,
        N.choose R ≤ (OMA.S_mo_330890.monoSets k n c).card * (N - n).choose (R - n) := by
  classical
  intro R N hnR _hRN hR c
  let U : Finset (Finset (Fin N)) := Finset.univ.powersetCard R
  have hUsub : U ⊆ (OMA.S_mo_330890.monoSets k n c).biUnion
      (fun s => (Finset.univ.powersetCard R).filter (fun T => s ⊆ T)) := by
    intro T hT
    have hTcard : T.card = R := (mem_powersetCard.mp hT).2
    have hcard_coe : Fintype.card T = R := by simpa using hTcard
    let e : Fin R ≃ T := (Fintype.equivFinOfCardEq hcard_coe).symm
    let f : Fin R → Fin N := fun i => (e i).1
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    let c' : Finset (Fin R) → Bool := fun A => c (A.image f)
    obtain ⟨s', hs'_card, b, hb⟩ := hR c'
    let s : Finset (Fin N) := s'.image f
    have hs_card : s.card = n := by
      rw [Finset.card_image_of_injective _ hf, hs'_card]
    have hs_sub : s ⊆ T := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, _, rfl⟩
      exact (e i).2
    have hs_mono : OMA.S_mo_330890.Mono k c s := by
      refine ⟨b, fun e0 he0_sub he0_card => ?_⟩
      let e0' : Finset (Fin R) := s'.filter (fun i => f i ∈ e0)
      have he0'_img : e0'.image f = e0 := by
        ext x
        simp only [mem_image, mem_filter, e0']
        constructor
        · rintro ⟨i, ⟨_, hix⟩, rfl⟩
          exact hix
        · intro hx
          have hxs : x ∈ s := he0_sub hx
          rcases mem_image.mp hxs with ⟨i, his', rfl⟩
          exact ⟨i, ⟨his', hx⟩, rfl⟩
      have he0'_card : e0'.card = k := by
        rw [← Finset.card_image_of_injective e0' hf, he0'_img, he0_card]
      have he0'_sub : e0' ⊆ s' := Finset.filter_subset _ _
      rw [← he0'_img]
      exact hb e0' he0'_sub he0'_card
    have hs_mem : s ∈ OMA.S_mo_330890.monoSets k n c := by
      rw [OMA.S_mo_330890.monoSets, mem_filter, mem_powersetCard]
      exact ⟨⟨subset_univ s, hs_card⟩, hs_mono⟩
    refine mem_biUnion.mpr ⟨s, hs_mem, ?_⟩
    exact mem_filter.mpr ⟨hT, hs_sub⟩
  have hcard_le : U.card ≤ ∑ s ∈ OMA.S_mo_330890.monoSets k n c,
      ((Finset.univ.powersetCard R).filter (fun T => s ⊆ T)).card :=
    (Finset.card_le_card hUsub).trans Finset.card_biUnion_le
  have hUcard : U.card = N.choose R := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hUcard] at hcard_le
  have hsum_eq : ∑ s ∈ OMA.S_mo_330890.monoSets k n c,
      ((Finset.univ.powersetCard R).filter (fun T => s ⊆ T)).card =
      (OMA.S_mo_330890.monoSets k n c).card * (N - n).choose (R - n) := by
    calc ∑ s ∈ OMA.S_mo_330890.monoSets k n c,
          ((Finset.univ.powersetCard R).filter (fun T => s ⊆ T)).card
        = ∑ _s ∈ OMA.S_mo_330890.monoSets k n c, (N - n).choose (R - n) := by
          refine Finset.sum_congr rfl (fun s hs => ?_)
          have hs_card : s.card = n := by
            rw [OMA.S_mo_330890.monoSets, mem_filter, mem_powersetCard] at hs
            exact hs.1.2
          have h1 := card_powersetCard_filter_superset (V := Fin N) (P := s) (R := R)
            (by omega)
          simpa [hs_card] using h1
      _ = (OMA.S_mo_330890.monoSets k n c).card * (N - n).choose (R - n) := by
          rw [Finset.sum_const, smul_eq_mul]
  omega

private lemma part2 (k n : ℕ) (hkn : 2 ≤ n) :
    ∀ h : ℕ, ¬ OMA.S_mo_330890.RamseyAt k n h → ∀ m : ℕ,
      ∃ c : Finset (Fin h × Fin m) → Bool,
        (OMA.S_mo_330890.monoSets k n c).card ≤ (h * m.choose 2) * (h * m - 2).choose (n - 2) := by
  classical
  intro h hh m
  rw [OMA.S_mo_330890.RamseyAt] at hh
  push_neg at hh
  obtain ⟨c0, hc0⟩ := hh
  let c : Finset (Fin h × Fin m) → Bool := fun e => c0 (e.image Prod.fst)
  refine ⟨c, ?_⟩
  let Pairs : Finset (Finset (Fin h × Fin m)) :=
    Finset.univ.biUnion (fun i : Fin h =>
      (Finset.univ.powersetCard 2).image (fun A : Finset (Fin m) => A.image (fun x => (i, x))))
  have hPairs_card_two : ∀ P ∈ Pairs, P.card = 2 := by
    intro P hP
    rw [mem_biUnion] at hP
    rcases hP with ⟨i, _, hPi⟩
    rw [mem_image] at hPi
    rcases hPi with ⟨A, hA, rfl⟩
    have hinj : Function.Injective (fun x : Fin m => (i, x)) := by
      intro x y hxy
      exact (Prod.ext_iff.mp hxy).2
    rw [Finset.card_image_of_injective _ hinj, (mem_powersetCard.mp hA).2]
  have hPairs_le : Pairs.card ≤ h * m.choose 2 := by
    calc Pairs.card
        ≤ ∑ i : Fin h, ((Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).image
            (fun A => A.image (fun x => (i, x)))).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin h, (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
            refine Finset.sum_le_sum (fun i _ => Finset.card_image_le)
      _ = h * m.choose 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmono_sub : OMA.S_mo_330890.monoSets k n c ⊆
      Pairs.biUnion (fun P => (Finset.univ.powersetCard n).filter (fun S => P ⊆ S)) := by
    intro S hS
    have hS' := hS
    rw [OMA.S_mo_330890.monoSets, mem_filter, mem_powersetCard] at hS'
    rcases hS' with ⟨⟨_, hScard⟩, hSmono⟩
    have hnot_inj : ¬ Set.InjOn Prod.fst (S : Set (Fin h × Fin m)) := by
      intro hinj
      let T : Finset (Fin h) := S.image Prod.fst
      have hTcard : T.card = n := by
        rw [Finset.card_image_of_injOn hinj, hScard]
      have hTmono : OMA.S_mo_330890.Mono k c0 T := by
        rcases hSmono with ⟨b, hb⟩
        refine ⟨b, fun e' he'_sub he'_card => ?_⟩
        let e : Finset (Fin h × Fin m) := S.filter (fun p => p.1 ∈ e')
        have he_img : e.image Prod.fst = e' := by
          ext i
          simp only [mem_image, mem_filter, e]
          constructor
          · rintro ⟨p, ⟨_, hp⟩, rfl⟩
            exact hp
          · intro hi
            have hiT : i ∈ T := he'_sub hi
            rcases mem_image.mp hiT with ⟨p, hpS, rfl⟩
            exact ⟨p, ⟨hpS, hi⟩, rfl⟩
        have he_sub : e ⊆ S := Finset.filter_subset _ _
        have he_inj : Set.InjOn Prod.fst (e : Set (Fin h × Fin m)) :=
          hinj.mono (by exact_mod_cast he_sub)
        have he_card : e.card = k := by
          rw [← Finset.card_image_of_injOn he_inj, he_img, he'_card]
        have hce : c e = b := hb e he_sub he_card
        simpa [c, he_img] using hce
      exact hc0 T hTcard hTmono
    rw [Set.InjOn] at hnot_inj
    push_neg at hnot_inj
    rcases hnot_inj with ⟨p, hpS, q, hqS, hpq_fst, hpq_ne⟩
    have hpq_snd : p.2 ≠ q.2 := by
      intro hsq
      apply hpq_ne
      exact Prod.ext hpq_fst hsq
    let A : Finset (Fin m) := {p.2, q.2}
    have hA_mem : A ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))) := by
      rw [mem_powersetCard]
      exact ⟨subset_univ A, Finset.card_pair hpq_snd⟩
    let P : Finset (Fin h × Fin m) := A.image (fun x => (p.1, x))
    have hP_mem : P ∈ Pairs := by
      rw [mem_biUnion]
      exact ⟨p.1, mem_univ _, mem_image.mpr ⟨A, hA_mem, rfl⟩⟩
    have hP_sub : P ⊆ S := by
      intro z hz
      rw [mem_image] at hz
      rcases hz with ⟨x, hxA, rfl⟩
      simp only [mem_insert, mem_singleton, A] at hxA
      rcases hxA with rfl | rfl
      · simpa using hpS
      · rw [hpq_fst]; simpa using hqS
    refine mem_biUnion.mpr ⟨P, hP_mem, ?_⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S, hScard⟩, hP_sub⟩
  have hcard_le : (OMA.S_mo_330890.monoSets k n c).card ≤
      ∑ P ∈ Pairs, ((Finset.univ.powersetCard n).filter (fun S => P ⊆ S)).card :=
    (Finset.card_le_card hmono_sub).trans Finset.card_biUnion_le
  have hsum_eq : ∑ P ∈ Pairs, ((Finset.univ.powersetCard n).filter (fun S => P ⊆ S)).card =
      Pairs.card * (h * m - 2).choose (n - 2) := by
    calc ∑ P ∈ Pairs, ((Finset.univ.powersetCard n).filter (fun S => P ⊆ S)).card
        = ∑ _P ∈ Pairs, (h * m - 2).choose (n - 2) := by
          refine Finset.sum_congr rfl (fun P hP => ?_)
          have hPcard := hPairs_card_two P hP
          have h1 := card_powersetCard_filter_superset (V := Fin h × Fin m) (P := P) (R := n)
            (by omega)
          simpa [hPcard, Fintype.card_prod, Fintype.card_fin] using h1
      _ = Pairs.card * (h * m - 2).choose (n - 2) := by
          rw [Finset.sum_const, smul_eq_mul]
  calc (OMA.S_mo_330890.monoSets k n c).card
      ≤ Pairs.card * (h * m - 2).choose (n - 2) := hsum_eq ▸ hcard_le
    _ ≤ (h * m.choose 2) * (h * m - 2).choose (n - 2) :=
        Nat.mul_le_mul_right _ hPairs_le

theorem main : ∀ k n : ℕ, 2 ≤ k → k ≤ n →
    (∀ R N : ℕ, n ≤ R → R ≤ N → OMA.S_mo_330890.RamseyAt k n R →
      ∀ c : Finset (Fin N) → Bool,
        N.choose R ≤ (OMA.S_mo_330890.monoSets k n c).card * (N - n).choose (R - n)) ∧
    (∀ h : ℕ, ¬ OMA.S_mo_330890.RamseyAt k n h → ∀ m : ℕ,
      ∃ c : Finset (Fin h × Fin m) → Bool,
        (OMA.S_mo_330890.monoSets k n c).card ≤ (h * m.choose 2) * (h * m - 2).choose (n - 2)) :=
  fun k n hk hkn => ⟨part1 k n, part2 k n (le_trans hk hkn)⟩

end OMA.P_mo_330890

theorem OMA.solution : type_of% @OMA.S_mo_330890.main :=
  OMA.P_mo_330890.main
