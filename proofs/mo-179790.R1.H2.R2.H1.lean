import OMAReductions.R_mo_179790_R1_H2_R2
import Mathlib

/-!
# Proof of MathOverflow 179790 reduction step R1.H2.R2.H1

If `P` and `Q` are partial orders with the fixed point property (`FPP`) and at least
one factor admits all binary meets or all binary joins, then `P × Q` has `FPP`.

Key steps:
1. Using `WellOrderingRel` on any chain `C ⊆ P`, extract a cofinal subset `W ⊆ C`
   whose `<`-order refines `WellOrderingRel`.
2. If `P` has `FPP`, any chain `C ⊆ P` has a nonempty set `U` of upper bounds in `P`,
   and `U` itself has `FPP` (any fixed-point-free monotone map `U → U` extends to
   `P → P` by sending `p ∉ U` to the minimal element of `W` not below `p`).
3. If `P` has `FPP` and all binary joins, every monotone `g : P →o P` has a greatest
   fixed point (the maximal element of `{p | p ≤ g p}` via Zorn's lemma, using `FPP`
   of chain upper bounds to stay in `{p | p ≤ g p}`).
4. For `F : P × Q →o P × Q`, the greatest fixed point `m q` of `p ↦ (F (p, q)).1`
   is monotone in `q`; `FPP Q` applied to `q ↦ (F (m q, q)).2` yields a fixed point.
5. Binary meets reduce via `Pᵒᵈ`, and `Q`-hypotheses reduce via `Prod.swap`.
-/

namespace OMA.Mo179790R1H2R2H1

open OMA.S_mo_179790 (FPP)
open scoped Classical

private lemma fpp_upperBounds_and_nonempty {P : Type} [PartialOrder P] (hP : FPP P)
    (C : Set P) (hC : IsChain (· ≤ ·) C) :
    let U : Set P := {u | ∀ c ∈ C, c ≤ u}
    U.Nonempty ∧ FPP U := by
  intro U
  let r : C → C → Prop := WellOrderingRel
  have hwf : WellFounded r := (inferInstance : IsWellOrder C r).wf
  have htrich : Std.Trichotomous r := inferInstance
  let W : Set C := {x | ∀ y : C, r y x → y.1 < x.1}
  have hW_cof : ∀ c : C, ∃ x ∈ W, c.1 ≤ x.1 := by
    intro c
    have hS : ({z : C | c.1 ≤ z.1} : Set C).Nonempty := ⟨c, le_rfl⟩
    rcases hwf.has_min {z : C | c.1 ≤ z.1} hS with ⟨x, hcx, hxmin⟩
    refine ⟨x, ?_, hcx⟩
    intro y hyx
    by_contra hnotlt
    have hxy : x.1 ≤ y.1 := by
      rcases hC.total x.2 y.2 with h1 | h2
      · exact h1
      · by_cases heq : y.1 = x.1
        · exact heq.symm.le
        · exact False.elim (hnotlt (lt_of_le_of_ne h2 heq))
    exact hxmin y (le_trans hcx hxy) hyx
  have mem_W_or_not_ub : ∀ u : P, u ∉ U → ({x : C | x ∈ W ∧ ¬ x.1 ≤ u} : Set C).Nonempty := by
    intro u huU
    have hex : ∃ c ∈ C, ¬ c ≤ u := by
      by_contra hall
      push Not at hall
      exact huU hall
    rcases hex with ⟨c, hcC, hncu⟩
    rcases hW_cof ⟨c, hcC⟩ with ⟨x, hxW, hcx⟩
    exact ⟨x, hxW, fun hxu => hncu (le_trans hcx hxu)⟩
  let pick : ∀ u : P, u ∉ U → C := fun u huU =>
    Classical.choose (hwf.has_min {x : C | x ∈ W ∧ ¬ x.1 ≤ u} (mem_W_or_not_ub u huU))
  have hpick_spec : ∀ u (huU : u ∉ U),
      pick u huU ∈ W ∧ ¬ (pick u huU).1 ≤ u ∧
      ∀ y : C, y ∈ W → ¬ y.1 ≤ u → ¬ r y (pick u huU) := by
    intro u huU
    have hs := Classical.choose_spec
      (hwf.has_min {x : C | x ∈ W ∧ ¬ x.1 ≤ u} (mem_W_or_not_ub u huU))
    exact ⟨hs.1.1, hs.1.2, fun y hyW hny => hs.2 y ⟨hyW, hny⟩⟩
  have hU_ne : U.Nonempty := by
    by_contra hU_empty
    have hnotU : ∀ p : P, p ∉ U := fun p hp => hU_empty ⟨p, hp⟩
    let f : P →o P :=
      { toFun := fun p => (pick p (hnotU p)).1
        monotone' := by
          intro p q hpq
          have hq_spec := hpick_spec q (hnotU q)
          have hp_spec := hpick_spec p (hnotU p)
          have hnqp : ¬ (pick q (hnotU q)).1 ≤ p := fun h => hq_spec.2.1 (le_trans h hpq)
          have hnrel : ¬ r (pick q (hnotU q)) (pick p (hnotU p)) :=
            hp_spec.2.2 _ hq_spec.1 hnqp
          by_cases hlt : r (pick p (hnotU p)) (pick q (hnotU q))
          · exact (hq_spec.1 _ hlt).le
          · by_cases hgt : r (pick q (hnotU q)) (pick p (hnotU p))
            · exact False.elim (hnrel hgt)
            · exact le_of_eq (congrArg Subtype.val (htrich.trichotomous _ _ hlt hgt)) }
    rcases hP f with ⟨p, hfp⟩
    have hspec := hpick_spec p (hnotU p)
    have hle : (pick p (hnotU p)).1 ≤ p := hfp.le
    exact hspec.2.1 hle
  refine ⟨hU_ne, ?_⟩
  intro h
  by_contra hnofix
  push Not at hnofix
  let f : P →o P :=
    { toFun := fun p => if hp : p ∈ U then (h ⟨p, hp⟩).1 else (pick p hp).1
      monotone' := by
        intro p q hpq
        dsimp only
        by_cases hp : p ∈ U
        · have hq : q ∈ U := fun c hc => le_trans (hp c hc) hpq
          rw [dif_pos hp, dif_pos hq]
          exact h.monotone (Subtype.mk_le_mk.mpr hpq)
        · by_cases hq : q ∈ U
          · rw [dif_neg hp, dif_pos hq]
            exact (h ⟨q, hq⟩).2 (pick p hp).1 (pick p hp).2
          · rw [dif_neg hp, dif_neg hq]
            have hq_spec := hpick_spec q hq
            have hp_spec := hpick_spec p hp
            have hnqp : ¬ (pick q hq).1 ≤ p := fun hle => hq_spec.2.1 (le_trans hle hpq)
            have hnrel : ¬ r (pick q hq) (pick p hp) :=
              hp_spec.2.2 _ hq_spec.1 hnqp
            by_cases hlt : r (pick p hp) (pick q hq)
            · exact (hq_spec.1 _ hlt).le
            · by_cases hgt : r (pick q hq) (pick p hp)
              · exact False.elim (hnrel hgt)
              · exact le_of_eq (congrArg Subtype.val (htrich.trichotomous _ _ hlt hgt)) }
  rcases hP f with ⟨p, hfp⟩
  change (if hp : p ∈ U then (h ⟨p, hp⟩).1 else (pick p hp).1) = p at hfp
  by_cases hp : p ∈ U
  · rw [dif_pos hp] at hfp
    exact hnofix ⟨p, hp⟩ (Subtype.ext hfp)
  · rw [dif_neg hp] at hfp
    exact (hpick_spec p hp).2.1 hfp.le

private lemma exists_greatest_fix_of_join {P : Type} [PartialOrder P] (hP : FPP P)
    (hjoin : ∀ x y : P, ∃ z, IsLUB ({x, y} : Set P) z) (g : P →o P) :
    ∃ m : P, g m = m ∧ ∀ p : P, p ≤ g p → p ≤ m := by
  let S : Set P := {p | p ≤ g p}
  have hS_ne : S.Nonempty := by
    rcases hP g with ⟨p₀, hp₀⟩
    exact ⟨p₀, hp₀.symm.le⟩
  have hzorn : ∃ m, Maximal (fun x => x ∈ S) m := by
    apply zorn_le₀ S
    intro C hCS hC
    by_cases hCne : C.Nonempty
    · rcases fpp_upperBounds_and_nonempty hP C hC with ⟨_, hU_fpp⟩
      let U : Set P := {u | ∀ c ∈ C, c ≤ u}
      let gu : U →o U :=
        { toFun := fun u => ⟨g u.1, fun c hc => le_trans (hCS hc) (g.monotone (u.2 c hc))⟩
          monotone' := fun u v huv => g.monotone huv }
      rcases hU_fpp gu with ⟨u, hgu⟩
      have hgu_eq : g u.1 = u.1 := congrArg Subtype.val hgu
      exact ⟨u.1, hgu_eq.symm.le, u.2⟩
    · rcases hS_ne with ⟨p₀, hp₀⟩
      exact ⟨p₀, hp₀, fun c hc => False.elim (hCne ⟨c, hc⟩)⟩
  rcases hzorn with ⟨m, hm⟩
  have hmS : m ∈ S := hm.1
  have hmmax : ∀ a ∈ S, m ≤ a → a = m := fun a haS hma => le_antisymm (hm.2 haS hma) hma
  have hmgreatest : ∀ p ∈ S, p ≤ m := by
    intro p hpS
    rcases hjoin m p with ⟨z, hzLUB⟩
    have hm_le : m ≤ z := hzLUB.1 (Set.mem_insert m {p})
    have hp_le : p ≤ z := hzLUB.1 (Set.mem_insert_of_mem m rfl)
    have hzS : z ∈ S := by
      apply hzLUB.2
      rintro w (rfl | hw)
      · exact le_trans hmS (g.monotone hm_le)
      · rw [Set.mem_singleton_iff.mp hw]
        exact le_trans hpS (g.monotone hp_le)
    have hzm : z = m := hmmax z hzS hm_le
    exact hzm ▸ hp_le
  have hgm_eq : g m = m := by
    have hgmS : g m ∈ S := g.monotone hmS
    exact le_antisymm (hmgreatest (g m) hgmS) hmS
  exact ⟨m, hgm_eq, hmgreatest⟩

private lemma fpp_prod_of_join_left {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (hP : FPP P) (hQ : FPP Q)
    (hjoin : ∀ x y : P, ∃ z, IsLUB ({x, y} : Set P) z) :
    FPP (P × Q) := by
  intro F
  let slice : Q → (P →o P) := fun q =>
    { toFun := fun p => (F (p, q)).1
      monotone' := fun p₁ p₂ hp => (F.monotone (Prod.mk_le_mk.mpr ⟨hp, le_rfl⟩)).1 }
  let m : Q → P := fun q => Classical.choose (exists_greatest_fix_of_join hP hjoin (slice q))
  have hm_fix : ∀ q : Q, (F (m q, q)).1 = m q := fun q =>
    (Classical.choose_spec (exists_greatest_fix_of_join hP hjoin (slice q))).1
  have hm_great : ∀ q : Q, ∀ p : P, p ≤ (F (p, q)).1 → p ≤ m q := fun q =>
    (Classical.choose_spec (exists_greatest_fix_of_join hP hjoin (slice q))).2
  have hm_mono : Monotone m := by
    intro q₁ q₂ hq
    apply hm_great q₂ (m q₁)
    calc m q₁ = (F (m q₁, q₁)).1 := (hm_fix q₁).symm
      _ ≤ (F (m q₁, q₂)).1 := (F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hq⟩)).1
  let ψ : Q →o Q :=
    { toFun := fun q => (F (m q, q)).2
      monotone' := fun q₁ q₂ hq =>
        (F.monotone (Prod.mk_le_mk.mpr ⟨hm_mono hq, hq⟩)).2 }
  rcases hQ ψ with ⟨q₀, hq₀⟩
  exact ⟨(m q₀, q₀), Prod.ext (hm_fix q₀) hq₀⟩

private lemma fpp_orderDual {P : Type} [PartialOrder P] (hP : FPP P) : FPP Pᵒᵈ := by
  intro f
  let g : P →o P :=
    { toFun := fun x => OrderDual.ofDual (f (OrderDual.toDual x))
      monotone' := fun x y hxy => f.monotone (OrderDual.toDual_le_toDual.mpr hxy) }
  rcases hP g with ⟨x, hx⟩
  exact ⟨OrderDual.toDual x, congrArg OrderDual.toDual hx⟩

private lemma fpp_of_orderDual {P : Type} [PartialOrder P] (hP : FPP Pᵒᵈ) : FPP P := by
  intro f
  let g : Pᵒᵈ →o Pᵒᵈ :=
    { toFun := fun x => OrderDual.toDual (f (OrderDual.ofDual x))
      monotone' := fun x y hxy => f.monotone (OrderDual.ofDual_le_ofDual.mpr hxy) }
  rcases hP g with ⟨x, hx⟩
  exact ⟨OrderDual.ofDual x, congrArg OrderDual.ofDual hx⟩

private lemma fpp_prod_comm {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (h : FPP (Q × P)) : FPP (P × Q) := by
  intro F
  let G : Q × P →o Q × P :=
    { toFun := fun qp => (F (qp.2, qp.1)).swap
      monotone' := fun a b hab =>
        Prod.swap_le_swap.mpr (F.monotone (Prod.mk_le_mk.mpr ⟨hab.2, hab.1⟩)) }
  rcases h G with ⟨⟨q, p⟩, hqp⟩
  exact ⟨(p, q), Prod.ext (congrArg Prod.snd hqp) (congrArg Prod.fst hqp)⟩

private lemma fpp_prod_of_meet_left {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (hP : FPP P) (hQ : FPP Q)
    (hmeet : ∀ x y : P, ∃ z, IsGLB ({x, y} : Set P) z) :
    FPP (P × Q) := by
  have hP' : FPP Pᵒᵈ := fpp_orderDual hP
  have hQ' : FPP Qᵒᵈ := fpp_orderDual hQ
  have hjoin : ∀ x y : Pᵒᵈ, ∃ z, IsLUB ({x, y} : Set Pᵒᵈ) z := by
    intro x y
    rcases hmeet (OrderDual.ofDual x) (OrderDual.ofDual y) with ⟨z, hz⟩
    refine ⟨OrderDual.toDual z, ?_, ?_⟩
    · rintro w (rfl | hw)
      · exact hz.1 (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.mp hw]
        exact hz.1 (Set.mem_insert_of_mem _ rfl)
    · intro b hb
      apply hz.2
      rintro w (rfl | hw)
      · exact hb (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.mp hw]
        exact hb (Set.mem_insert_of_mem _ rfl)
  have hPQ' : FPP (Pᵒᵈ × Qᵒᵈ) := fpp_prod_of_join_left hP' hQ' hjoin
  have hPQ : FPP (P × Q)ᵒᵈ := by
    intro f
    let f' : Pᵒᵈ × Qᵒᵈ →o Pᵒᵈ × Qᵒᵈ :=
      { toFun := fun a => OrderDual.toDual (OrderDual.ofDual (f (OrderDual.toDual (OrderDual.ofDual a.1, OrderDual.ofDual a.2))))
        monotone' := by
          intro a b hab
          have h1 : (OrderDual.ofDual b.1, OrderDual.ofDual b.2) ≤
              (OrderDual.ofDual a.1, OrderDual.ofDual a.2) := ⟨hab.1, hab.2⟩
          exact f.monotone h1 }
    rcases hPQ' f' with ⟨⟨a, b⟩, hab⟩
    refine ⟨OrderDual.toDual (OrderDual.ofDual a, OrderDual.ofDual b), ?_⟩
    have ha := congrArg Prod.fst hab
    have hb := congrArg Prod.snd hab
    exact OrderDual.ofDual_inj.mp (Prod.ext ha hb)
  exact fpp_of_orderDual hPQ

end OMA.Mo179790R1H2R2H1

theorem OMA.solution : OMA.R_mo_179790_R1_H2_R2.H1 := by
  intro P Q _ _ hP hQ h
  rcases h with hPmeet | hPjoin | hQmeet | hQjoin
  · exact OMA.Mo179790R1H2R2H1.fpp_prod_of_meet_left hP hQ hPmeet
  · exact OMA.Mo179790R1H2R2H1.fpp_prod_of_join_left hP hQ hPjoin
  · exact OMA.Mo179790R1H2R2H1.fpp_prod_comm
      (OMA.Mo179790R1H2R2H1.fpp_prod_of_meet_left hQ hP hQmeet)
  · exact OMA.Mo179790R1H2R2H1.fpp_prod_comm
      (OMA.Mo179790R1H2R2H1.fpp_prod_of_join_left hQ hP hQjoin)
