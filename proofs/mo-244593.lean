import OMAStatements.S_mo_244593

namespace MO244593

open Finset OMA.S_mo_244593

/-! ### Part 1: Neighbors, connectedness, and characterization of `grow` -/

private lemma mem_neighbors_iff (p q : Cell) :
    q ∈ neighbors p ↔
      q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) := by
  simp only [neighbors, steps, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases hd with rfl | rfl | rfl | rfl
    · left; ext <;> dsimp <;> omega
    · right; left; ext <;> dsimp <;> omega
    · right; right; left; ext <;> dsimp <;> omega
    · right; right; right; ext <;> dsimp <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(1, 0), Or.inl rfl, by ext <;> dsimp <;> omega⟩
    · exact ⟨(-1, 0), Or.inr (Or.inl rfl), by ext <;> dsimp <;> omega⟩
    · exact ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), by ext <;> dsimp <;> omega⟩
    · exact ⟨(0, -1), Or.inr (Or.inr (Or.inr rfl)), by ext <;> dsimp <;> omega⟩

private lemma neighbors_symm {p q : Cell} (h : q ∈ neighbors p) : p ∈ neighbors q := by
  rw [mem_neighbors_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · right; left; exact Prod.ext (by dsimp; omega) rfl
  · left; exact Prod.ext (by dsimp; omega) rfl
  · right; right; right; exact Prod.ext rfl (by dsimp; omega)
  · right; right; left; exact Prod.ext rfl (by dsimp; omega)

private lemma mem_neighbors_shift (d p q : Cell) :
    q + d ∈ neighbors (p + d) ↔ q ∈ neighbors p := by
  simp only [mem_neighbors_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

private lemma mem_frontier_iff (A : Shape) (q : Cell) :
    q ∈ frontier A ↔ q ∉ A ∧ ∃ p ∈ A, q ∈ neighbors p := by
  unfold OMA.S_mo_244593.frontier
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  tauto

private def PathIn (A : Shape) (p q : Cell) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ y ∈ neighbors x) p q

private def Connected (A : Shape) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, PathIn A p q

private lemma pathIn_mono {A B : Shape} (hAB : A ⊆ B) {p q : Cell} (hp : PathIn A p q) :
    PathIn B p q :=
  Relation.ReflTransGen.mono (fun _ _ ⟨hx, hy, hn⟩ => ⟨hAB hx, hAB hy, hn⟩) p q hp

private lemma pathIn_symm {A : Shape} {p q : Cell} (hp : PathIn A p q) : PathIn A q p := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, neighbors_symm hstep.2.2⟩ ih

private lemma connected_singleton (p : Cell) : Connected {p} := by
  intro a ha b hb
  rw [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  exact Relation.ReflTransGen.refl

private lemma connected_square : Connected square := by
  have h1 : PathIn square (0, 0) (1, 0) :=
    Relation.ReflTransGen.single ⟨by decide, by decide, by rw [mem_neighbors_iff]; left; rfl⟩
  have h2 : PathIn square (1, 0) (1, 1) :=
    Relation.ReflTransGen.single ⟨by decide, by decide, by rw [mem_neighbors_iff]; right; right; left; rfl⟩
  have h3 : PathIn square (0, 0) (0, 1) :=
    Relation.ReflTransGen.single ⟨by decide, by decide, by rw [mem_neighbors_iff]; right; right; left; rfl⟩
  have hto0 : ∀ p ∈ square, PathIn square (0, 0) p := by
    intro p hp
    have : p = (1, 1) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (0, 0) := by
      simpa [square] using hp
    rcases this with rfl | rfl | rfl | rfl
    · exact h1.trans h2
    · exact h1
    · exact h3
    · exact Relation.ReflTransGen.refl
  intro a ha b hb
  exact (pathIn_symm (hto0 a ha)).trans (hto0 b hb)

private lemma connected_insert_of_mem_frontier {S : Shape} (hS : Connected S)
    {q : Cell} (hq : q ∈ frontier S) : Connected (insert q S) := by
  obtain ⟨_, p₀, hp₀, hqp₀⟩ := (mem_frontier_iff S q).mp hq
  have hsub : S ⊆ insert q S := Finset.subset_insert q S
  have hstep : PathIn (insert q S) q p₀ :=
    Relation.ReflTransGen.single ⟨Finset.mem_insert_self q S, hsub hp₀, neighbors_symm hqp₀⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | haS <;> rcases Finset.mem_insert.mp hb with rfl | hbS
  · exact Relation.ReflTransGen.refl
  · exact hstep.trans (pathIn_mono hsub (hS p₀ hp₀ b hbS))
  · exact (pathIn_mono hsub (hS a haS p₀ hp₀)).trans (pathIn_symm hstep)
  · exact pathIn_mono hsub (hS a haS b hbS)

private lemma exists_frontier_mem_of_ssubset {S A : Shape} (hSne : S.Nonempty) (hSA : S ⊂ A)
    (hA : Connected A) : ∃ q ∈ frontier S, q ∈ A := by
  obtain ⟨s, hs⟩ := hSne
  obtain ⟨r, hrA, hrS⟩ := Finset.exists_of_ssubset hSA
  have hpath : PathIn A s r := hA s (hSA.subset hs) r hrA
  have aux : ∀ {x y : Cell}, PathIn A x y → x ∈ S → y ∉ S → ∃ q ∈ frontier S, q ∈ A := by
    intro x y hp
    induction hp with
    | refl => intro hx hnx; exact (hnx hx).elim
    | @tail b c _ hbc ih =>
      intro hx hnc
      by_cases hbS : b ∈ S
      · exact ⟨c, (mem_frontier_iff S c).mpr ⟨hnc, b, hbS, hbc.2.2⟩, hbc.2.1⟩
      · exact ih hx hbS
  exact aux hpath hs hrS

private lemma mem_grow_iff {S A : Shape} (hSne : S.Nonempty) (hS : Connected S) (k : ℕ) :
    A ∈ grow k S ↔ S ⊆ A ∧ A.card = S.card + k ∧ Connected A := by
  induction k generalizing S with
  | zero =>
    simp only [grow, Finset.mem_singleton, add_zero]
    constructor
    · rintro rfl; exact ⟨Finset.Subset.rfl, rfl, hS⟩
    · rintro ⟨hsub, hcard, _⟩
      exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
  | succ k ih =>
    simp only [grow, Finset.mem_biUnion]
    constructor
    · rintro ⟨q, hq, hAk⟩
      have hSne' : (insert q S).Nonempty := ⟨q, Finset.mem_insert_self q S⟩
      have hS' : Connected (insert q S) := connected_insert_of_mem_frontier hS hq
      obtain ⟨hsub, hcard, hconn⟩ := (ih hSne' hS').mp hAk
      have hqS : q ∉ S := ((mem_frontier_iff S q).mp hq).1
      refine ⟨(Finset.subset_insert q S).trans hsub, ?_, hconn⟩
      rw [hcard, Finset.card_insert_of_notMem hqS]
      omega
    · rintro ⟨hsub, hcard, hconn⟩
      have hssub : S ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
        intro heq; rw [heq] at hcard; omega⟩
      obtain ⟨q, hq, hqA⟩ := exists_frontier_mem_of_ssubset hSne hssub hconn
      have hqS : q ∉ S := ((mem_frontier_iff S q).mp hq).1
      refine ⟨q, hq, (ih ⟨q, Finset.mem_insert_self q S⟩ (connected_insert_of_mem_frontier hS hq)).mpr ?_⟩
      refine ⟨Finset.insert_subset hqA hsub, ?_, hconn⟩
      rw [Finset.card_insert_of_notMem hqS]
      omega

private lemma mem_fixed_iff (k : ℕ) (A : Shape) :
    A ∈ fixed k ↔ A.card = k + 1 ∧ Connected A ∧ Canonical A := by
  unfold fixed rooted
  simp only [Finset.mem_filter]
  rw [mem_grow_iff ⟨(0 : Cell), Finset.mem_singleton_self _⟩ (connected_singleton _)]
  constructor
  · rintro ⟨⟨_, hcard, hconn⟩, hcan⟩
    exact ⟨by simpa [add_comm] using hcard, hconn, hcan⟩
  · rintro ⟨hcard, hconn, hcan⟩
    refine ⟨⟨Finset.singleton_subset_iff.mpr hcan.1, by simpa [add_comm] using hcard, hconn⟩, hcan⟩

private lemma square_card : square.card = 4 := by decide

private lemma mem_grow_square_iff (k : ℕ) (A : Shape) :
    A ∈ grow k square ↔ square ⊆ A ∧ A.card = k + 4 ∧ Connected A := by
  rw [mem_grow_iff ⟨(0, 0), by decide⟩ connected_square, square_card]
  constructor
  · rintro ⟨hsub, hcard, hconn⟩; exact ⟨hsub, by omega, hconn⟩
  · rintro ⟨hsub, hcard, hconn⟩; exact ⟨hsub, by omega, hconn⟩

/-! ### Part 2: Shifts, unbounded complements, and intrinsic `holeFree` characterization -/

private lemma shift_card (d : Cell) (A : Shape) : (shift d A).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact add_right_cancel h

private lemma mem_shift_iff (d : Cell) (A : Shape) (p : Cell) :
    p ∈ shift d A ↔ p - d ∈ A := by
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨p - d, h, sub_add_cancel p d⟩

private lemma shift_shift (d₁ d₂ : Cell) (A : Shape) :
    shift d₁ (shift d₂ A) = shift (d₁ + d₂) A := by
  ext p
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, by ext <;> dsimp <;> omega⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r + d₂, ⟨r, hr, rfl⟩, by ext <;> dsimp <;> omega⟩

private lemma shift_zero (A : Shape) : shift 0 A = A := by
  ext p; simp [shift]

private lemma shift_subset_iff (d : Cell) (S A : Shape) :
    shift d S ⊆ A ↔ S ⊆ shift (-d) A := by
  constructor
  · intro h x hx
    rw [mem_shift_iff, sub_neg_eq_add]
    exact h (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := h hx
    rw [mem_shift_iff, sub_neg_eq_add] at this
    exact this

private lemma connected_shift (d : Cell) {A : Shape} (hA : Connected A) :
    Connected (shift d A) := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have hxy : PathIn A x y := hA x hx y hy
  clear ha hb hx hy
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    refine ih.tail ⟨Finset.mem_image.mpr ⟨u, huv.1, rfl⟩,
      Finset.mem_image.mpr ⟨v, huv.2.1, rfl⟩, ?_⟩
    exact (mem_neighbors_shift d u v).mpr huv.2.2

private lemma anchors_shift (d : Cell) (P A : Shape) :
    anchors P (shift d A) = shift d (anchors P A) := by
  ext q
  simp only [anchors, Finset.mem_filter, mem_shift_iff]
  constructor
  · rintro ⟨hq, hsub⟩
    refine ⟨hq, ?_⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have : p + q ∈ shift d A := hsub (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [mem_shift_iff] at this
    have heq : p + (q - d) = p + q - d := by ext <;> dsimp <;> omega
    rw [heq]
    exact this
  · rintro ⟨hq, hsub⟩
    refine ⟨hq, ?_⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_shift_iff]
    have : p + (q - d) ∈ A := hsub (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have heq : p + q - d = p + (q - d) := by ext <;> dsimp <;> omega
    rw [heq]
    exact this

private def PathAvoid (A : Shape) (p q : Cell) : Prop :=
  Relation.ReflTransGen (fun x y => x ∉ A ∧ y ∉ A ∧ y ∈ neighbors x) p q

private def UnboundedComp (A : Shape) (p : Cell) : Prop :=
  ∀ R : ℕ, ∃ q : Cell, R < q.1.natAbs + q.2.natAbs ∧ PathAvoid A p q

private lemma pathAvoid_shift (d : Cell) (A : Shape) {p q : Cell} (h : PathAvoid A p q) :
    PathAvoid (shift d A) (p + d) (q + d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    refine ih.tail ⟨?_, ?_, (mem_neighbors_shift d u v).mpr huv.2.2⟩
    · rw [mem_shift_iff]; simpa using huv.1
    · rw [mem_shift_iff]; simpa using huv.2.1

private lemma unboundedComp_shift (d : Cell) (A : Shape) (p : Cell) :
    UnboundedComp (shift d A) (p + d) ↔ UnboundedComp A p := by
  constructor
  · intro h R
    obtain ⟨q, hq, hpath⟩ := h (R + d.1.natAbs + d.2.natAbs)
    have hp' := pathAvoid_shift (-d) (shift d A) hpath
    rw [shift_shift, neg_add_cancel, shift_zero] at hp'
    have heq1 : p + d + -d = p := by ext <;> dsimp <;> omega
    rw [heq1] at hp'
    refine ⟨q + -d, ?_, hp'⟩
    change R < (q.1 + -d.1).natAbs + (q.2 + -d.2).natAbs
    omega
  · intro h R
    obtain ⟨q, hq, hpath⟩ := h (R + d.1.natAbs + d.2.natAbs)
    refine ⟨q + d, ?_, pathAvoid_shift d A hpath⟩
    change R < (q.1 + d.1).natAbs + (q.2 + d.2).natAbs
    omega

private lemma mem_axisRange_iff (r : ℕ) (x : ℤ) :
    x ∈ axisRange r ↔ -(r : ℤ) ≤ x ∧ x ≤ (r : ℤ) := by
  simp only [axisRange, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩
    refine ⟨(x + r).toNat, ?_, ?_⟩ <;> omega

private lemma mem_box_iff (A : Shape) (p : Cell) :
    p ∈ box A ↔ p.1.natAbs ≤ radius A ∧ p.2.natAbs ≤ radius A := by
  unfold OMA.S_mo_244593.box
  simp only [Finset.mem_product, mem_axisRange_iff]
  omega

private lemma subset_box (A : Shape) : A ⊆ box A := by
  intro p hp
  rw [mem_box_iff]
  have hle : p.1.natAbs + p.2.natAbs ≤ radius A :=
    Finset.le_sup (f := fun q : Cell => q.1.natAbs + q.2.natAbs) hp
  omega

private lemma unboundedComp_of_not_mem_box {A : Shape} {p : Cell} (hp : p ∉ box A) :
    UnboundedComp A p := by
  rw [mem_box_iff] at hp
  have hgt : radius A < p.1.natAbs ∨ radius A < p.2.natAbs := by omega
  have hray : ∀ (dir : Cell), (dir = (1, 0) ∨ dir = (-1, 0) ∨ dir = (0, 1) ∨ dir = (0, -1)) →
      (∀ n : ℕ, (p.1 + (n : ℤ) * dir.1, p.2 + (n : ℤ) * dir.2) ∉ box A) →
      (∀ n : ℕ, PathAvoid A p (p.1 + (n : ℤ) * dir.1, p.2 + (n : ℤ) * dir.2)) := by
    intro dir hdir hout n
    induction n with
    | zero =>
      have : (p.1 + (0 : ℕ) * dir.1, p.2 + (0 : ℕ) * dir.2) = p := by ext <;> dsimp <;> omega
      rw [this]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ⟨fun h => hout n (subset_box A h), fun h => hout (n + 1) (subset_box A h), ?_⟩
      rw [mem_neighbors_iff]
      rcases hdir with rfl | rfl | rfl | rfl
      · left; ext <;> dsimp <;> omega
      · right; left; ext <;> dsimp <;> omega
      · right; right; left; ext <;> dsimp <;> omega
      · right; right; right; ext <;> dsimp <;> omega
  intro R
  rcases hgt with hx | hy
  · by_cases hpos : 0 ≤ p.1
    · refine ⟨(p.1 + ((R + 1 : ℕ) : ℤ) * 1, p.2 + ((R + 1 : ℕ) : ℤ) * 0), by dsimp; omega,
        hray (1, 0) (Or.inl rfl) (fun n => by rw [mem_box_iff]; dsimp; omega) (R + 1)⟩
    · refine ⟨(p.1 + ((R + 1 : ℕ) : ℤ) * (-1), p.2 + ((R + 1 : ℕ) : ℤ) * 0), by dsimp; omega,
        hray (-1, 0) (Or.inr (Or.inl rfl)) (fun n => by rw [mem_box_iff]; dsimp; omega) (R + 1)⟩
  · by_cases hpos : 0 ≤ p.2
    · refine ⟨(p.1 + ((R + 1 : ℕ) : ℤ) * 0, p.2 + ((R + 1 : ℕ) : ℤ) * 1), by dsimp; omega,
        hray (0, 1) (Or.inr (Or.inr (Or.inl rfl))) (fun n => by rw [mem_box_iff]; dsimp; omega) (R + 1)⟩
    · refine ⟨(p.1 + ((R + 1 : ℕ) : ℤ) * 0, p.2 + ((R + 1 : ℕ) : ℤ) * (-1)), by dsimp; omega,
        hray (0, -1) (Or.inr (Or.inr (Or.inr rfl))) (fun n => by rw [mem_box_iff]; dsimp; omega) (R + 1)⟩

private lemma interior_subset_and_fix (A T : Shape) :
    OMA.S_mo_244593.interior A T ⊆ T ∧ peel A (OMA.S_mo_244593.interior A T) = OMA.S_mo_244593.interior A T := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h m ih =>
    rw [OMA.S_mo_244593.interior.eq_1]
    split_ifs with hfix
    · exact ⟨Finset.Subset.rfl, hfix⟩
    · have hlt : (peel A T).card < m := by
        rw [← hcard]
        exact Finset.card_lt_card ((Finset.filter_subset _ _).ssubset_of_ne hfix)
      obtain ⟨hsub, hpf⟩ := ih (peel A T).card hlt (peel A T) rfl
      exact ⟨hsub.trans (Finset.filter_subset _ _), hpf⟩

private lemma subset_interior_of_bounded (A T : Shape)
    (hB : ∀ p ∈ box A \ A, ¬ UnboundedComp A p → p ∈ T) :
    ∀ p ∈ box A \ A, ¬ UnboundedComp A p → p ∈ OMA.S_mo_244593.interior A T := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h m ih =>
    rw [OMA.S_mo_244593.interior.eq_1]
    split_ifs with hfix
    · exact hB
    · have hlt : (peel A T).card < m := by
        rw [← hcard]
        exact Finset.card_lt_card ((Finset.filter_subset _ _).ssubset_of_ne hfix)
      apply ih (peel A T).card hlt (peel A T) _ rfl
      intro p hp hnb
      rw [peel, Finset.mem_filter]
      refine ⟨hB p hp hnb, ?_⟩
      intro q hq
      rw [Finset.mem_union]
      by_cases hqA : q ∈ A
      · exact Or.inr hqA
      · left
        have hq_nb : ¬ UnboundedComp A q := by
          intro hqu
          apply hnb
          intro R
          obtain ⟨r, hr, hpath⟩ := hqu R
          exact ⟨r, hr, Relation.ReflTransGen.head ⟨(Finset.mem_sdiff.mp hp).2, hqA, hq⟩ hpath⟩
        have hq_box : q ∈ box A := by
          by_contra hnout
          exact hq_nb (unboundedComp_of_not_mem_box hnout)
        exact hB q (Finset.mem_sdiff.mpr ⟨hq_box, hqA⟩) hq_nb

private lemma mem_interior_iff (A : Shape) (p : Cell) :
    p ∈ interior A (box A \ A) ↔ p ∈ box A \ A ∧ ¬ UnboundedComp A p := by
  constructor
  · intro hp
    obtain ⟨hsub, hfix⟩ := interior_subset_and_fix A (box A \ A)
    refine ⟨hsub hp, ?_⟩
    have hstay : ∀ {x y : Cell}, PathAvoid A x y → x ∈ interior A (box A \ A) →
        y ∈ interior A (box A \ A) := by
      intro x y hpath
      induction hpath with
      | refl => intro hx; exact hx
      | @tail u v _ huv ih =>
        intro hx
        have hu : u ∈ interior A (box A \ A) := ih hx
        have hpeel : u ∈ peel A (interior A (box A \ A)) := by rw [hfix]; exact hu
        have hnbr := (Finset.mem_filter.mp hpeel).2 huv.2.2
        rcases Finset.mem_union.mp hnbr with hv | hvA
        · exact hv
        · exact (huv.2.1 hvA).elim
    intro hub
    obtain ⟨q, hq_big, hpath⟩ := hub (2 * radius A)
    have hq_box : q ∈ box A := (Finset.mem_sdiff.mp (hsub (hstay hpath hp))).1
    rw [mem_box_iff] at hq_box
    omega
  · rintro ⟨hp, hnb⟩
    exact subset_interior_of_bounded A (box A \ A) (fun _ h _ => h) p hp hnb

private lemma holeFree_eq_true_iff (A : Shape) :
    holeFree A = true ↔ ∀ p : Cell, p ∉ A → UnboundedComp A p := by
  simp only [holeFree, beq_iff_eq, Finset.eq_empty_iff_forall_notMem, mem_interior_iff]
  constructor
  · intro h p hpA
    by_cases hpB : p ∈ box A
    · by_contra hnb
      exact h p ⟨Finset.mem_sdiff.mpr ⟨hpB, hpA⟩, hnb⟩
    · exact unboundedComp_of_not_mem_box hpB
  · intro h p ⟨hpBA, hnb⟩
    exact hnb (h p (Finset.mem_sdiff.mp hpBA).2)

private lemma holeFree_shift (d : Cell) (A : Shape) :
    holeFree (shift d A) = holeFree A := by
  apply Bool.eq_iff_iff.mpr
  simp only [holeFree_eq_true_iff]
  constructor
  · intro h p hpA
    have hp' : p + d ∉ shift d A := by rw [mem_shift_iff]; simpa using hpA
    exact (unboundedComp_shift d A p).mp (h (p + d) hp')
  · intro h q hqA
    have hq' : q - d ∉ A := by rwa [mem_shift_iff] at hqA
    have h1 := (unboundedComp_shift d A (q - d)).mpr (h (q - d) hq')
    simpa [sub_add_cancel] using h1

/-! ### Part 3: Clauses 1, 2, and 3 -/

private lemma clause1 (k : ℕ) (b : Bool) (hk : k < 3) : mean k b = 0 := by
  unfold mean
  have hzero : ∀ A ∈ sample k b, ((anchors square A).card : ℚ) = 0 := by
    intro A hA
    have hfix : A ∈ fixed k := (Finset.mem_filter.mp hA).1
    have hcard : A.card = k + 1 := ((mem_fixed_iff k A).mp hfix).1
    have hemp : anchors square A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hsub : shift p square ⊆ A := (Finset.mem_filter.mp hp).2
      have hle := Finset.card_le_card hsub
      rw [shift_card, square_card, hcard] at hle
      omega
    simp [hemp]
  rw [Finset.sum_eq_zero hzero, zero_div]

private lemma exists_lexMin {A : Shape} (hAne : A.Nonempty) :
    ∃ m ∈ A, ∀ p ∈ A, toLex m ≤ toLex p := by
  classical
  let S := A.image toLex
  have hSne : S.Nonempty := hAne.image toLex
  let mlex := S.min' hSne
  have hmS : mlex ∈ S := Finset.min'_mem S hSne
  obtain ⟨m, hmA, hm_eq⟩ := Finset.mem_image.mp hmS
  refine ⟨m, hmA, fun p hp => ?_⟩
  rw [hm_eq]
  exact Finset.min'_le S (toLex p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

private lemma canonical_lexMin_eq_zero {A : Shape} (hcan : Canonical A)
    {m : Cell} (hmA : m ∈ A) (hmin : ∀ p ∈ A, toLex m ≤ toLex p) : m = 0 := by
  have h1 : toLex (0 : Cell) ≤ toLex m := hcan.2 m hmA
  have h2 : toLex m ≤ toLex (0 : Cell) := hmin 0 hcan.1
  exact toLex.injective (le_antisymm h2 h1)

private lemma canonical_shift_neg_lexMin {A : Shape} {m : Cell} (hmA : m ∈ A)
    (hmin : ∀ p ∈ A, toLex m ≤ toLex p) : Canonical (shift (-m) A) := by
  refine ⟨?_, ?_⟩
  · rw [mem_shift_iff]; simpa using hmA
  · intro q hq
    rw [mem_shift_iff, sub_neg_eq_add] at hq
    have hle := hmin (q + m) hq
    rw [Prod.Lex.le_iff] at hle ⊢
    rcases hle with h1 | ⟨h1, h2⟩
    · left; change (0 : ℤ) < q.1; change m.1 < q.1 + m.1 at h1; omega
    · right; constructor
      · change (0 : ℤ) = q.1; change m.1 = q.1 + m.1 at h1; omega
      · change (0 : ℤ) ≤ q.2; change m.2 ≤ q.2 + m.2 at h2; omega

private lemma clause3 (k t : ℕ) (b : Bool) :
    frequency (k + 3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card = t)).card := by
  classical
  let F : Finset Shape :=
    (fixed (k + 3)).filter (fun A => (anchors square A).card = t ∧ (!b || holeFree A) = true)
  let G : Finset Shape :=
    (squareSeed k b).filter (fun A => (anchors square A).card = t)
  have hfreq : frequency (k + 3) t b = F.card := rfl
  rw [hfreq]
  have hsig : (F.sigma (fun A => anchors square A)).card = F.card * t := by
    rw [Finset.card_sigma]
    have hconst : ∀ A ∈ F, (anchors square A).card = t := fun A hA =>
      (Finset.mem_filter.mp hA).2.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [← hsig]
  refine Finset.card_bij (fun (ap : Σ _ : Shape, Cell) _ => shift (-ap.2) ap.1) ?_ ?_ ?_
  · rintro ⟨A, p⟩ hap
    simp only [Finset.mem_sigma, F, Finset.mem_filter] at hap
    obtain ⟨⟨hAfix, hcardt, hhf⟩, hp⟩ := hap
    obtain ⟨hAcard, hAconn, _⟩ := (mem_fixed_iff (k + 3) A).mp hAfix
    have hp_sub : shift p square ⊆ A := (Finset.mem_filter.mp hp).2
    simp only [squareSeed, Finset.mem_filter]
    refine ⟨⟨(mem_grow_square_iff k _).mpr ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact (shift_subset_iff p square A).mp hp_sub
    · rw [shift_card, hAcard]
    · exact connected_shift (-p) hAconn
    · rw [holeFree_shift]; exact hhf
    · rw [anchors_shift, shift_card, hcardt]
  · rintro ⟨A₁, p₁⟩ h₁ ⟨A₂, p₂⟩ h₂ heq
    simp only [Finset.mem_sigma, F, Finset.mem_filter] at h₁ h₂
    have hcan₁ : Canonical A₁ := ((mem_fixed_iff (k + 3) A₁).mp h₁.1.1).2.2
    have hcan₂ : Canonical A₂ := ((mem_fixed_iff (k + 3) A₂).mp h₂.1.1).2.2
    have hmin_shift : ∀ (A : Shape) (p : Cell), Canonical A →
        -p ∈ shift (-p) A ∧ ∀ q ∈ shift (-p) A, toLex (-p) ≤ toLex q := by
      intro A p hcan
      refine ⟨by rw [mem_shift_iff]; simpa using hcan.1, fun q hq => ?_⟩
      rw [mem_shift_iff, sub_neg_eq_add] at hq
      have hle := hcan.2 (q + p) hq
      rw [Prod.Lex.le_iff] at hle ⊢
      rcases hle with h1 | ⟨h1, h2⟩
      · left; change -p.1 < q.1; change (0 : ℤ) < q.1 + p.1 at h1; omega
      · right; constructor
        · change -p.1 = q.1; change (0 : ℤ) = q.1 + p.1 at h1; omega
        · change -p.2 ≤ q.2; change (0 : ℤ) ≤ q.2 + p.2 at h2; omega
    have hm1 := hmin_shift A₁ p₁ hcan₁
    have hm2 := hmin_shift A₂ p₂ hcan₂
    have hp_eq : -p₁ = -p₂ := by
      have h12 : toLex (-p₁) ≤ toLex (-p₂) := hm1.2 (-p₂) (heq ▸ hm2.1)
      have h21 : toLex (-p₂) ≤ toLex (-p₁) := hm2.2 (-p₁) (heq.symm ▸ hm1.1)
      exact toLex.injective (le_antisymm h12 h21)
    have hp : p₁ = p₂ := neg_injective hp_eq
    subst hp
    have hA : A₁ = A₂ := by
      have := congrArg (shift p₁) heq
      simpa [shift_shift, shift_zero] using this
    subst hA
    rfl
  · intro B hB
    simp only [squareSeed, Finset.mem_filter] at hB
    obtain ⟨⟨hBg, hBhf⟩, hBt⟩ := hB
    obtain ⟨hsqB, hBcard, hBconn⟩ := (mem_grow_square_iff k B).mp hBg
    have hBne : B.Nonempty := ⟨(0, 0), hsqB (by decide)⟩
    obtain ⟨m, hmB, hm_min⟩ := exists_lexMin hBne
    let A := shift (-m) B
    have hAcan : Canonical A := canonical_shift_neg_lexMin hmB hm_min
    have hAfix : A ∈ fixed (k + 3) := (mem_fixed_iff (k + 3) A).mpr
      ⟨by rw [shift_card, hBcard], connected_shift (-m) hBconn, hAcan⟩
    have hm_anc : -m ∈ anchors square A := by
      rw [anchors, Finset.mem_filter]
      refine ⟨by rw [mem_shift_iff]; simpa using hsqB (by decide), ?_⟩
      rw [shift_subset_iff, neg_neg]
      have : shift m A = B := by simp [A, shift_shift, shift_zero]
      rw [this]
      exact hsqB
    refine ⟨⟨A, -m⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, F, Finset.mem_filter]
      refine ⟨⟨hAfix, ?_, ?_⟩, hm_anc⟩
      · rw [anchors_shift, shift_card, hBt]
      · rw [holeFree_shift]; exact hBhf
    · simp [A, shift_shift, shift_zero]

private lemma clause2 (k : ℕ) (b : Bool) :
    mean (k + 3) b = (squareSeed k b).card / ((sample (k + 3) b).card : ℚ) := by
  classical
  unfold mean
  congr 1
  have hsum_nat :
      ∑ A ∈ sample (k + 3) b, (anchors square A).card = (squareSeed k b).card := by
    have hmaps1 : ∀ A ∈ sample (k + 3) b, (anchors square A).card ∈ Finset.range (k + 5) := by
      intro A hA
      have hfix : A ∈ fixed (k + 3) := (Finset.mem_filter.mp hA).1
      have hcard : A.card = k + 4 := ((mem_fixed_iff (k + 3) A).mp hfix).1
      have hle : (anchors square A).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.mem_range]; omega
    have hmaps2 : ∀ B ∈ squareSeed k b, (anchors square B).card ∈ Finset.range (k + 5) := by
      intro B hB
      have hgrow : B ∈ grow k square := (Finset.mem_filter.mp hB).1
      have hcard : B.card = k + 4 := ((mem_grow_square_iff k B).mp hgrow).2.1
      have hle : (anchors square B).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.mem_range]; omega
    calc ∑ A ∈ sample (k + 3) b, (anchors square A).card
        = ∑ t ∈ Finset.range (k + 5),
            ∑ A ∈ (sample (k + 3) b).filter (fun A => (anchors square A).card = t),
              (anchors square A).card :=
          (Finset.sum_fiberwise_of_maps_to hmaps1 _).symm
      _ = ∑ t ∈ Finset.range (k + 5), frequency (k + 3) t b * t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hfilt : (sample (k + 3) b).filter (fun A => (anchors square A).card = t) =
              (fixed (k + 3)).filter
                (fun A => (anchors square A).card = t ∧ (!b || holeFree A) = true) := by
            ext A; simp only [sample, Finset.mem_filter]; tauto
          rw [hfilt]
          have hconst : ∀ A ∈ (fixed (k + 3)).filter
              (fun A => (anchors square A).card = t ∧ (!b || holeFree A) = true),
              (anchors square A).card = t := fun A hA => (Finset.mem_filter.mp hA).2.1
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          rfl
      _ = ∑ t ∈ Finset.range (k + 5),
            ((squareSeed k b).filter (fun B => (anchors square B).card = t)).card := by
          refine Finset.sum_congr rfl fun t _ => clause3 k t b
      _ = (squareSeed k b).card := by
          simpa using Finset.sum_card_fiberwise_eq_card_filter (squareSeed k b) (Finset.range (k + 5))
            (fun B => (anchors square B).card) |>.trans (by
              rw [Finset.filter_true_of_mem hmaps2])
  exact_mod_cast hsum_nat

/-! ### Part 4: Clause 4 necessity (boundary-slice induction) -/

private lemma mem_anchors_square_iff (A : Shape) (p : Cell) :
    p ∈ anchors square A ↔
      p ∈ A ∧ (p.1 + 1, p.2) ∈ A ∧ (p.1, p.2 + 1) ∈ A ∧ (p.1 + 1, p.2 + 1) ∈ A := by
  rw [anchors, Finset.mem_filter]
  simp only [Finset.subset_iff, shift, Finset.mem_image, square,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hsub⟩
    refine ⟨hp, ?_, ?_, ?_⟩
    · exact hsub ⟨(1, 0), Or.inr (Or.inl rfl), by ext <;> dsimp <;> omega⟩
    · exact hsub ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), by ext <;> dsimp <;> omega⟩
    · exact hsub ⟨(1, 1), Or.inl rfl, by ext <;> dsimp <;> omega⟩
  · rintro ⟨h00, h10, h01, h11⟩
    refine ⟨h00, ?_⟩
    rintro x ⟨d, hd, rfl⟩
    rcases hd with rfl | rfl | rfl | rfl
    · convert h11 using 1; ext <;> dsimp <;> omega
    · convert h10 using 1; ext <;> dsimp <;> omega
    · convert h01 using 1; ext <;> dsimp <;> omega
    · convert h00 using 1; ext <;> dsimp <;> omega

private lemma anchors_card_lt {A : Shape} (hAne : A.Nonempty) :
    (anchors square A).card < A.card := by
  let xmax := (A.image Prod.fst).max' (hAne.image Prod.fst)
  obtain ⟨p, hpA, hpx⟩ := Finset.mem_image.mp (Finset.max'_mem (A.image Prod.fst) (hAne.image Prod.fst))
  have hp_not : p ∉ anchors square A := by
    intro hp
    have h10 := ((mem_anchors_square_iff A p).mp hp).2.1
    have hle : p.1 + 1 ≤ xmax :=
      Finset.le_max' (A.image Prod.fst) (p.1 + 1) (Finset.mem_image.mpr ⟨(p.1 + 1, p.2), h10, rfl⟩)
    omega
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq => hp_not (heq.symm ▸ hpA)⟩)

private lemma four_mul_card_le_sq (A : Shape) :
    4 * A.card ≤ (A.card + 1 - (anchors square A).card) ^ 2 := by
  classical
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | h N ih =>
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp at hn; subst hn; simp [anchors]
    · let T := anchors square A
      let t := T.card
      let s := N + 1 - t
      have ht_lt : t < N := by rw [← hn]; exact anchors_card_lt hAne
      let xmax := (A.image Prod.fst).max' (hAne.image Prod.fst)
      let ymax := (A.image Prod.snd).max' (hAne.image Prod.snd)
      let C := A.filter (fun p => p.1 = xmax)
      let R := A.filter (fun p => p.2 = ymax)
      have hCne : C.Nonempty := by
        obtain ⟨p, hpA, hpx⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hAne.image Prod.fst))
        exact ⟨p, Finset.mem_filter.mpr ⟨hpA, hpx⟩⟩
      have hRne : R.Nonempty := by
        obtain ⟨p, hpA, hpy⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hAne.image Prod.snd))
        exact ⟨p, Finset.mem_filter.mpr ⟨hpA, hpy⟩⟩
      have hC_sub : C ⊆ A \ T := by
        intro p hp
        obtain ⟨hpA, hpx⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_sdiff.mpr ⟨hpA, fun hpT => ?_⟩
        have h10 := ((mem_anchors_square_iff A p).mp hpT).2.1
        have hle := Finset.le_max' (A.image Prod.fst) (p.1 + 1)
          (Finset.mem_image.mpr ⟨(p.1 + 1, p.2), h10, rfl⟩)
        omega
      have hR_sub : R ⊆ A \ T := by
        intro p hp
        obtain ⟨hpA, hpy⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_sdiff.mpr ⟨hpA, fun hpT => ?_⟩
        have h01 := ((mem_anchors_square_iff A p).mp hpT).2.2.1
        have hle := Finset.le_max' (A.image Prod.snd) (p.2 + 1)
          (Finset.mem_image.mpr ⟨(p.1, p.2 + 1), h01, rfl⟩)
        omega
      have hCR_inter : (C ∩ R).card ≤ 1 := by
        have hsub : C ∩ R ⊆ {(xmax, ymax)} := by
          intro p hp
          obtain ⟨hpC, hpR⟩ := Finset.mem_inter.mp hp
          rw [Finset.mem_singleton]
          exact Prod.ext (Finset.mem_filter.mp hpC).2 (Finset.mem_filter.mp hpR).2
        exact (Finset.card_le_card hsub).trans (by simp)
      have hCR_sum : C.card + R.card ≤ s := by
        have hunion : (C ∪ R).card ≤ (A \ T).card :=
          Finset.card_le_card (Finset.union_subset hC_sub hR_sub)
        have hadd := Finset.card_union_add_card_inter C R
        have hsdiff : (A \ T).card = N - t := by
          have hTsub : T ⊆ A := Finset.filter_subset _ _
          rw [Finset.card_sdiff_of_subset hTsub, hn]
        omega
      have hstep_arith : ∀ (c N' t' : ℕ),
          1 ≤ c → c ≤ N → N' = N - c → t' ≤ t → t - t' ≤ c - 1 → 2 * c ≤ s →
          4 * N' ≤ (N' + 1 - t') ^ 2 → 4 * N ≤ s ^ 2 := by
        intro c N' t' hc1 hcN hN' ht' hdiff h2c hIH
        have hs' : N' + 1 - t' ≤ s - 1 := by omega
        have h4 : 4 * N' ≤ (s - 1) ^ 2 := le_trans hIH (Nat.pow_le_pow_left hs' 2)
        have h1 : 4 * N = 4 * N' + 4 * c := by omega
        rw [h1]
        have hs1 : 1 ≤ s := by omega
        by_cases heq : 2 * c = s
        · have hodd : (s - 1) ^ 2 % 4 = 1 := by
            obtain ⟨q, hq⟩ : ∃ q, s = 2 * q := ⟨s / 2, by omega⟩
            have hq1 : 1 ≤ q := by omega
            have hsq : (s - 1) ^ 2 = 4 * ((q - 1) * q) + 1 := by
              zify [hq1, hs1] at hq ⊢; nlinarith
            omega
          have h4' : 4 * N' + 1 ≤ (s - 1) ^ 2 := by omega
          zify [hs1] at h4' heq ⊢
          nlinarith
        · have hle : 2 * c + 1 ≤ s := by omega
          zify [hs1] at h4 hle ⊢
          nlinarith
      by_cases hCsmall : 2 * C.card ≤ s
      · let A' := A \ C
        let T' := anchors square A'
        have hCA : C ⊆ A := Finset.filter_subset _ _
        have hA'card : A'.card = N - C.card := by rw [Finset.card_sdiff_of_subset hCA, hn]
        have hC1 : 1 ≤ C.card := Finset.card_pos.mpr hCne
        have hCN : C.card ≤ N := by rw [← hn]; exact Finset.card_le_card hCA
        have hA'lt : A'.card < N := by omega
        have hT'sub : T' ⊆ T := by
          intro p hp
          rw [mem_anchors_square_iff] at hp ⊢
          have hsub' : A' ⊆ A := Finset.sdiff_subset
          exact ⟨hsub' hp.1, hsub' hp.2.1, hsub' hp.2.2.1, hsub' hp.2.2.2⟩
        have hTdiff : (T \ T').card ≤ C.card - 1 := by
          let yCmax := (C.image Prod.snd).max' (hCne.image Prod.snd)
          have htop : (xmax, yCmax) ∈ C := by
            obtain ⟨p, hpC, hpy⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hCne.image Prod.snd))
            have hpx : p.1 = xmax := (Finset.mem_filter.mp hpC).2
            have : p = (xmax, yCmax) := Prod.ext hpx hpy
            rwa [← this]
          have hsub_inj : (T \ T').image (fun p => (p.1 + 1, p.2)) ⊆ C.erase (xmax, yCmax) := by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            obtain ⟨hpT, hpnotT'⟩ := Finset.mem_sdiff.mp hp
            obtain ⟨h00, h10, h01, h11⟩ := (mem_anchors_square_iff A p).mp hpT
            have hpx_lt : p.1 < xmax := by
              have hle := Finset.le_max' (A.image Prod.fst) (p.1 + 1)
                (Finset.mem_image.mpr ⟨(p.1 + 1, p.2), h10, rfl⟩)
              omega
            have hp_notC : p ∉ C := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h01_notC : (p.1, p.2 + 1) ∉ C := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h10_inC : (p.1 + 1, p.2) ∈ C := by
              by_contra hnot
              have h11_notC : (p.1 + 1, p.2 + 1) ∉ C := fun h => by
                have hx := (Finset.mem_filter.mp h).2
                exact hnot (Finset.mem_filter.mpr ⟨h10, hx⟩)
              apply hpnotT'
              rw [mem_anchors_square_iff]
              exact ⟨Finset.mem_sdiff.mpr ⟨h00, hp_notC⟩,
                     Finset.mem_sdiff.mpr ⟨h10, hnot⟩,
                     Finset.mem_sdiff.mpr ⟨h01, h01_notC⟩,
                     Finset.mem_sdiff.mpr ⟨h11, h11_notC⟩⟩
            have h11_inC : (p.1 + 1, p.2 + 1) ∈ C :=
              Finset.mem_filter.mpr ⟨h11, (Finset.mem_filter.mp h10_inC).2⟩
            have hy_le : p.2 + 1 ≤ yCmax :=
              Finset.le_max' (C.image Prod.snd) (p.2 + 1)
                (Finset.mem_image.mpr ⟨(p.1 + 1, p.2 + 1), h11_inC, rfl⟩)
            refine Finset.mem_erase.mpr ⟨?_, h10_inC⟩
            intro heq
            have : p.2 = yCmax := congrArg Prod.snd heq
            omega
          have hinj : Function.Injective (fun p : Cell => (p.1 + 1, p.2)) := by
            intro a b hab
            simp only [Prod.mk.injEq] at hab
            exact Prod.ext (by omega) hab.2
          calc (T \ T').card = ((T \ T').image (fun p => (p.1 + 1, p.2))).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (C.erase (xmax, yCmax)).card := Finset.card_le_card hsub_inj
            _ = C.card - 1 := Finset.card_erase_of_mem htop
        rw [Finset.card_sdiff_of_subset hT'sub] at hTdiff
        exact hstep_arith C.card A'.card T'.card hC1 hCN hA'card (Finset.card_le_card hT'sub)
          hTdiff hCsmall (ih A'.card hA'lt A' rfl)
      · have hRsmall : 2 * R.card ≤ s := by omega
        let A' := A \ R
        let T' := anchors square A'
        have hRA : R ⊆ A := Finset.filter_subset _ _
        have hA'card : A'.card = N - R.card := by rw [Finset.card_sdiff_of_subset hRA, hn]
        have hR1 : 1 ≤ R.card := Finset.card_pos.mpr hRne
        have hRN : R.card ≤ N := by rw [← hn]; exact Finset.card_le_card hRA
        have hA'lt : A'.card < N := by omega
        have hT'sub : T' ⊆ T := by
          intro p hp
          rw [mem_anchors_square_iff] at hp ⊢
          have hsub' : A' ⊆ A := Finset.sdiff_subset
          exact ⟨hsub' hp.1, hsub' hp.2.1, hsub' hp.2.2.1, hsub' hp.2.2.2⟩
        have hTdiff : (T \ T').card ≤ R.card - 1 := by
          let xRmax := (R.image Prod.fst).max' (hRne.image Prod.fst)
          have hright : (xRmax, ymax) ∈ R := by
            obtain ⟨p, hpR, hpx⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hRne.image Prod.fst))
            have hpy : p.2 = ymax := (Finset.mem_filter.mp hpR).2
            have : p = (xRmax, ymax) := Prod.ext hpx hpy
            rwa [← this]
          have hsub_inj : (T \ T').image (fun p => (p.1, p.2 + 1)) ⊆ R.erase (xRmax, ymax) := by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            obtain ⟨hpT, hpnotT'⟩ := Finset.mem_sdiff.mp hp
            obtain ⟨h00, h10, h01, h11⟩ := (mem_anchors_square_iff A p).mp hpT
            have hpy_lt : p.2 < ymax := by
              have hle := Finset.le_max' (A.image Prod.snd) (p.2 + 1)
                (Finset.mem_image.mpr ⟨(p.1, p.2 + 1), h01, rfl⟩)
              omega
            have hp_notR : p ∉ R := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h10_notR : (p.1 + 1, p.2) ∉ R := fun h => by have := (Finset.mem_filter.mp h).2; omega
            have h01_inR : (p.1, p.2 + 1) ∈ R := by
              by_contra hnot
              have h11_notR : (p.1 + 1, p.2 + 1) ∉ R := fun h => by
                have hy := (Finset.mem_filter.mp h).2
                exact hnot (Finset.mem_filter.mpr ⟨h01, hy⟩)
              apply hpnotT'
              rw [mem_anchors_square_iff]
              exact ⟨Finset.mem_sdiff.mpr ⟨h00, hp_notR⟩,
                     Finset.mem_sdiff.mpr ⟨h10, h10_notR⟩,
                     Finset.mem_sdiff.mpr ⟨h01, hnot⟩,
                     Finset.mem_sdiff.mpr ⟨h11, h11_notR⟩⟩
            have h11_inR : (p.1 + 1, p.2 + 1) ∈ R :=
              Finset.mem_filter.mpr ⟨h11, (Finset.mem_filter.mp h01_inR).2⟩
            have hx_le : p.1 + 1 ≤ xRmax :=
              Finset.le_max' (R.image Prod.fst) (p.1 + 1)
                (Finset.mem_image.mpr ⟨(p.1 + 1, p.2 + 1), h11_inR, rfl⟩)
            refine Finset.mem_erase.mpr ⟨?_, h01_inR⟩
            intro heq
            have : p.1 = xRmax := congrArg Prod.fst heq
            omega
          have hinj : Function.Injective (fun p : Cell => (p.1, p.2 + 1)) := by
            intro a b hab
            simp only [Prod.mk.injEq] at hab
            exact Prod.ext hab.1 (by omega)
          calc (T \ T').card = ((T \ T').image (fun p => (p.1, p.2 + 1))).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (R.erase (xRmax, ymax)).card := Finset.card_le_card hsub_inj
            _ = R.card - 1 := Finset.card_erase_of_mem hright
        rw [Finset.card_sdiff_of_subset hT'sub] at hTdiff
        exact hstep_arith R.card A'.card T'.card hR1 hRN hA'card (Finset.card_le_card hT'sub)
          hTdiff hRsmall (ih A'.card hA'lt A' rfl)

/-! ### Part 5: Clause 4 sufficiency via Ferrers diagrams -/

private def ferrers (L : ℕ) (h : ℕ → ℕ) : Shape :=
  (Finset.range L).biUnion (fun x : ℕ => (Finset.range (h x)).image (fun y : ℕ => ((x : ℤ), (y : ℤ))))

private lemma mem_ferrers_iff (L : ℕ) (h : ℕ → ℕ) (p : Cell) :
    p ∈ ferrers L h ↔
      ∃ x y : ℕ, x < L ∧ y < h x ∧ p = ((x : ℤ), (y : ℤ)) := by
  unfold ferrers
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, hx, hy, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩

private lemma ferrers_card (L : ℕ) (h : ℕ → ℕ) :
    (ferrers L h).card = ∑ x ∈ Finset.range L, h x := by
  rw [ferrers, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    simp only [Prod.mk.injEq, Int.ofNat_inj] at hab
    exact hab.2
  · intro x _ y _ hxy
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpx hpy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hpx
    obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hpy
    simp only [Prod.mk.injEq, Int.ofNat_inj] at hab
    exact hxy hab.1.symm

private lemma ferrers_canonical {L : ℕ} {h : ℕ → ℕ} (hL : 1 ≤ L) (h0 : 1 ≤ h 0) :
    Canonical (ferrers L h) := by
  refine ⟨?_, ?_⟩
  · exact (mem_ferrers_iff L h 0).mpr ⟨0, 0, by omega, by omega, rfl⟩
  · intro p hp
    obtain ⟨x, y, _, _, rfl⟩ := (mem_ferrers_iff L h p).mp hp
    rw [Prod.Lex.le_iff]
    by_cases hx : x = 0
    · subst hx; right; exact ⟨rfl, Int.natCast_nonneg y⟩
    · left; change (0 : ℤ) < (x : ℤ); omega

private lemma ferrers_connected {L : ℕ} {h : ℕ → ℕ} (hpos : ∀ x < L, 1 ≤ h x) :
    Connected (ferrers L h) := by
  have hdown : ∀ (x y : ℕ), x < L → y < h x → PathIn (ferrers L h) ((x : ℤ), (y : ℤ)) ((x : ℤ), 0) := by
    intro x y hx hy
    induction y with
    | zero => exact Relation.ReflTransGen.refl
    | succ y ih =>
      refine Relation.ReflTransGen.head ⟨?_, ?_, ?_⟩ (ih (by omega))
      · exact (mem_ferrers_iff L h _).mpr ⟨x, y + 1, hx, hy, rfl⟩
      · exact (mem_ferrers_iff L h _).mpr ⟨x, y, hx, by omega, rfl⟩
      · rw [mem_neighbors_iff]; right; right; right; exact Prod.ext rfl (by dsimp; omega)
  have hleft : ∀ (x : ℕ), x < L → PathIn (ferrers L h) ((x : ℤ), 0) (0, 0) := by
    intro x hx
    induction x with
    | zero => exact Relation.ReflTransGen.refl
    | succ x ih =>
      refine Relation.ReflTransGen.head ⟨?_, ?_, ?_⟩ (ih (by omega))
      · exact (mem_ferrers_iff L h _).mpr ⟨x + 1, 0, hx, hpos (x + 1) hx, rfl⟩
      · exact (mem_ferrers_iff L h _).mpr ⟨x, 0, by omega, hpos x (by omega), rfl⟩
      · rw [mem_neighbors_iff]; right; left; exact Prod.ext (by dsimp; omega) rfl
  intro a ha b hb
  obtain ⟨xa, ya, hxa, hya, rfl⟩ := (mem_ferrers_iff L h a).mp ha
  obtain ⟨xb, yb, hxb, hyb, rfl⟩ := (mem_ferrers_iff L h b).mp hb
  exact ((hdown xa ya hxa hya).trans (hleft xa hxa)).trans
    (pathIn_symm ((hdown xb yb hxb hyb).trans (hleft xb hxb)))

private lemma ferrers_holeFree (L : ℕ) (h : ℕ → ℕ) :
    holeFree (ferrers L h) = true := by
  rw [holeFree_eq_true_iff]
  intro p hp
  have hray : ∀ (dir : Cell), (dir = (-1, 0) ∨ dir = (0, -1) ∨ dir = (0, 1)) →
      (∀ n : ℕ, (p.1 + (n : ℤ) * dir.1, p.2 + (n : ℤ) * dir.2) ∉ ferrers L h) →
      (∀ n : ℕ, PathAvoid (ferrers L h) p (p.1 + (n : ℤ) * dir.1, p.2 + (n : ℤ) * dir.2)) := by
    intro dir hdir hout n
    induction n with
    | zero =>
      have : (p.1 + (0 : ℕ) * dir.1, p.2 + (0 : ℕ) * dir.2) = p := by ext <;> dsimp <;> omega
      rw [this]; exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ⟨hout n, hout (n + 1), ?_⟩
      rw [mem_neighbors_iff]
      rcases hdir with rfl | rfl | rfl
      · right; left; ext <;> dsimp <;> omega
      · right; right; right; ext <;> dsimp <;> omega
      · right; right; left; ext <;> dsimp <;> omega
  intro R
  by_cases hx : p.1 < 0
  · refine ⟨(p.1 + ((R + 1 : ℕ) : ℤ) * (-1), p.2 + ((R + 1 : ℕ) : ℤ) * 0), by dsimp; omega,
      hray (-1, 0) (Or.inl rfl) (fun n hmem => ?_) (R + 1)⟩
    obtain ⟨x, _, _, _, heq⟩ := (mem_ferrers_iff L h _).mp hmem
    have : p.1 + (n : ℤ) * (-1) = (x : ℤ) := congrArg Prod.fst heq
    omega
  · by_cases hy : p.2 < 0
    · refine ⟨(p.1 + ((R + 1 : ℕ) : ℤ) * 0, p.2 + ((R + 1 : ℕ) : ℤ) * (-1)), by dsimp; omega,
        hray (0, -1) (Or.inr (Or.inl rfl)) (fun n hmem => ?_) (R + 1)⟩
      obtain ⟨_, y, _, _, heq⟩ := (mem_ferrers_iff L h _).mp hmem
      have : p.2 + (n : ℤ) * (-1) = (y : ℤ) := congrArg Prod.snd heq
      omega
    · refine ⟨(p.1 + ((R + 1 : ℕ) : ℤ) * 0, p.2 + ((R + 1 : ℕ) : ℤ) * 1), by dsimp; omega,
        hray (0, 1) (Or.inr (Or.inr rfl)) (fun n hmem => ?_) (R + 1)⟩
      obtain ⟨x, y, hxL, hyh, heq⟩ := (mem_ferrers_iff L h _).mp hmem
      have hx1 : p.1 = (x : ℤ) := by have := congrArg Prod.fst heq; dsimp at this; omega
      have hy1 : p.2 + (n : ℤ) = (y : ℤ) := by have := congrArg Prod.snd heq; dsimp at this; omega
      apply hp
      exact (mem_ferrers_iff L h p).mpr ⟨x, p.2.toNat, hxL, by omega, by ext <;> omega⟩

private lemma ferrers_anchors_card {L : ℕ} {h : ℕ → ℕ}
    (hanti : ∀ x, x + 1 < L → h (x + 1) ≤ h x) :
    (anchors square (ferrers L h)).card = ∑ x ∈ Finset.range (L - 1), (h (x + 1) - 1) := by
  have heq : anchors square (ferrers L h) = ferrers (L - 1) (fun x => h (x + 1) - 1) := by
    ext p
    rw [mem_anchors_square_iff]
    rw [mem_ferrers_iff (L - 1)]
    constructor
    · rintro ⟨h00, _, _, h11⟩
      obtain ⟨x, y, hxL, _, rfl⟩ := (mem_ferrers_iff L h p).mp h00
      obtain ⟨x', y', hx'L, hy'h, heq'⟩ := (mem_ferrers_iff L h _).mp h11
      have hx' : x' = x + 1 := by have := congrArg Prod.fst heq'; dsimp at this; omega
      have hy' : y' = y + 1 := by have := congrArg Prod.snd heq'; dsimp at this; omega
      subst hx'; subst hy'
      exact ⟨x, y, by omega, by omega, rfl⟩
    · rintro ⟨x, y, hxL, hyh, rfl⟩
      have hx1 : x + 1 < L := by omega
      have hle : h (x + 1) ≤ h x := hanti x hx1
      refine ⟨(mem_ferrers_iff L h _).mpr ⟨x, y, by omega, by omega, rfl⟩,
              (mem_ferrers_iff L h _).mpr ⟨x + 1, y, hx1, by omega, by ext <;> simp⟩,
              (mem_ferrers_iff L h _).mpr ⟨x, y + 1, by omega, by omega, by ext <;> simp⟩,
              (mem_ferrers_iff L h _).mpr ⟨x + 1, y + 1, hx1, by omega, by ext <;> simp⟩⟩
  rw [heq, ferrers_card]

private lemma exists_ferrers_of_bounds (k t : ℕ) (ht : t < k + 1)
    (hsq : 4 * (k + 1) ≤ (k + 2 - t) ^ 2) :
    ∃ (L : ℕ) (h : ℕ → ℕ),
      1 ≤ L ∧ (∀ x < L, 1 ≤ h x) ∧ (∀ x, x + 1 < L → h (x + 1) ≤ h x) ∧
      (∑ x ∈ Finset.range L, h x) = k + 1 ∧
      (∑ x ∈ Finset.range (L - 1), (h (x + 1) - 1)) = t := by
  let N := k + 1
  have hN_sq : 4 * N ≤ (N + 1 - t) ^ 2 := by simpa [N] using hsq
  have ht_le : t ≤ N + 1 := by omega
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨N, fun _ => 1, by omega, fun _ _ => le_rfl, fun _ _ => le_rfl, ?_, ?_⟩
    · simp [N]
    · simp
  · let q := Nat.sqrt t
    have hq1 : 1 ≤ q := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero ht0)
    have hq_lo : q * q ≤ t := Nat.sqrt_le t
    have hq_hi : t < (q + 1) * (q + 1) := Nat.lt_succ_sqrt t
    by_cases hcase1 : t = q * q
    · have hN_ge : (q + 1) * (q + 1) ≤ N := by
        by_contra hlt
        have h1 : N ≤ q * q + 2 * q := by nlinarith
        have h2 : 2 ≤ N + 1 - t := by omega
        have h3 : N + 1 - t ≤ 2 * q + 1 := by omega
        have hcontra : (N + 1 - t) ^ 2 < 4 * N := by
          zify [ht_le] at hcase1 h2 h3 ⊢
          nlinarith
        omega
      let tail := N - (q + 1) * (q + 1)
      let L := (q + 1) + tail
      let h : ℕ → ℕ := fun x => if x < q + 1 then q + 1 else 1
      refine ⟨L, h, by omega, fun x _ => by dsimp [h]; split_ifs <;> omega,
        fun x _ => by dsimp [h]; split_ifs <;> omega, ?_, ?_⟩
      · have hsplit : Finset.range L = Finset.range (q + 1) ∪ (Finset.Ico (q + 1) L) := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
        have hs1 : ∑ x ∈ Finset.range (q + 1), h x = (q + 1) * (q + 1) := by
          have : ∀ x ∈ Finset.range (q + 1), h x = q + 1 := fun x hx => by
            simp only [Finset.mem_range] at hx; dsimp [h]; rw [if_pos hx]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hs2 : ∑ x ∈ Finset.Ico (q + 1) L, h x = tail := by
          have : ∀ x ∈ Finset.Ico (q + 1) L, h x = 1 := fun x hx => by
            simp only [Finset.mem_Ico] at hx; dsimp [h]; rw [if_neg (by omega)]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          dsimp [L]; omega
        rw [hs1, hs2]; dsimp [tail]; omega
      · have hsplit : Finset.range (L - 1) = Finset.range q ∪ Finset.Ico q (L - 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; dsimp [L]; omega
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
        have hs1 : ∑ x ∈ Finset.range q, (h (x + 1) - 1) = q * q := by
          have : ∀ x ∈ Finset.range q, h (x + 1) - 1 = q := fun x hx => by
            simp only [Finset.mem_range] at hx; dsimp [h]; rw [if_pos (by omega)]; omega
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hs2 : ∑ x ∈ Finset.Ico q (L - 1), (h (x + 1) - 1) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_Ico] at hx; dsimp [h]; rw [if_neg (by omega)]; rfl
        rw [hs1, hs2, add_zero, hcase1]
    · by_cases hcase2 : t ≤ q * q + q
      · let r := t - q * q
        have hr1 : 1 ≤ r := by omega
        have hrq : r ≤ q := by omega
        have hN_ge : t + 2 * q + 2 ≤ N := by
          by_contra hlt
          have h2 : 2 ≤ N + 1 - t := by omega
          have h3 : N + 1 - t ≤ 2 * q + 2 := by omega
          have hgt : q * q + 1 ≤ t := by omega
          have hcontra : (N + 1 - t) ^ 2 < 4 * N := by
            zify [ht_le] at h2 h3 hgt ⊢
            nlinarith
          omega
        let tail := N - (t + 2 * q + 2)
        let L := (q + 2) + tail
        let h : ℕ → ℕ := fun x => if x < q + 1 then q + 1 else if x = q + 1 then r + 1 else 1
        refine ⟨L, h, by omega, fun x _ => by dsimp [h]; split_ifs <;> omega,
          fun x _ => by dsimp [h]; split_ifs <;> omega, ?_, ?_⟩
        · have hsplit : Finset.range L =
              (Finset.range (q + 1) ∪ {q + 1}) ∪ Finset.Ico (q + 2) L := by
            ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
            dsimp [L]; omega
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2
                omega),
              Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                simp only [Finset.mem_range, Finset.mem_singleton] at hx1 hx2; omega)]
          have hs1 : ∑ x ∈ Finset.range (q + 1), h x = (q + 1) * (q + 1) := by
            have : ∀ x ∈ Finset.range (q + 1), h x = q + 1 := fun x hx => by
              simp only [Finset.mem_range] at hx; dsimp [h]; rw [if_pos hx]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
          have hs2 : ∑ x ∈ ({q + 1} : Finset ℕ), h x = r + 1 := by simp [h]
          have hs3 : ∑ x ∈ Finset.Ico (q + 2) L, h x = tail := by
            have : ∀ x ∈ Finset.Ico (q + 2) L, h x = 1 := fun x hx => by
              simp only [Finset.mem_Ico] at hx; dsimp [h]; rw [if_neg (by omega), if_neg (by omega)]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
            dsimp [L]; omega
          rw [hs1, hs2, hs3]
          have : (q + 1) * (q + 1) + (r + 1) = t + 2 * q + 2 := by
            dsimp [r]; zify [hq_lo]; ring
          omega
        · have hsplit : Finset.range (L - 1) =
              (Finset.range q ∪ {q}) ∪ Finset.Ico (q + 1) (L - 1) := by
            ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
            dsimp [L]; omega
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2
                omega),
              Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                simp only [Finset.mem_range, Finset.mem_singleton] at hx1 hx2; omega)]
          have hs1 : ∑ x ∈ Finset.range q, (h (x + 1) - 1) = q * q := by
            have : ∀ x ∈ Finset.range q, h (x + 1) - 1 = q := fun x hx => by
              simp only [Finset.mem_range] at hx; dsimp [h]; rw [if_pos (by omega)]; omega
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
          have hs2 : ∑ x ∈ ({q} : Finset ℕ), (h (x + 1) - 1) = r := by simp [h]
          have hs3 : ∑ x ∈ Finset.Ico (q + 1) (L - 1), (h (x + 1) - 1) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            simp only [Finset.mem_Ico] at hx; dsimp [h]; rw [if_neg (by omega), if_neg (by omega)]
            rfl
          rw [hs1, hs2, hs3, add_zero]; dsimp [r]; omega
      · let r := t - (q * q + q)
        have hsub1 : q * q + q ≤ t := by omega
        have hr1 : 1 ≤ r := by omega
        have hq_hi' : t ≤ q * q + 2 * q := by nlinarith
        have hrq : r ≤ q := by omega
        have hN_ge : t + 2 * q + 3 ≤ N := by
          by_contra hlt
          have h2 : 2 ≤ N + 1 - t := by omega
          have h3 : N + 1 - t ≤ 2 * q + 3 := by omega
          have hgt : q * q + q + 1 ≤ t := by omega
          have hcontra : (N + 1 - t) ^ 2 < 4 * N := by
            zify [ht_le] at h2 h3 hgt ⊢
            nlinarith
          omega
        let tail := N - (t + 2 * q + 3)
        let L := (q + 2) + tail
        let h : ℕ → ℕ := fun x => if x < r + 1 then q + 2 else if x < q + 2 then q + 1 else 1
        refine ⟨L, h, by omega, fun x _ => by dsimp [h]; split_ifs <;> omega,
          fun x _ => by dsimp [h]; split_ifs <;> omega, ?_, ?_⟩
        · have hsplit : Finset.range L =
              (Finset.range (r + 1) ∪ Finset.Ico (r + 1) (q + 2)) ∪ Finset.Ico (q + 2) L := by
            ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            dsimp [L]; omega
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega),
              Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
          have hs1 : ∑ x ∈ Finset.range (r + 1), h x = (r + 1) * (q + 2) := by
            have : ∀ x ∈ Finset.range (r + 1), h x = q + 2 := fun x hx => by
              simp only [Finset.mem_range] at hx; dsimp [h]; rw [if_pos hx]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
          have hs2 : ∑ x ∈ Finset.Ico (r + 1) (q + 2), h x = (q + 1 - r) * (q + 1) := by
            have : ∀ x ∈ Finset.Ico (r + 1) (q + 2), h x = q + 1 := fun x hx => by
              simp only [Finset.mem_Ico] at hx; dsimp [h]; rw [if_neg (by omega), if_pos hx.2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
            congr 1; omega
          have hs3 : ∑ x ∈ Finset.Ico (q + 2) L, h x = tail := by
            have : ∀ x ∈ Finset.Ico (q + 2) L, h x = 1 := fun x hx => by
              simp only [Finset.mem_Ico] at hx; dsimp [h]; rw [if_neg (by omega), if_neg (by omega)]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
            dsimp [L]; omega
          rw [hs1, hs2, hs3]
          have hcore : (r + 1) * (q + 2) + (q + 1 - r) * (q + 1) = t + 2 * q + 3 := by
            have hr_le : r ≤ q + 1 := by omega
            have hrt : t = q * q + q + r := by omega
            rw [hrt]
            zify [hr_le]
            ring
          omega
        · have hsplit : Finset.range (L - 1) =
              (Finset.range r ∪ Finset.Ico r (q + 1)) ∪ Finset.Ico (q + 1) (L - 1) := by
            ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            dsimp [L]; omega
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega),
              Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
          have hs1 : ∑ x ∈ Finset.range r, (h (x + 1) - 1) = r * (q + 1) := by
            have : ∀ x ∈ Finset.range r, h (x + 1) - 1 = q + 1 := fun x hx => by
              simp only [Finset.mem_range] at hx; dsimp [h]; rw [if_pos (by omega)]; omega
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
          have hs2 : ∑ x ∈ Finset.Ico r (q + 1), (h (x + 1) - 1) = (q + 1 - r) * q := by
            have : ∀ x ∈ Finset.Ico r (q + 1), h (x + 1) - 1 = q := fun x hx => by
              simp only [Finset.mem_Ico] at hx; dsimp [h]
              rw [if_neg (by omega), if_pos (by omega)]; omega
            rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          have hs3 : ∑ x ∈ Finset.Ico (q + 1) (L - 1), (h (x + 1) - 1) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            simp only [Finset.mem_Ico] at hx; dsimp [h]; rw [if_neg (by omega), if_neg (by omega)]
            rfl
          rw [hs1, hs2, hs3, add_zero]
          have hr_le : r ≤ q + 1 := by omega
          have hrt : t = q * q + q + r := by omega
          rw [hrt]
          zify [hr_le]
          ring

private lemma clause4 (k t : ℕ) (b : Bool) :
    0 < frequency k t b ↔ t < k + 1 ∧ 4 * (k + 1) ≤ (k + 2 - t) ^ 2 := by
  constructor
  · intro hpos
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
    obtain ⟨hAfix, hAt, _⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAcard, _, hAcan⟩ := (mem_fixed_iff k A).mp hAfix
    have hlt := anchors_card_lt ⟨0, hAcan.1⟩
    have hsq := four_mul_card_le_sq A
    rw [hAcard, hAt] at hlt hsq
    exact ⟨hlt, hsq⟩
  · rintro ⟨ht, hsq⟩
    obtain ⟨L, h, hL, hpos, hanti, hcard, hanc⟩ := exists_ferrers_of_bounds k t ht hsq
    let A := ferrers L h
    apply Finset.card_pos.mpr
    refine ⟨A, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · exact (mem_fixed_iff k A).mpr
        ⟨by rw [ferrers_card, hcard], ferrers_connected hpos,
         ferrers_canonical hL (hpos 0 (by omega))⟩
    · rw [ferrers_anchors_card hanti, hanc]
    · rw [ferrers_holeFree]; simp

end MO244593

theorem OMA.solution : type_of% @OMA.S_mo_244593.main :=
  ⟨MO244593.clause1, MO244593.clause2, MO244593.clause3, MO244593.clause4⟩
