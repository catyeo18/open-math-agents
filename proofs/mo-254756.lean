import OMAStatements.S_mo_254756

open OMA.S_mo_254756

namespace OMA.S_mo_254756_Proof

section Euler

private lemma card_quot_sameCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Nat.card (Quot σ.SameCycle) = σ.partition.parts.card := by
  classical
  have h1 : σ.partition.parts.card =
      σ.cycleFactorsFinset.card + (Fintype.card α - σ.support.card) := by
    rw [Equiv.Perm.parts_partition, Multiset.card_add, Equiv.Perm.cycleType_def,
      Multiset.card_map, Finset.card_val, Multiset.card_replicate]
  let S := {x : α // x ∉ σ.support}
  have hS : Fintype.card S = Fintype.card α - σ.support.card := by
    rw [show Fintype.card S = Fintype.card ↥(σ.supportᶜ : Finset α) from
      Fintype.card_congr ⟨fun ⟨x, hx⟩ => ⟨x, Finset.mem_compl.mpr hx⟩,
        fun ⟨x, hx⟩ => ⟨x, Finset.mem_compl.mp hx⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩,
      Fintype.card_coe, Finset.card_compl]
  let f : Quot σ.SameCycle → ↥σ.cycleFactorsFinset ⊕ S :=
    Quot.lift
      (fun x =>
        if hx : x ∈ σ.support then
          Sum.inl ⟨σ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩
        else Sum.inr ⟨x, hx⟩)
      (fun x y hxy => by
        have hmem : x ∈ σ.support ↔ y ∈ σ.support := hxy.mem_support_iff
        by_cases hx : x ∈ σ.support
        · have hy : y ∈ σ.support := hmem.mp hx
          simp only [dif_pos hx, dif_pos hy, Sum.inl.injEq, Subtype.mk.injEq]
          exact hxy.cycleOf_eq
        · have hy : y ∉ σ.support := fun h => hx (hmem.mpr h)
          have hfix : Function.IsFixedPt σ x := Equiv.Perm.notMem_support.mp hx
          have hxy_eq : x = y := hxy.eq_of_left hfix
          subst hxy_eq
          simp only [dif_neg hy])
  have hf_inj : Function.Injective f := by
    refine Quot.ind fun x => Quot.ind fun y h => ?_
    by_cases hx : x ∈ σ.support <;> by_cases hy : y ∈ σ.support
    · simp only [f, dif_pos hx, dif_pos hy, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact Quot.sound ((Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support hx hy).mpr h)
    · simp [f, dif_pos hx, dif_neg hy] at h
    · simp [f, dif_neg hx, dif_pos hy] at h
    · simp only [f, dif_neg hx, dif_neg hy, Sum.inr.injEq] at h
      obtain rfl : x = y := Subtype.ext_iff.mp h
      rfl
  have hf_surj : Function.Surjective f := by
    rintro (⟨c, hc⟩ | ⟨x, hx⟩)
    · have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      obtain ⟨x, hx⟩ := hcyc.nonempty_support
      have hx' : x ∈ σ.support :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr ⟨c, hc, hx⟩
      refine ⟨Quot.mk σ.SameCycle x, ?_⟩
      simp only [f, dif_pos hx', Sum.inl.injEq, Subtype.mk.injEq]
      exact (Equiv.Perm.cycle_is_cycleOf hx hc).symm
    · exact ⟨Quot.mk σ.SameCycle x, by simp [f, dif_neg hx]⟩
  have hcard : Nat.card (Quot σ.SameCycle) = Nat.card (↥σ.cycleFactorsFinset ⊕ S) :=
    Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  rw [hcard, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, hS, h1]

private lemma card_quot_merge {α : Type*} [Finite α]
    (R : α → α → Prop) (hR : Equivalence R) (a b : α) (hab : ¬ R a b) :
    let R' : α → α → Prop := fun x y => R x y ∨ (R x a ∧ R y b) ∨ (R x b ∧ R y a)
    Nat.card (Quot R') + 1 = Nat.card (Quot R) := by
  classical
  intro R'
  have : Finite (Quot R) := Finite.of_surjective (Quot.mk R) Quot.exists_rep
  have : Finite (Quot R') := Finite.of_surjective (Quot.mk R') Quot.exists_rep
  let S := {q : Quot R // q ≠ Quot.mk R b}
  have hsum : Nat.card (Quot R) = 1 + Nat.card S := by
    have heq := Nat.card_congr (Equiv.Set.sumCompl ({Quot.mk R b} : Set (Quot R)))
    have h1 : Nat.card ({Quot.mk R b} : Set (Quot R)) = 1 := by simp
    have h2 : Nat.card (↥({Quot.mk R b} : Set (Quot R))ᶜ) = Nat.card S := by
      refine Nat.card_congr ⟨fun ⟨q, hq⟩ => ⟨q, hq⟩, fun ⟨q, hq⟩ => ⟨q, hq⟩,
        fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [← heq, Nat.card_sum, h1, h2]
  have hR'_eqv : Equivalence R' :=
    ⟨fun x => Or.inl (hR.refl x),
     fun h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl (hR.symm h);
       exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)],
     fun {x y z} hxy hyz => by
       rcases hxy with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩ <;>
         rcases hyz with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
       · exact Or.inl (hR.trans hxy hyz)
       · exact Or.inr (Or.inl ⟨hR.trans hxy hya', hzb⟩)
       · exact Or.inr (Or.inr ⟨hR.trans hxy hyb', hza⟩)
       · exact Or.inr (Or.inl ⟨hxa, hR.trans (hR.symm hyz) hyb⟩)
       · exfalso; exact hab (hR.trans (hR.symm hya') hyb)
       · exact Or.inl (hR.trans hxa (hR.symm hza))
       · exact Or.inr (Or.inr ⟨hxb, hR.trans (hR.symm hyz) hya⟩)
       · exact Or.inl (hR.trans hxb (hR.symm hzb))
       · exfalso; exact hab (hR.trans (hR.symm hya) hyb')⟩
  have hR'_quot : ∀ x y : α, Quot.mk R' x = Quot.mk R' y ↔ R' x y := fun x y => by
    constructor
    · intro h
      have h' := Quot.eq.mp h
      clear h
      induction h' with
      | rel _ _ hr => exact hr
      | refl _ => exact hR'_eqv.refl _
      | symm _ _ _ ih => exact hR'_eqv.symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact hR'_eqv.trans ih1 ih2
    · intro h
      exact Quot.sound h
  have hR_quot : ∀ x y : α, Quot.mk R x = Quot.mk R y ↔ R x y := fun x y => by
    constructor
    · intro h
      have h' := Quot.eq.mp h
      clear h
      induction h' with
      | rel _ _ hr => exact hr
      | refl _ => exact hR.refl _
      | symm _ _ _ ih => exact hR.symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact hR.trans ih1 ih2
    · intro h
      exact Quot.sound h
  let g : S → Quot R' := fun ⟨q, _⟩ => Quot.lift (Quot.mk R') (fun _ _ h => Quot.sound (Or.inl h)) q
  have hg_inj : Function.Injective g := by
    rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ h
    obtain ⟨x, rfl⟩ := Quot.exists_rep q1
    obtain ⟨y, rfl⟩ := Quot.exists_rep q2
    simp only [g] at h
    rw [hR'_quot] at h
    have hx : ¬ R x b := fun hr => hq1 ((hR_quot x b).mpr hr)
    have hy : ¬ R y b := fun hr => hq2 ((hR_quot y b).mpr hr)
    rcases h with hxy | ⟨_, hyb⟩ | ⟨hxb, _⟩
    · exact Subtype.ext ((hR_quot x y).mpr hxy)
    · exact False.elim (hy hyb)
    · exact False.elim (hx hxb)
  have hg_surj : Function.Surjective g := by
    intro q
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    by_cases hx : R x b
    · have hne : Quot.mk R a ≠ Quot.mk R b := fun h => hab ((hR_quot a b).mp h)
      refine ⟨⟨Quot.mk R a, hne⟩, ?_⟩
      simp only [g]
      exact Quot.sound (Or.inr (Or.inl ⟨hR.refl a, hx⟩))
    · refine ⟨⟨Quot.mk R x, fun h => hx ((hR_quot x b).mp h)⟩, rfl⟩
  have hcardS : Nat.card S = Nat.card (Quot R') :=
    Nat.card_congr (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)
  rw [hsum, hcardS]
  omega

private lemma sameCycle_pow_mod {α : Type*} (τ : Equiv.Perm α) (a : α) (j : ℕ)
    (hj : (τ ^ j) a = a) : ∀ n : ℕ, (τ ^ n) a = (τ ^ (n % j)) a := by
  intro n
  have hmul : ∀ q : ℕ, (τ ^ (j * q)) a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hj]
  conv_lhs => rw [← Nat.div_add_mod n j, add_comm, pow_add, Equiv.Perm.mul_apply,
    hmul (n / j)]

private lemma sameCycle_swap_mul_of_not_sameCycle {α : Type*} [DecidableEq α] [Finite α]
    (σ : Equiv.Perm α) (a b : α) (hab : ¬ σ.SameCycle a b) :
    ∀ x y : α, (Equiv.swap a b * σ).SameCycle x y ↔
      σ.SameCycle x y ∨ (σ.SameCycle x a ∧ σ.SameCycle y b) ∨ (σ.SameCycle x b ∧ σ.SameCycle y a) := by
  classical
  let τ := Equiv.swap a b * σ
  have hτ_def : ∀ z : α, τ z = Equiv.swap a b (σ z) := fun z => rfl
  have hτ_ab : τ.SameCycle a b := by
    have hinv_sc : σ.SameCycle a (σ⁻¹ a) := ⟨-1, rfl⟩
    obtain ⟨k0, hk0⟩ := hinv_sc.exists_nat_pow_eq
    have hex : ∃ k : ℕ, (σ ^ k) a = σ⁻¹ a := ⟨k0, hk0⟩
    let k := Nat.find hex
    have hk : (σ ^ k) a = σ⁻¹ a := Nat.find_spec hex
    have hmin : ∀ i < k, (σ ^ i) a ≠ σ⁻¹ a := fun i hi => Nat.find_min hex hi
    have hpath : ∀ i ≤ k, (τ ^ i) a = (σ ^ i) a := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have hik : i < k := Nat.lt_of_succ_le hi
        have h1 : (σ ^ i) a ≠ σ⁻¹ a := hmin i hik
        have h2 : (σ ^ i) a ≠ σ⁻¹ b := by
          intro heq
          apply hab
          refine ⟨(i : ℤ) + 1, ?_⟩
          rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, zpow_natCast, Equiv.Perm.mul_apply]
          rw [heq]
          simp
        have hne_a : σ ((σ ^ i) a) ≠ a := fun h => h1 (σ.injective (by simpa using h))
        have hne_b : σ ((σ ^ i) a) ≠ b := fun h => h2 (σ.injective (by simpa using h))
        simp only [pow_succ', Equiv.Perm.mul_apply]
        rw [ih hik.le, hτ_def, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
    have hτk : (τ ^ k) a = σ⁻¹ a := (hpath k le_rfl).trans hk
    have hτk1 : (τ ^ (k + 1)) a = b := by
      rw [pow_succ', Equiv.Perm.mul_apply, hτk, hτ_def]
      simp
    exact ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hτk1⟩
  have hτ_step : ∀ z : α, τ.SameCycle z (σ z) := by
    intro z
    by_cases hza : σ z = a
    · have hτz : τ z = b := by rw [hτ_def, hza]; simp
      exact (Equiv.Perm.sameCycle_apply_left.mp (by rw [hτz, hza]; exact hτ_ab.symm))
    · by_cases hzb : σ z = b
      · have hτz : τ z = a := by rw [hτ_def, hzb]; simp
        exact (Equiv.Perm.sameCycle_apply_left.mp (by rw [hτz, hzb]; exact hτ_ab))
      · have hτz : σ z = τ z := ((hτ_def z).trans (Equiv.swap_apply_of_ne_of_ne hza hzb)).symm
        rw [hτz]
        exact ⟨1, zpow_one τ ▸ rfl⟩
  have hσ_to_τ : ∀ x y : α, σ.SameCycle x y → τ.SameCycle x y := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    induction k generalizing x with
    | zero => exact Equiv.Perm.SameCycle.refl τ x
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact (hτ_step x).trans (ih (σ x) ⟨k, rfl⟩)
  intro x y
  constructor
  · intro hxy
    obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    let R' : α → α → Prop :=
      fun u v => σ.SameCycle u v ∨ (σ.SameCycle u a ∧ σ.SameCycle v b) ∨ (σ.SameCycle u b ∧ σ.SameCycle v a)
    have hstep : ∀ z : α, R' z (τ z) := by
      intro z
      by_cases hza : σ z = a
      · rw [hτ_def, hza, Equiv.swap_apply_left]
        exact Or.inr (Or.inl ⟨⟨1, by simpa using hza⟩, Equiv.Perm.SameCycle.refl σ b⟩)
      · by_cases hzb : σ z = b
        · rw [hτ_def, hzb, Equiv.swap_apply_right]
          exact Or.inr (Or.inr ⟨⟨1, by simpa using hzb⟩, Equiv.Perm.SameCycle.refl σ a⟩)
        · rw [hτ_def, Equiv.swap_apply_of_ne_of_ne hza hzb]
          exact Or.inl ⟨1, rfl⟩
    have htrans : ∀ u v w : α, R' u v → R' v w → R' u w := by
      intro u v w huv hvw
      rcases huv with huv | ⟨hua, hvb⟩ | ⟨hub, hva⟩ <;>
        rcases hvw with hvw | ⟨hva', hwb⟩ | ⟨hvb', hwa⟩
      · exact Or.inl (huv.trans hvw)
      · exact Or.inr (Or.inl ⟨huv.trans hva', hwb⟩)
      · exact Or.inr (Or.inr ⟨huv.trans hvb', hwa⟩)
      · exact Or.inr (Or.inl ⟨hua, hvw.symm.trans hvb⟩)
      · exfalso; exact hab (hva'.symm.trans hvb)
      · exact Or.inl (hua.trans hwa.symm)
      · exact Or.inr (Or.inr ⟨hub, hvw.symm.trans hva⟩)
      · exact Or.inl (hub.trans hwb.symm)
      · exfalso; exact hab (hva.symm.trans hvb')
    have hpow : ∀ n u, R' u ((τ ^ n) u) := by
      intro n
      induction n with
      | zero => intro u; exact Or.inl (Equiv.Perm.SameCycle.refl σ u)
      | succ n ih =>
        intro u
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact htrans u (τ u) ((τ ^ n) (τ u)) (hstep u) (ih (τ u))
    exact hpow k x
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hσ_to_τ x y h
    · exact (hσ_to_τ x a h1).trans (hτ_ab.trans (hσ_to_τ y b h2).symm)
    · exact (hσ_to_τ x b h1).trans (hτ_ab.symm.trans (hσ_to_τ y a h2).symm)

private lemma not_sameCycle_swap_mul_of_sameCycle {α : Type*} [DecidableEq α] [Finite α]
    (σ : Equiv.Perm α) (a b : α) (hab_ne : a ≠ b) (hab : σ.SameCycle a b) :
    ¬ (Equiv.swap a b * σ).SameCycle a b := by
  classical
  let τ := Equiv.swap a b * σ
  obtain ⟨k0, hk0⟩ := hab.exists_nat_pow_eq
  have hex : ∃ k : ℕ, (σ ^ k) a = b := ⟨k0, hk0⟩
  let j := Nat.find hex
  have hj : (σ ^ j) a = b := Nat.find_spec hex
  have hj_min : ∀ i < j, (σ ^ i) a ≠ b := fun i hi => Nat.find_min hex hi
  have hj_pos : 0 < j := by
    by_contra hj0
    have hjz : j = 0 := Nat.eq_zero_of_not_pos hj0
    rw [hjz, pow_zero, Equiv.Perm.coe_one, id_eq] at hj
    exact hab_ne hj
  have hpath : ∀ i ≤ j - 1, (τ ^ i) a = (σ ^ i) a := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hij : i < j - 1 := Nat.lt_of_succ_le hi
      have hij' : i < j := by omega
      have h1 : (σ ^ i) a ≠ σ⁻¹ b := by
        intro heq
        have hsucc : (σ ^ (i + 1)) a = b := by
          rw [pow_succ', Equiv.Perm.mul_apply, heq]
          simp
        exact hj_min (i + 1) (by omega) hsucc
      have h2 : (σ ^ i) a ≠ σ⁻¹ a := by
        intro heq
        have hsucc : (σ ^ (i + 1)) a = a := by
          rw [pow_succ', Equiv.Perm.mul_apply, heq]
          simp
        have hrem : (σ ^ (j - (i + 1))) a = b := by
          calc (σ ^ (j - (i + 1))) a = (σ ^ (j - (i + 1))) ((σ ^ (i + 1)) a) := by rw [hsucc]
            _ = (σ ^ ((j - (i + 1)) + (i + 1))) a := by rw [← Equiv.Perm.mul_apply, ← pow_add]
            _ = (σ ^ j) a := by rw [Nat.sub_add_cancel hij']
            _ = b := hj
        exact hj_min (j - (i + 1)) (by omega) hrem
      have hne_a : σ ((σ ^ i) a) ≠ a := fun h => h2 (σ.injective (by simpa using h))
      have hne_b : σ ((σ ^ i) a) ≠ b := fun h => h1 (σ.injective (by simpa using h))
      rw [pow_succ', Equiv.Perm.mul_apply, ih hij.le, pow_succ', Equiv.Perm.mul_apply]
      change Equiv.swap a b (σ ((σ ^ i) a)) = σ ((σ ^ i) a)
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
  have hτj : (τ ^ j) a = a := by
    have hj_eq : j = (j - 1) + 1 := by omega
    rw [hj_eq, pow_succ', Equiv.Perm.mul_apply, hpath (j - 1) le_rfl]
    change Equiv.swap a b (σ ((σ ^ (j - 1)) a)) = a
    have hσj : σ ((σ ^ (j - 1)) a) = b := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hj_eq]
      exact hj
    rw [hσj]
    simp
  intro hτab
  obtain ⟨n, hn⟩ := hτab.exists_nat_pow_eq
  rw [sameCycle_pow_mod τ a j hτj n, hpath (n % j) (Nat.le_sub_one_of_lt (Nat.mod_lt n hj_pos))] at hn
  exact hj_min (n % j) (Nat.mod_lt n hj_pos) hn

private lemma card_sameCycle_swap_mul_of_not {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (a b : α) (hab : ¬ σ.SameCycle a b) :
    Nat.card (Quot (Equiv.swap a b * σ).SameCycle) + 1 = Nat.card (Quot σ.SameCycle) := by
  classical
  let τ := Equiv.swap a b * σ
  have heqv : Equivalence σ.SameCycle :=
    ⟨Equiv.Perm.SameCycle.refl σ, Equiv.Perm.SameCycle.symm, Equiv.Perm.SameCycle.trans⟩
  let R' : α → α → Prop :=
    fun x y => σ.SameCycle x y ∨ (σ.SameCycle x a ∧ σ.SameCycle y b) ∨ (σ.SameCycle x b ∧ σ.SameCycle y a)
  have hq : Nat.card (Quot τ.SameCycle) = Nat.card (Quot R') := by
    have e : Quot τ.SameCycle ≃ Quot R' :=
      { toFun := Quot.lift (Quot.mk R') fun x y h =>
          Quot.sound ((sameCycle_swap_mul_of_not_sameCycle σ a b hab x y).mp h)
        invFun := Quot.lift (Quot.mk τ.SameCycle) fun x y h =>
          Quot.sound ((sameCycle_swap_mul_of_not_sameCycle σ a b hab x y).mpr h)
        left_inv := Quot.ind fun _ => rfl
        right_inv := Quot.ind fun _ => rfl }
    exact Nat.card_congr e
  rw [hq]
  exact card_quot_merge σ.SameCycle heqv a b hab

private def orbitRel {α : Type*} (σ τ : Equiv.Perm α) (x y : α) : Prop :=
  y = σ x ∨ y = τ x

private lemma orbitRel_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (σ' τ : Equiv.Perm α) (a b : α) (hσ' : ¬ σ'.SameCycle a b) :
    let σ := Equiv.swap a b * σ'
    let R' := Relation.EqvGen (orbitRel σ' τ)
    (R' a b ∧ Nat.card (Quot (orbitRel σ τ)) = Nat.card (Quot (orbitRel σ' τ))) ∨
    (¬ R' a b ∧ Nat.card (Quot (orbitRel σ τ)) + 1 = Nat.card (Quot (orbitRel σ' τ))) := by
  classical
  intro σ R'
  have hσ_ab : σ.SameCycle a b := by
    rw [sameCycle_swap_mul_of_not_sameCycle σ' a b hσ' a b]
    exact Or.inr (Or.inl ⟨Equiv.Perm.SameCycle.refl σ' a, Equiv.Perm.SameCycle.refl σ' b⟩)
  let R := Relation.EqvGen (orbitRel σ τ)
  have hR_eqv : Equivalence R := Relation.EqvGen.is_equivalence _
  have hR'_eqv : Equivalence R' := Relation.EqvGen.is_equivalence _
  have hR_ab : R a b := by
    obtain ⟨k, hk⟩ := hσ_ab.exists_nat_pow_eq
    have hpow : ∀ n x, R x ((σ ^ n) x) := by
      intro n
      induction n with
      | zero => intro x; exact Relation.EqvGen.refl x
      | succ n ih =>
        intro x
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact Relation.EqvGen.trans _ (σ x) _
          (Relation.EqvGen.rel x (σ x) (Or.inl rfl)) (ih (σ x))
    rw [← hk]
    exact hpow k a
  have hR'_le_R : ∀ x y, R' x y → R x y := by
    intro x y h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · have hswap : ∀ z, R z (Equiv.swap a b z) := by
          intro z
          by_cases hza : z = a
          · rw [hza, Equiv.swap_apply_left]; exact hR_ab
          · by_cases hzb : z = b
            · rw [hzb, Equiv.swap_apply_right]; exact hR_eqv.symm hR_ab
            · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]; exact hR_eqv.refl z
        have hσ'u : σ' u = Equiv.swap a b (σ u) := by
          dsimp [σ]
          simp
        rw [hσ'u]
        exact hR_eqv.trans (Relation.EqvGen.rel u (σ u) (Or.inl rfl)) (hswap (σ u))
      · exact Relation.EqvGen.rel u (τ u) (Or.inr rfl)
    | refl _ => exact hR_eqv.refl _
    | symm _ _ _ ih => exact hR_eqv.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact hR_eqv.trans ih1 ih2
  let M := fun x y => R' x y ∨ (R' x a ∧ R' y b) ∨ (R' x b ∧ R' y a)
  have hM_eqv : Equivalence M :=
    ⟨fun x => Or.inl (hR'_eqv.refl x),
     fun h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl (hR'_eqv.symm h);
       exact Or.inr (Or.inr ⟨h2, h1⟩); exact Or.inr (Or.inl ⟨h2, h1⟩)],
     fun {x y z} hxy hyz => by
       rcases hxy with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩ <;>
         rcases hyz with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
       · exact Or.inl (hR'_eqv.trans hxy hyz)
       · exact Or.inr (Or.inl ⟨hR'_eqv.trans hxy hya', hzb⟩)
       · exact Or.inr (Or.inr ⟨hR'_eqv.trans hxy hyb', hza⟩)
       · exact Or.inr (Or.inl ⟨hxa, hR'_eqv.trans (hR'_eqv.symm hyz) hyb⟩)
       · exact Or.inr (Or.inl ⟨hxa, hzb⟩)
       · exact Or.inl (hR'_eqv.trans hxa (hR'_eqv.symm hza))
       · exact Or.inr (Or.inr ⟨hxb, hR'_eqv.trans (hR'_eqv.symm hyz) hya⟩)
       · exact Or.inl (hR'_eqv.trans hxb (hR'_eqv.symm hzb))
       · exact Or.inr (Or.inr ⟨hxb, hza⟩)⟩
  have hR_le_M : ∀ x y, R x y → M x y := by
    intro x y h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · have hM_ab : M a b := Or.inr (Or.inl ⟨hR'_eqv.refl a, hR'_eqv.refl b⟩)
        have hswapM : ∀ z, M z (Equiv.swap a b z) := by
          intro z
          by_cases hza : z = a
          · rw [hza, Equiv.swap_apply_left]; exact hM_ab
          · by_cases hzb : z = b
            · rw [hzb, Equiv.swap_apply_right]; exact hM_eqv.symm hM_ab
            · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]; exact hM_eqv.refl z
        have hσu : σ u = Equiv.swap a b (σ' u) := rfl
        rw [hσu]
        exact hM_eqv.trans (Or.inl (Relation.EqvGen.rel u (σ' u) (Or.inl rfl))) (hswapM (σ' u))
      · exact Or.inl (Relation.EqvGen.rel u (τ u) (Or.inr rfl))
    | refl _ => exact hM_eqv.refl _
    | symm _ _ _ ih => exact hM_eqv.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact hM_eqv.trans ih1 ih2
  have hquotR : ∀ (r : α → α → Prop), Quot r ≃ Quot (Relation.EqvGen r) := fun r =>
    { toFun := Quot.lift (Quot.mk (Relation.EqvGen r)) fun _ _ h =>
        Quot.sound (Relation.EqvGen.rel _ _ h)
      invFun := Quot.lift (Quot.mk r) fun _ _ h => by
        induction h with
        | rel _ _ h => exact Quot.sound h
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      left_inv := Quot.ind fun _ => rfl
      right_inv := Quot.ind fun _ => rfl }
  by_cases hab' : R' a b
  · left
    refine ⟨hab', ?_⟩
    have hR_iff : ∀ x y, R x y ↔ R' x y := fun x y => by
      constructor
      · intro h
        rcases hR_le_M x y h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h'
        · exact hR'_eqv.trans h1 (hR'_eqv.trans hab' (hR'_eqv.symm h2))
        · exact hR'_eqv.trans h1 (hR'_eqv.trans (hR'_eqv.symm hab') (hR'_eqv.symm h2))
      · exact hR'_le_R x y
    have eR : Quot R ≃ Quot R' :=
      { toFun := Quot.lift (Quot.mk R') fun x y h =>
          Quot.sound (by induction h with
            | rel _ _ hr => exact (hR_iff _ _).mp (Relation.EqvGen.rel _ _ hr)
            | refl _ => exact hR'_eqv.refl _
            | symm _ _ _ ih => exact hR'_eqv.symm ih
            | trans _ _ _ _ _ ih1 ih2 => exact hR'_eqv.trans ih1 ih2)
        invFun := Quot.lift (Quot.mk R) fun x y h =>
          Quot.sound (hR'_le_R _ _ h)
        left_inv := Quot.ind fun _ => rfl
        right_inv := Quot.ind fun _ => rfl }
    exact Nat.card_congr ((hquotR (orbitRel σ τ)).trans (eR.trans (hquotR (orbitRel σ' τ)).symm))
  · right
    refine ⟨hab', ?_⟩
    have hM_iff : ∀ x y, R x y ↔ M x y := fun x y => by
      constructor
      · exact hR_le_M x y
      · rintro (h' | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hR'_le_R x y h'
        · exact hR_eqv.trans (hR'_le_R _ _ h1) (hR_eqv.trans hR_ab (hR_eqv.symm (hR'_le_R _ _ h2)))
        · exact hR_eqv.trans (hR'_le_R _ _ h1) (hR_eqv.trans (hR_eqv.symm hR_ab) (hR_eqv.symm (hR'_le_R _ _ h2)))
    have eM : Quot R ≃ Quot M :=
      { toFun := Quot.lift (Quot.mk M) fun x y h => Quot.sound ((hM_iff _ _).mp h)
        invFun := Quot.lift (Quot.mk R) fun x y h => Quot.sound ((hM_iff _ _).mpr h)
        left_inv := Quot.ind fun _ => rfl
        right_inv := Quot.ind fun _ => rfl }
    have hc1 := Nat.card_congr ((hquotR (orbitRel σ τ)).trans eM)
    have hc2 := Nat.card_congr (hquotR (orbitRel σ' τ))
    rw [hc1, hc2]
    exact card_quot_merge R' hR'_eqv a b hab'

private lemma euler_perm_gen {α : Type*} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α) :
    ∀ (k : ℕ) (σ : Equiv.Perm α), σ.support.card ≤ k →
      ∃ g : ℕ,
        σ.partition.parts.card + τ.partition.parts.card + (σ * τ).partition.parts.card + 2 * g =
          Fintype.card α + 2 * Nat.card (Quot (orbitRel σ τ)) := by
  intro k
  induction k with
  | zero =>
    intro σ hk
    have hsupp : σ.support = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hσ : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp hsupp
    subst hσ
    rw [one_mul, ← card_quot_sameCycle (1 : Equiv.Perm α), ← card_quot_sameCycle τ]
    have h1 : Nat.card (Quot (Equiv.Perm.SameCycle (1 : Equiv.Perm α))) = Fintype.card α := by
      rw [card_quot_sameCycle, Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one,
        Equiv.Perm.support_one, Finset.card_empty, Nat.sub_zero, zero_add, Multiset.card_replicate]
    have ho : Nat.card (Quot (orbitRel (1 : Equiv.Perm α) τ)) = Nat.card (Quot τ.SameCycle) := by
      refine Nat.card_congr
        { toFun := Quot.lift (Quot.mk τ.SameCycle) fun x y h => Quot.sound (by
            rcases h with h1 | h2
            · subst h1; exact Equiv.Perm.SameCycle.refl τ _
            · subst h2; exact ⟨1, rfl⟩)
          invFun := Quot.lift (Quot.mk (orbitRel (1 : Equiv.Perm α) τ)) fun x y h => by
            obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
            induction m generalizing x with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ, Equiv.Perm.mul_apply]
              have hstep : Quot.mk (orbitRel (1 : Equiv.Perm α) τ) x =
                  Quot.mk (orbitRel (1 : Equiv.Perm α) τ) (τ x) := Quot.sound (Or.inr rfl)
              exact hstep.trans (ih (τ x) ⟨m, rfl⟩)
          left_inv := Quot.ind fun _ => rfl
          right_inv := Quot.ind fun _ => rfl }
    refine ⟨0, ?_⟩
    rw [h1, ho]
    omega
  | succ k ih =>
    intro σ hk
    by_cases hσ1 : σ = 1
    · subst hσ1
      exact ih 1 (by simp)
    · have hne : σ.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hσ1 (Equiv.Perm.support_eq_empty_iff.mp h)
      obtain ⟨a, ha⟩ := hne
      let b := σ a
      have hab_ne : a ≠ b := (Equiv.Perm.mem_support.mp ha).symm
      let σ' := Equiv.swap a b * σ
      have hσ'_supp : σ'.support ⊆ σ.support.erase a := by
        intro z hz
        rw [Equiv.Perm.mem_support] at hz
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hza
          apply hz
          rw [hza]
          change Equiv.swap a b (σ a) = a
          exact Equiv.swap_apply_right a b
        · rw [Equiv.Perm.mem_support]
          intro hfix
          apply hz
          change Equiv.swap a b (σ z) = z
          rw [hfix]
          have hza : z ≠ a := fun h => hz (by
            rw [h]; change Equiv.swap a b (σ a) = a; exact Equiv.swap_apply_right a b)
          have hzb : z ≠ b := by
            intro h
            have hb_fix : σ b = b := h ▸ hfix
            exact hab_ne (σ.injective (hb_fix.trans (rfl : b = σ a))).symm
          exact Equiv.swap_apply_of_ne_of_ne hza hzb
      have hk' : σ'.support.card ≤ k := by
        have hcard_lt : σ'.support.card < σ.support.card :=
          lt_of_le_of_lt (Finset.card_le_card hσ'_supp) (Finset.card_erase_lt_of_mem ha)
        omega
      obtain ⟨g', hg'⟩ := ih σ' hk'
      have hσ_eq : σ = Equiv.swap a b * σ' := by
        simp [σ', ← mul_assoc]
      have hστ_eq : σ * τ = Equiv.swap a b * (σ' * τ) := by
        rw [hσ_eq, mul_assoc]
      have hσ'_not : ¬ σ'.SameCycle a b :=
        not_sameCycle_swap_mul_of_sameCycle σ a b hab_ne ⟨1, rfl⟩
      have hcσ : Nat.card (Quot σ.SameCycle) + 1 = Nat.card (Quot σ'.SameCycle) := by
        rw [hσ_eq]
        exact card_sameCycle_swap_mul_of_not σ' a b hσ'_not
      have ho := orbitRel_swap_mul σ' τ a b hσ'_not
      rw [← hσ_eq] at ho
      rw [← card_quot_sameCycle σ, ← card_quot_sameCycle τ, ← card_quot_sameCycle (σ * τ)]
      rw [← card_quot_sameCycle σ', ← card_quot_sameCycle τ, ← card_quot_sameCycle (σ' * τ)] at hg'
      by_cases hprod : (σ' * τ).SameCycle a b
      · have hcστ : Nat.card (Quot (σ' * τ).SameCycle) + 1 = Nat.card (Quot (σ * τ).SameCycle) := by
          have hnot : ¬ (σ * τ).SameCycle a b := by
            rw [hστ_eq]
            exact not_sameCycle_swap_mul_of_sameCycle (σ' * τ) a b hab_ne hprod
          have hcard := card_sameCycle_swap_mul_of_not (σ * τ) a b hnot
          have heq : Equiv.swap a b * (σ * τ) = σ' * τ := by
            rw [hστ_eq, ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rwa [heq] at hcard
        have hR'_ab : Relation.EqvGen (orbitRel σ' τ) a b := by
          obtain ⟨m, hm⟩ := hprod.exists_nat_pow_eq
          have hpow : ∀ n x, Relation.EqvGen (orbitRel σ' τ) x (((σ' * τ) ^ n) x) := by
            intro n
            induction n with
            | zero => intro x; exact Relation.EqvGen.refl x
            | succ n ih =>
              intro x
              rw [pow_succ, Equiv.Perm.mul_apply]
              have h1 : Relation.EqvGen (orbitRel σ' τ) (τ x) (σ' (τ x)) :=
                Relation.EqvGen.rel (τ x) (σ' (τ x)) (Or.inl rfl)
              have h0 : Relation.EqvGen (orbitRel σ' τ) x (τ x) :=
                Relation.EqvGen.rel x (τ x) (Or.inr rfl)
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h0 h1) (ih ((σ' * τ) x))
          rw [← hm]
          exact hpow m a
        rcases ho with ⟨_, hoeq⟩ | ⟨hne, _⟩
        · refine ⟨g', ?_⟩
          omega
        · exact False.elim (hne hR'_ab)
      · have hcστ : Nat.card (Quot (σ * τ).SameCycle) + 1 = Nat.card (Quot (σ' * τ).SameCycle) := by
          rw [hστ_eq]
          exact card_sameCycle_swap_mul_of_not (σ' * τ) a b hprod
        rcases ho with ⟨_, hoeq⟩ | ⟨_, hosub⟩
        · refine ⟨g' + 1, ?_⟩
          omega
        · refine ⟨g', ?_⟩
          omega

end Euler

section TwoRows

private def liftCycle {p : ℕ} (rows : Fin 2 → Equiv.Perm (Fin p)) (c : Equiv.Perm (Fin p)) :
    Equiv.Perm (Fin 2 × Fin p) where
  toFun x :=
    if x.1 = 0 then (if x.2 ∈ c.support then (1, rows 1 x.2) else (0, x.2))
    else (if (rows 1).symm x.2 ∈ c.support then (0, c ((rows 1).symm x.2)) else (1, x.2))
  invFun x :=
    if x.1 = 0 then (if x.2 ∈ c.support then (1, rows 1 (c.symm x.2)) else (0, x.2))
    else (if (rows 1).symm x.2 ∈ c.support then (0, (rows 1).symm x.2) else (1, x.2))
  left_inv x := by
    rcases x with ⟨i, j⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · by_cases hj : j ∈ c.support
      · simp only [if_true, if_pos hj, if_neg (by decide : (1 : Fin 2) ≠ 0),
          Equiv.symm_apply_apply]
      · simp only [if_true, if_neg hj]
    · by_cases hj : (rows 1).symm j ∈ c.support
      · have hc : c ((rows 1).symm j) ∈ c.support := Equiv.Perm.apply_mem_support.mpr hj
        simp only [if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos hj, if_true, if_pos hc,
          Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      · simp only [if_neg (by decide : (1 : Fin 2) ≠ 0), if_neg hj]
  right_inv x := by
    rcases x with ⟨i, j⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · by_cases hj : j ∈ c.support
      · have hc : c.symm j ∈ c.support := by
          change c⁻¹ j ∈ c.support
          rw [← Equiv.Perm.support_inv] at hj ⊢
          exact Equiv.Perm.apply_mem_support.mpr hj
        simp only [if_true, if_pos hj, if_neg (by decide : (1 : Fin 2) ≠ 0),
          Equiv.symm_apply_apply, if_pos hc, Equiv.apply_symm_apply]
      · simp only [if_true, if_neg hj]
    · by_cases hj : (rows 1).symm j ∈ c.support
      · simp only [if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos hj, if_true,
          Equiv.apply_symm_apply]
      · simp only [if_neg (by decide : (1 : Fin 2) ≠ 0), if_neg hj]

private lemma mem_support_liftCycle {p : ℕ} (rows : Fin 2 → Equiv.Perm (Fin p))
    (c : Equiv.Perm (Fin p)) (x : Fin 2 × Fin p) :
    x ∈ (liftCycle rows c).support ↔
      (x.1 = 0 ∧ x.2 ∈ c.support) ∨ (x.1 = 1 ∧ (rows 1).symm x.2 ∈ c.support) := by
  rcases x with ⟨i, j⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [Equiv.Perm.mem_support,
      or_iff_left (fun h => absurd h.1 (by decide : (0 : Fin 2) = 1 → False)),
      and_iff_right rfl]
    by_cases hj : j ∈ c.support
    · have hval : liftCycle rows c (0, j) = (1, rows 1 j) := by
        simp only [liftCycle, Equiv.coe_fn_mk, if_true, if_pos hj]
      have hne : liftCycle rows c (0, j) ≠ (0, j) := by
        rw [hval]
        exact fun h => absurd (Prod.ext_iff.mp h).1 (by decide : (1 : Fin 2) = 0 → False)
      exact iff_of_true hne hj
    · have hval : liftCycle rows c (0, j) = (0, j) := by
        simp only [liftCycle, Equiv.coe_fn_mk, if_true, if_neg hj]
      exact iff_of_false (by rw [hval]; exact not_not.mpr rfl) hj
  · rw [Equiv.Perm.mem_support,
      or_iff_right (fun h => absurd h.1 (by decide : (1 : Fin 2) = 0 → False)),
      and_iff_right rfl]
    by_cases hj : (rows 1).symm j ∈ c.support
    · have hval : liftCycle rows c (1, j) = (0, c ((rows 1).symm j)) := by
        simp only [liftCycle, Equiv.coe_fn_mk, if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos hj]
      have hne : liftCycle rows c (1, j) ≠ (1, j) := by
        rw [hval]
        exact fun h => absurd (Prod.ext_iff.mp h).1 (by decide : (0 : Fin 2) = 1 → False)
      exact iff_of_true hne hj
    · have hval : liftCycle rows c (1, j) = (1, j) := by
        simp only [liftCycle, Equiv.coe_fn_mk, if_neg (by decide : (1 : Fin 2) ≠ 0), if_neg hj]
      exact iff_of_false (by rw [hval]; exact not_not.mpr rfl) hj

private lemma card_support_liftCycle {p : ℕ} (rows : Fin 2 → Equiv.Perm (Fin p))
    (c : Equiv.Perm (Fin p)) :
    (liftCycle rows c).support.card = 2 * c.support.card := by
  let S0 : Finset (Fin 2 × Fin p) :=
    c.support.map ⟨fun j => (0, j), fun _ _ h => (Prod.ext_iff.mp h).2⟩
  let S1 : Finset (Fin 2 × Fin p) :=
    c.support.map ⟨fun j => (1, rows 1 j), fun _ _ h => (rows 1).injective (Prod.ext_iff.mp h).2⟩
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, Finset.mem_map] at hx0 hx1
    rcases hx0 with ⟨a, _, rfl⟩
    rcases hx1 with ⟨b, _, hb⟩
    have h1 : (1 : Fin 2) = 0 := (Prod.ext_iff.mp hb).1
    exact absurd h1 (by decide : (1 : Fin 2) = 0 → False)
  have heq : (liftCycle rows c).support = S0 ∪ S1 := by
    ext x
    rw [mem_support_liftCycle, Finset.mem_union]
    rcases x with ⟨i, j⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [S0, S1, Finset.mem_map]
      constructor
      · rintro (⟨_, hj⟩ | ⟨h01, _⟩)
        · exact Or.inl ⟨j, hj, rfl⟩
        · exact absurd h01 (by decide : (0 : Fin 2) = 1 → False)
      · rintro (⟨a, ha, ha_eq⟩ | ⟨a, _, ha⟩)
        · left
          refine ⟨trivial, ?_⟩
          have ha2 : a = j := (Prod.ext_iff.mp ha_eq).2
          simpa [ha2] using ha
        · exact absurd (Prod.ext_iff.mp ha).1 (by decide : (1 : Fin 2) = 0 → False)
    · simp only [S0, S1, Finset.mem_map]
      constructor
      · rintro (⟨h10, _⟩ | ⟨_, hj⟩)
        · exact absurd h10 (by decide : (1 : Fin 2) = 0 → False)
        · exact Or.inr ⟨(rows 1).symm j, hj, Prod.ext rfl (Equiv.apply_symm_apply (rows 1) j)⟩
      · rintro (⟨a, _, ha⟩ | ⟨a, ha, ha_eq⟩)
        · exact absurd (Prod.ext_iff.mp ha).1 (by decide : (0 : Fin 2) = 1 → False)
        · right
          refine ⟨trivial, ?_⟩
          have ha2 : rows 1 a = j := (Prod.ext_iff.mp ha_eq).2
          simpa [← ha2] using ha
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, two_mul]

private lemma isCycle_liftCycle {p : ℕ} (rows : Fin 2 → Equiv.Perm (Fin p))
    (c : Equiv.Perm (Fin p)) (hc : c.IsCycle) :
    (liftCycle rows c).IsCycle := by
  obtain ⟨j0, hj0⟩ := hc.nonempty_support
  refine ⟨(0, j0), ?_, ?_⟩
  · rw [← Equiv.Perm.mem_support]
    exact (mem_support_liftCycle rows c (0, j0)).mpr (Or.inl ⟨rfl, hj0⟩)
  · intro y hy
    rw [← Equiv.Perm.mem_support, mem_support_liftCycle] at hy
    have hsq : ∀ (k : ℕ) (j : Fin p), j ∈ c.support →
        ((liftCycle rows c) ^ (2 * k)) (0, j) = (0, (c ^ k) j) := by
      intro k
      induction k with
      | zero => intro j _; simp
      | succ k ih =>
        intro j hj
        have hstep : ((liftCycle rows c) ^ 2) (0, j) = (0, c j) := by
          rw [sq, Equiv.Perm.mul_apply]
          have h1 : liftCycle rows c (0, j) = (1, rows 1 j) := by
            simp only [liftCycle, Equiv.coe_fn_mk, if_true, if_pos hj]
          rw [h1]
          simp only [liftCycle, Equiv.coe_fn_mk, if_neg (by decide : (1 : Fin 2) ≠ 0),
            Equiv.symm_apply_apply, if_pos hj]
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hstep,
          ih (c j) (Equiv.Perm.apply_mem_support.mpr hj), ← Equiv.Perm.mul_apply, ← pow_succ]
    rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · rcases y with ⟨i, j⟩
      dsimp at hy1 hy2
      subst hy1
      have hsc : c.SameCycle j0 j :=
        hc.sameCycle (Equiv.Perm.mem_support.mp hj0) (Equiv.Perm.mem_support.mp hy2)
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      refine ⟨(2 * k : ℕ), ?_⟩
      change ((liftCycle rows c) ^ (2 * k)) (0, j0) = (0, j)
      rw [hsq k j0 hj0, hk]
    · rcases y with ⟨i, j⟩
      dsimp at hy1 hy2
      subst hy1
      have hsc : c.SameCycle j0 ((rows 1).symm j) :=
        hc.sameCycle (Equiv.Perm.mem_support.mp hj0) (Equiv.Perm.mem_support.mp hy2)
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      refine ⟨(2 * k + 1 : ℕ), ?_⟩
      change ((liftCycle rows c) ^ (2 * k + 1)) (0, j0) = (1, j)
      rw [pow_succ', Equiv.Perm.mul_apply, hsq k j0 hj0, hk]
      simp only [liftCycle, Equiv.coe_fn_mk, if_true, if_pos hy2, Equiv.apply_symm_apply]

private lemma twoRows_parts {p : ℕ} (rows : Fin 2 → Equiv.Perm (Fin p)) :
    (rowPerm rows * swapColumns p).partition.parts =
      (rows 0 * rows 1).partition.parts.map (fun len => 2 * len) := by
  classical
  let σ := rows 0 * rows 1
  let π := rowPerm rows * swapColumns p
  have hπ0 : ∀ j : Fin p, π (0, j) = (1, rows 1 j) := fun j => rfl
  have hπ1 : ∀ k : Fin p, π (1, k) = (0, rows 0 k) := fun k => rfl
  have hπ_nofix : π.support = Finset.univ := by
    ext ⟨i, j⟩
    fin_cases i <;> simp [π, hπ0, hπ1]
  have hπ_parts : π.partition.parts = π.cycleType := by
    rw [Equiv.Perm.parts_partition, hπ_nofix, Finset.card_univ, Nat.sub_self,
      Multiset.replicate_zero, add_zero]
  let fixSwap : Fin p → Equiv.Perm (Fin 2 × Fin p) := fun j => Equiv.swap (0, j) (1, rows 1 j)
  let sC : Finset (Equiv.Perm (Fin 2 × Fin p)) := σ.cycleFactorsFinset.image (liftCycle rows)
  let sF : Finset (Equiv.Perm (Fin 2 × Fin p)) := (σ.supportᶜ).image fixSwap
  have hinjC : ∀ c1 ∈ σ.cycleFactorsFinset, ∀ c2 ∈ σ.cycleFactorsFinset,
      liftCycle rows c1 = liftCycle rows c2 → c1 = c2 := by
    intro c1 hc1 c2 hc2 h
    refine Equiv.Perm.ext fun j => ?_
    by_cases hj1 : j ∈ c1.support
    · have hmem : (1, rows 1 j) ∈ (liftCycle rows c2).support := by
        have h1 : (1, rows 1 j) ∈ (liftCycle rows c1).support :=
          (mem_support_liftCycle rows c1 _).mpr (Or.inr ⟨rfl, by simpa using hj1⟩)
        rwa [h] at h1
      have hj2 : j ∈ c2.support := by
        simpa using (mem_support_liftCycle rows c2 (1, rows 1 j)).mp hmem
      have happ := congrArg (fun f : Equiv.Perm (Fin 2 × Fin p) => f (1, rows 1 j)) h
      simp only [liftCycle, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
        if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos hj1, if_pos hj2] at happ
      exact (Prod.ext_iff.mp happ).2
    · have hmem : (1, rows 1 j) ∉ (liftCycle rows c2).support := by
        intro h2
        have h1 : (1, rows 1 j) ∈ (liftCycle rows c1).support := h ▸ h2
        have := (mem_support_liftCycle rows c1 (1, rows 1 j)).mp h1
        simp [hj1] at this
      have hj2 : j ∉ c2.support := by
        intro h2
        exact hmem ((mem_support_liftCycle rows c2 (1, rows 1 j)).mpr (Or.inr ⟨rfl, by simpa using h2⟩))
      rw [Equiv.Perm.notMem_support.mp hj1, Equiv.Perm.notMem_support.mp hj2]
  have hinjF : Function.Injective fixSwap := by
    intro j1 j2 h
    have hmem : (0, j1) ∈ (fixSwap j2).support := by
      have : (0, j1) ∈ (fixSwap j1).support := by simp [fixSwap]
      rwa [h] at this
    simp only [fixSwap, Equiv.Perm.mem_support, Equiv.swap_apply_def] at hmem
    split_ifs at hmem with h1 h2
    · exact (Prod.ext_iff.mp h1).2
    · exact False.elim (absurd (Prod.ext_iff.mp h2).1 (by decide : (0 : Fin 2) = 1 → False))
    · exact False.elim (hmem rfl)
  have hdisjCF : Disjoint sC sF := by
    rw [Finset.disjoint_left]
    intro f hfC hfF
    rw [Finset.mem_image] at hfC hfF
    rcases hfC with ⟨c, hc, rfl⟩
    rcases hfF with ⟨j, hj, hfj⟩
    have hj_mem : (0, j) ∈ (fixSwap j).support := by simp [fixSwap]
    rw [hfj, mem_support_liftCycle] at hj_mem
    rcases hj_mem with ⟨_, hjc⟩ | ⟨h01, _⟩
    · have hjσ : j ∈ σ.support :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr ⟨c, hc, hjc⟩
      exact (Finset.mem_compl.mp hj) hjσ
    · exact absurd h01 (by decide : (0 : Fin 2) = 1 → False)
  have hpair_all : (↑(sC ∪ sF) : Set (Equiv.Perm (Fin 2 × Fin p))).Pairwise Equiv.Perm.Disjoint := by
    intro f hf g hg hfg
    rw [Equiv.Perm.disjoint_iff_eq_or_eq]
    intro x
    by_cases hfx : f x = x
    · exact Or.inl hfx
    · right
      have hf_supp : x ∈ f.support := Equiv.Perm.mem_support.mpr hfx
      rw [Finset.mem_coe, Finset.mem_union] at hf hg
      rcases hf with hf | hf <;> rcases hg with hg | hg
      · rw [Finset.mem_image] at hf hg
        rcases hf with ⟨c1, hc1, rfl⟩
        rcases hg with ⟨c2, hc2, rfl⟩
        have hcne : c1 ≠ c2 := fun h => hfg (by rw [h])
        have hcd := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc1 hc2 hcne
        rw [mem_support_liftCycle] at hf_supp
        by_contra hgx
        have hg_supp : x ∈ (liftCycle rows c2).support := Equiv.Perm.mem_support.mpr hgx
        rw [mem_support_liftCycle] at hg_supp
        rcases x with ⟨i, k⟩
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · rcases hf_supp with ⟨_, hf_supp⟩ | ⟨h01, _⟩
          · rcases hg_supp with ⟨_, hg_supp⟩ | ⟨h01, _⟩
            · rcases hcd k with h | h
              · exact Equiv.Perm.mem_support.mp hf_supp h
              · exact Equiv.Perm.mem_support.mp hg_supp h
            · exact absurd h01 (by decide : (0 : Fin 2) = 1 → False)
          · exact absurd h01 (by decide : (0 : Fin 2) = 1 → False)
        · rcases hf_supp with ⟨h10, _⟩ | ⟨_, hf_supp⟩
          · exact absurd h10 (by decide : (1 : Fin 2) = 0 → False)
          · rcases hg_supp with ⟨h10, _⟩ | ⟨_, hg_supp⟩
            · exact absurd h10 (by decide : (1 : Fin 2) = 0 → False)
            · rcases hcd ((rows 1).symm k) with h | h
              · exact Equiv.Perm.mem_support.mp hf_supp h
              · exact Equiv.Perm.mem_support.mp hg_supp h
      · rw [Finset.mem_image] at hf hg
        rcases hf with ⟨c, hc, rfl⟩
        rcases hg with ⟨j, hj, rfl⟩
        rw [mem_support_liftCycle] at hf_supp
        by_contra hgx
        have hg_supp : x ∈ (fixSwap j).support := Equiv.Perm.mem_support.mpr hgx
        simp only [fixSwap, Equiv.Perm.mem_support, Equiv.swap_apply_def] at hg_supp
        split_ifs at hg_supp with h1 h2
        · subst h1
          rcases hf_supp with ⟨_, hf_supp⟩ | ⟨h01, _⟩
          · exact (Finset.mem_compl.mp hj)
              (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr ⟨c, hc, hf_supp⟩)
          · exact absurd h01 (by decide : (0 : Fin 2) = 1 → False)
        · subst h2
          rcases hf_supp with ⟨h10, _⟩ | ⟨_, hf_supp⟩
          · exact absurd h10 (by decide : (1 : Fin 2) = 0 → False)
          · simp only [Equiv.symm_apply_apply] at hf_supp
            exact (Finset.mem_compl.mp hj)
              (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr ⟨c, hc, hf_supp⟩)
        · exact hg_supp rfl
      · rw [Finset.mem_image] at hf hg
        rcases hf with ⟨j, hj, rfl⟩
        rcases hg with ⟨c, hc, rfl⟩
        simp only [fixSwap, Equiv.Perm.mem_support, Equiv.swap_apply_def] at hf_supp
        by_contra hgx
        have hg_supp : x ∈ (liftCycle rows c).support := Equiv.Perm.mem_support.mpr hgx
        rw [mem_support_liftCycle] at hg_supp
        split_ifs at hf_supp with h1 h2
        · subst h1
          rcases hg_supp with ⟨_, hg_supp⟩ | ⟨h01, _⟩
          · exact (Finset.mem_compl.mp hj)
              (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr ⟨c, hc, hg_supp⟩)
          · exact absurd h01 (by decide : (0 : Fin 2) = 1 → False)
        · subst h2
          rcases hg_supp with ⟨h10, _⟩ | ⟨_, hg_supp⟩
          · exact absurd h10 (by decide : (1 : Fin 2) = 0 → False)
          · simp only [Equiv.symm_apply_apply] at hg_supp
            exact (Finset.mem_compl.mp hj)
              (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr ⟨c, hc, hg_supp⟩)
        · exact hf_supp rfl
      · rw [Finset.mem_image] at hf hg
        rcases hf with ⟨j1, _, rfl⟩
        rcases hg with ⟨j2, _, rfl⟩
        have hjne : j1 ≠ j2 := fun h => hfg (by rw [h])
        by_contra hgx
        have hg_supp : x ∈ (fixSwap j2).support := Equiv.Perm.mem_support.mpr hgx
        simp only [fixSwap, Equiv.Perm.mem_support, Equiv.swap_apply_def] at hf_supp hg_supp
        split_ifs at hf_supp with h1 h2 <;> split_ifs at hg_supp with g1 g2
        · exact hjne ((Prod.ext_iff.mp (h1.symm.trans g1)).2)
        · exact absurd (Prod.ext_iff.mp (h1.symm.trans g2)).1 (by decide : (0 : Fin 2) = 1 → False)
        · exact hg_supp rfl
        · exact absurd (Prod.ext_iff.mp (h2.symm.trans g1)).1 (by decide : (1 : Fin 2) = 0 → False)
        · exact hjne ((rows 1).injective (Prod.ext_iff.mp (h2.symm.trans g2)).2)
        · exact hg_supp rfl
        · exact hf_supp rfl
        · exact hf_supp rfl
        · exact hf_supp rfl
  have hcyc_all : ∀ f ∈ sC ∪ sF, f.IsCycle := by
    intro f hf
    rw [Finset.mem_union] at hf
    rcases hf with hf | hf
    · rw [Finset.mem_image] at hf
      rcases hf with ⟨c, hc, rfl⟩
      exact isCycle_liftCycle rows c (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    · rw [Finset.mem_image] at hf
      rcases hf with ⟨j, _, rfl⟩
      exact Equiv.Perm.IsSwap.isCycle
        ⟨(0, j), (1, rows 1 j), fun h => absurd (Prod.ext_iff.mp h).1 (by decide : (0 : Fin 2) = 1 → False), rfl⟩
  have hcomm : (↑(sC ∪ sF) : Set (Equiv.Perm (Fin 2 × Fin p))).Pairwise Commute :=
    fun _ hf _ hg hfg => (hpair_all hf hg hfg).commute
  have hprod : (sC ∪ sF).noncommProd id hcomm = π := by
    have hfix : ∀ (T : Finset (Equiv.Perm (Fin 2 × Fin p)))
        (hT : (↑T : Set (Equiv.Perm (Fin 2 × Fin p))).Pairwise Commute)
        (x : Fin 2 × Fin p), (∀ g ∈ T, g x = x) → (T.noncommProd id hT) x = x := by
      intro T hT x hx
      revert hT
      induction T using Finset.induction_on with
      | empty =>
        intro hT
        rw [Finset.noncommProd_empty]
        rfl
      | @insert a T' ha ih =>
        intro hT
        have hT' : (↑T' : Set (Equiv.Perm (Fin 2 × Fin p))).Pairwise Commute :=
          fun u hu v hv => hT (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv)
        rw [Finset.noncommProd_insert_of_notMem' (s := T') (a := a) (f := id) (comm := hT) (ha := ha),
          Equiv.Perm.mul_apply, id_eq, hx a (Finset.mem_insert_self a T')]
        exact ih (fun g hg => hx g (Finset.mem_insert_of_mem hg)) hT'
    have hcomm_left : ∀ (T : Finset (Equiv.Perm (Fin 2 × Fin p)))
        (hT : (↑T : Set (Equiv.Perm (Fin 2 × Fin p))).Pairwise Commute)
        (u : Equiv.Perm (Fin 2 × Fin p)), (∀ g ∈ T, Commute u g) →
        T.noncommProd id hT * u = u * T.noncommProd id hT := by
      intro T hT u hu
      revert hT
      induction T using Finset.induction_on with
      | empty => intro hT; rw [Finset.noncommProd_empty, one_mul, mul_one]
      | @insert a T' ha ih =>
        intro hT
        have hT' : (↑T' : Set (Equiv.Perm (Fin 2 × Fin p))).Pairwise Commute :=
          fun s hs t ht => hT (Finset.mem_insert_of_mem hs) (Finset.mem_insert_of_mem ht)
        rw [Finset.noncommProd_insert_of_notMem' (s := T') (a := a) (f := id) (comm := hT) (ha := ha),
          id_eq, mul_assoc, (hu a (Finset.mem_insert_self a T')).symm.eq, ← mul_assoc,
          ih (fun g hg => hu g (Finset.mem_insert_of_mem hg)) hT', mul_assoc]
    have hprod_eval : ∀ (f0 : Equiv.Perm (Fin 2 × Fin p)) (hf0 : f0 ∈ sC ∪ sF)
        (x : Fin 2 × Fin p) (hother : ∀ g ∈ sC ∪ sF, g ≠ f0 → g x = x),
        ((sC ∪ sF).noncommProd id hcomm) x = f0 x := by
      intro f0 hf0 x hother
      have hT' : (↑((sC ∪ sF).erase f0) : Set (Equiv.Perm (Fin 2 × Fin p))).Pairwise Commute :=
        fun u hu v hv => hcomm (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
      have hins : insert f0 ((sC ∪ sF).erase f0) = sC ∪ sF := Finset.insert_erase hf0
      have hcomm_ins : (↑(insert f0 ((sC ∪ sF).erase f0)) :
          Set (Equiv.Perm (Fin 2 × Fin p))).Pairwise Commute := by
        simpa [hins] using hcomm
      have hcongr : ∀ {S1 S2 : Finset (Equiv.Perm (Fin 2 × Fin p))} (hS : S1 = S2) c1 c2,
          S1.noncommProd id c1 = S2.noncommProd id c2 := by
        rintro _ _ rfl _ _
        rfl
      have hdecomp : (sC ∪ sF).noncommProd id hcomm =
          f0 * ((sC ∪ sF).erase f0).noncommProd id hT' := by
        rw [hcongr hins.symm hcomm hcomm_ins,
          Finset.noncommProd_insert_of_notMem' (s := (sC ∪ sF).erase f0) (a := f0) (f := id)
            (comm := hcomm_ins) (ha := Finset.notMem_erase f0 (sC ∪ sF)), id_eq]
        exact (hcomm_left ((sC ∪ sF).erase f0) _ f0
          (fun g hg => hcomm hf0 (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg).symm)).trans
          rfl
      rw [hdecomp, Equiv.Perm.mul_apply,
        hfix ((sC ∪ sF).erase f0) hT' x (fun g hg => hother g (Finset.mem_of_mem_erase hg)
          (Finset.ne_of_mem_erase hg))]
    refine Equiv.Perm.ext fun x => ?_
    rcases x with ⟨i, k⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · by_cases hk : k ∈ σ.support
      · let c := σ.cycleOf k
        have hc : c ∈ σ.cycleFactorsFinset :=
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hk
        have hf0 : liftCycle rows c ∈ sC ∪ sF :=
          Finset.mem_union_left sF (Finset.mem_image_of_mem _ hc)
        have hkc : k ∈ c.support := by
          rw [Equiv.Perm.mem_support] at hk ⊢
          simpa [c, Equiv.Perm.cycleOf_apply_self] using hk
        rw [hprod_eval (liftCycle rows c) hf0 (0, k) (fun g hg hne => by
          have hd := hpair_all hg hf0 hne
          rw [Equiv.Perm.disjoint_iff_eq_or_eq] at hd
          rcases hd (0, k) with hgfix | hf0fix
          · exact hgfix
          · exfalso
            have h0 : liftCycle rows c (0, k) = (1, rows 1 k) := by
              simp only [liftCycle, Equiv.coe_fn_mk, if_true, if_pos hkc]
            rw [h0] at hf0fix
            exact absurd (Prod.ext_iff.mp hf0fix).1 (by decide : (1 : Fin 2) = 0 → False))]
        rw [hπ0]
        simp only [liftCycle, Equiv.coe_fn_mk, if_true, if_pos hkc]
      · have hf0 : fixSwap k ∈ sC ∪ sF :=
          Finset.mem_union_right sC (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hk))
        rw [hprod_eval (fixSwap k) hf0 (0, k) (fun g hg hne => by
          have hd := hpair_all hg hf0 hne
          rw [Equiv.Perm.disjoint_iff_eq_or_eq] at hd
          rcases hd (0, k) with hgfix | hf0fix
          · exact hgfix
          · exfalso
            have h0 : fixSwap k (0, k) = (1, rows 1 k) := by simp [fixSwap]
            rw [h0] at hf0fix
            exact absurd (Prod.ext_iff.mp hf0fix).1 (by decide : (1 : Fin 2) = 0 → False))]
        simp [fixSwap, hπ0]
    · let j := (rows 1).symm k
      by_cases hj : j ∈ σ.support
      · let c := σ.cycleOf j
        have hc : c ∈ σ.cycleFactorsFinset :=
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hj
        have hf0 : liftCycle rows c ∈ sC ∪ sF :=
          Finset.mem_union_left sF (Finset.mem_image_of_mem _ hc)
        have hjc : j ∈ c.support := by
          rw [Equiv.Perm.mem_support] at hj ⊢
          simpa [c, Equiv.Perm.cycleOf_apply_self] using hj
        rw [hprod_eval (liftCycle rows c) hf0 (1, k) (fun g hg hne => by
          have hd := hpair_all hg hf0 hne
          rw [Equiv.Perm.disjoint_iff_eq_or_eq] at hd
          rcases hd (1, k) with hgfix | hf0fix
          · exact hgfix
          · exfalso
            have h1 : liftCycle rows c (1, k) = (0, c j) := by
              simp only [liftCycle, Equiv.coe_fn_mk, if_neg (by decide : (1 : Fin 2) ≠ 0),
                show (rows 1).symm k = j from rfl, if_pos hjc]
            rw [h1] at hf0fix
            exact absurd (Prod.ext_iff.mp hf0fix).1 (by decide : (0 : Fin 2) = 1 → False))]
        have hcj : c j = σ j := Equiv.Perm.cycleOf_apply_self σ j
        have hσj : σ j = rows 0 k := by simp [σ, j]
        rw [hπ1]
        simp only [liftCycle, Equiv.coe_fn_mk, if_neg (by decide : (1 : Fin 2) ≠ 0),
          show (rows 1).symm k = j from rfl, if_pos hjc, hcj, hσj]
      · have hf0 : fixSwap j ∈ sC ∪ sF :=
          Finset.mem_union_right sC (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hj))
        rw [hprod_eval (fixSwap j) hf0 (1, k) (fun g hg hne => by
          have hd := hpair_all hg hf0 hne
          rw [Equiv.Perm.disjoint_iff_eq_or_eq] at hd
          rcases hd (1, k) with hgfix | hf0fix
          · exact hgfix
          · exfalso
            have h1 : fixSwap j (1, k) = (0, j) := by
              simp [fixSwap, j, Equiv.swap_apply_right]
            rw [h1] at hf0fix
            exact absurd (Prod.ext_iff.mp hf0fix).1 (by decide : (0 : Fin 2) = 1 → False))]
        have hj_fix : σ j = j := Equiv.Perm.notMem_support.mp hj
        have hσj : σ j = rows 0 k := by simp [σ, j]
        have hjk : fixSwap j (1, k) = (0, j) := by
          simp [fixSwap, j, Equiv.swap_apply_right]
        rw [hjk, hπ1, ← hσj, hj_fix]
  have hcyc_eq := Equiv.Perm.cycleType_eq' (sC ∪ sF) hcyc_all hpair_all hprod
  have hunion_val : (sC ∪ sF).val = sC.val + sF.val := by
    have heq : sC ∪ sF = sC.disjUnion sF hdisjCF := (Finset.disjUnion_eq_union sC sF hdisjCF).symm
    rw [heq, Finset.disjUnion_val]
  rw [hπ_parts, hcyc_eq, hunion_val, Multiset.map_add]
  have hsC_map : Multiset.map (Finset.card ∘ Equiv.Perm.support) sC.val =
      σ.cycleType.map (fun len => 2 * len) := by
    have hsC_val : sC.val = σ.cycleFactorsFinset.val.map (liftCycle rows) := by
      have hnodup : (σ.cycleFactorsFinset.val.map (liftCycle rows)).Nodup :=
        σ.cycleFactorsFinset.nodup.map_on (fun a ha b hb h => hinjC a ha b hb h)
      simpa [sC, Finset.image_val] using hnodup.dedup
    rw [hsC_val, Equiv.Perm.cycleType_def, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ => ?_
    exact card_support_liftCycle rows c
  have hsF_map : Multiset.map (Finset.card ∘ Equiv.Perm.support) sF.val =
      Multiset.replicate (p - σ.support.card) 2 := by
    have hsF_val : sF.val = (σ.supportᶜ).val.map fixSwap := by
      have hnodup : ((σ.supportᶜ).val.map fixSwap).Nodup :=
        (σ.supportᶜ).nodup.map hinjF
      simpa [sF, Finset.image_val] using hnodup.dedup
    have hcard_compl : (σ.supportᶜ).card = p - σ.support.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [hsF_val, Multiset.map_map, ← hcard_compl, ← Finset.card_val]
    have hconst : Multiset.map ((Finset.card ∘ Equiv.Perm.support) ∘ fixSwap) (σ.supportᶜ).val =
        Multiset.map (fun _ => 2) (σ.supportᶜ).val := by
      refine Multiset.map_congr rfl fun j _ => ?_
      dsimp only [Function.comp_apply, fixSwap]
      exact Equiv.Perm.card_support_swap
        (fun h => absurd (Prod.ext_iff.mp h).1 (by decide : (0 : Fin 2) = 1 → False))
    rw [hconst, Multiset.map_const']
  rw [hsC_map, hsF_map, Equiv.Perm.parts_partition, Multiset.map_add, Multiset.map_replicate,
    Fintype.card_fin]

end TwoRows

end OMA.S_mo_254756_Proof

/-- Proof of all three parts of `OMA.S_mo_254756.main`:
1. The genus-cycle-orbit Euler relation via induction on `σ.support.card` and transposition splits/merges;
2. Doubling of cycle lengths for two rows with `swapColumns p`;
3. Two pairs of 3-cycles on `Fin 3` yielding `{6}` vs `{2, 2, 2}` in the product. -/
theorem OMA.solution : type_of% @OMA.S_mo_254756.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q rows cols
    obtain ⟨g, hg⟩ := OMA.S_mo_254756_Proof.euler_perm_gen
      (columnPerm cols) (Fintype.card (Fin q × Fin p)) (rowPerm rows) (Finset.card_le_univ _)
    refine ⟨g, ?_⟩
    unfold OMA.S_mo_254756_Proof.orbitRel at hg
    simpa [cycleCount, orbitCount, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using hg
  · intro p rows
    exact OMA.S_mo_254756_Proof.twoRows_parts rows
  · let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hc3_cyc : c3.IsCycle := by
      refine ⟨0, by decide, fun y _ => ?_⟩
      fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
    have hc3_sq_cyc : (c3 * c3).IsCycle := by
      refine ⟨0, by decide, fun y _ => ?_⟩
      fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    have hc3_supp : c3.support.card = 3 := by decide
    have hc3_inv_supp : c3⁻¹.support.card = 3 := by decide
    have hc3_sq_supp : (c3 * c3).support.card = 3 := by decide
    have hc3_parts : c3.partition.parts = {3} := by
      rw [Equiv.Perm.parts_partition, hc3_cyc.cycleType, hc3_supp, Fintype.card_fin,
        Nat.sub_self, Multiset.replicate_zero, add_zero]
    have hc3_inv_parts : c3⁻¹.partition.parts = {3} := by
      rw [Equiv.Perm.parts_partition, hc3_cyc.inv.cycleType, hc3_inv_supp, Fintype.card_fin,
        Nat.sub_self, Multiset.replicate_zero, add_zero]
    have hc3_sq_parts : (c3 * c3).partition.parts = {3} := by
      rw [Equiv.Perm.parts_partition, hc3_sq_cyc.cycleType, hc3_sq_supp, Fintype.card_fin,
        Nat.sub_self, Multiset.replicate_zero, add_zero]
    refine ⟨fun _ => c3, fun i => if i = 0 then c3 else c3⁻¹, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hc3_parts, hc3_inv_parts]
    · rw [OMA.S_mo_254756_Proof.twoRows_parts, hc3_sq_parts]
      simp
    · rw [OMA.S_mo_254756_Proof.twoRows_parts]
      have hid : (if (0 : Fin 2) = 0 then c3 else c3⁻¹) *
          (if (1 : Fin 2) = 0 then c3 else c3⁻¹) = 1 := by simp
      rw [hid, Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one,
        Finset.card_empty, Fintype.card_fin, Nat.sub_zero, zero_add,
        Multiset.map_replicate, mul_one]
