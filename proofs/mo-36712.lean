import OMAStatements.S_mo_36712

/-!
# The fixed-point obstruction for a conjugate character quotient

We prove that a continuous finite-order character χ of a profinite abelian group A with
continuous involution c is of the form a ↦ ψ(c a) / ψ(a) for a locally constant character ψ
if and only if χ vanishes on the fixed-point subgroup of c. The forward direction is immediate;
for the converse, χ factors through a ↦ c a / a onto a compact subgroup D with open kernel,
descends to a finite abelian quotient via an open normal subgroup, and extends to the full
quotient using divisibility of (AlgebraicClosure ℚ)ˣ.
-/

namespace OMA.mo_36712

open OMA.S_mo_36712

lemma exists_pow_eq (r : Roots) {m : ℕ} (hm : 0 < m) : ∃ u : Roots, u ^ m = r := by
  let P : Polynomial (AlgebraicClosure ℚ) :=
    Polynomial.X ^ m - Polynomial.C (r : AlgebraicClosure ℚ)
  have hdeg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hdeg_ne : P.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg_ne
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hα
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hα
    exact r.ne_zero hα.symm
  refine ⟨Units.mk0 α hα_ne, ?_⟩
  ext
  simpa using hα

lemma extend_finite_char_aux {Q : Type} [CommGroup Q] [Fintype Q] :
    ∀ k : ℕ, ∀ (H : Subgroup Q) [DecidablePred (· ∈ H)],
      Fintype.card Q - Fintype.card H ≤ k →
      ∀ f : H →* Roots, ∃ g : Q →* Roots, ∀ x : H, g x.1 = f x := by
  classical
  intro k
  induction k with
  | zero =>
      intro H _ hk f
      have hcard : Fintype.card Q ≤ Fintype.card H := by omega
      have htop : H = ⊤ := by
        rw [eq_top_iff]
        intro q _
        have hsurj : Function.Surjective (Subtype.val : H → Q) :=
          (Fintype.bijective_iff_injective_and_card (Subtype.val : H → Q)).mpr
            ⟨Subtype.coe_injective, le_antisymm
              (Fintype.card_le_of_injective _ Subtype.coe_injective) hcard⟩ |>.2
        obtain ⟨x, hx⟩ := hsurj q
        rw [← hx]
        exact x.2
      refine ⟨{
        toFun := fun q => f ⟨q, htop ▸ Subgroup.mem_top q⟩
        map_one' := by
          rw [show (⟨(1 : Q), htop ▸ Subgroup.mem_top 1⟩ : H) = 1 from rfl, f.map_one]
        map_mul' := fun a b => by
          rw [show (⟨a * b, htop ▸ Subgroup.mem_top (a * b)⟩ : H) =
            ⟨a, htop ▸ Subgroup.mem_top a⟩ * ⟨b, htop ▸ Subgroup.mem_top b⟩ from rfl,
            f.map_mul]
      }, fun x => rfl⟩
  | succ k ih =>
      intro H _ hk f
      by_cases htop : H = ⊤
      · refine ⟨{
          toFun := fun q => f ⟨q, htop ▸ Subgroup.mem_top q⟩
          map_one' := by
            rw [show (⟨(1 : Q), htop ▸ Subgroup.mem_top 1⟩ : H) = 1 from rfl, f.map_one]
          map_mul' := fun a b => by
            rw [show (⟨a * b, htop ▸ Subgroup.mem_top (a * b)⟩ : H) =
              ⟨a, htop ▸ Subgroup.mem_top a⟩ * ⟨b, htop ▸ Subgroup.mem_top b⟩ from rfl,
              f.map_mul]
        }, fun x => rfl⟩
      · have hex : ∃ z : Q, z ∉ H := by
          by_contra h_all
          push Not at h_all
          exact htop (eq_top_iff.mpr fun z _ => h_all z)
        obtain ⟨z, hz⟩ := hex
        let m : ℕ := orderOf (QuotientGroup.mk z : Q ⧸ H)
        have hm_pos : 0 < m := orderOf_pos _
        have hzm_mem : z ^ m ∈ H := by
          rw [← QuotientGroup.eq_one_iff]
          change (QuotientGroup.mk z : Q ⧸ H) ^ m = 1
          exact pow_orderOf_eq_one _
        have hzk_iff : ∀ t : ℤ, z ^ t ∈ H ↔ (m : ℤ) ∣ t := by
          intro t
          rw [← QuotientGroup.eq_one_iff]
          change (QuotientGroup.mk z : Q ⧸ H) ^ t = 1 ↔ (m : ℤ) ∣ t
          exact (orderOf_dvd_iff_zpow_eq_one).symm
        obtain ⟨u, hu⟩ := exists_pow_eq (f ⟨z ^ m, hzm_mem⟩) hm_pos
        let H' : Subgroup Q := H ⊔ Subgroup.zpowers z
        have hH_le : H ≤ H' := le_sup_left
        have h_decomp : ∀ y : H', ∃ (h : H) (t : ℤ), h.1 * z ^ t = y.1 := by
          intro ⟨y, hy⟩
          rw [Subgroup.mem_sup] at hy
          obtain ⟨a, ha, b, hb, hab⟩ := hy
          rw [Subgroup.mem_zpowers_iff] at hb
          obtain ⟨t, ht⟩ := hb
          exact ⟨⟨a, ha⟩, t, by simpa [ht] using hab⟩
        have h_well : ∀ (h₁ h₂ : H) (t₁ t₂ : ℤ),
            h₁.1 * z ^ t₁ = h₂.1 * z ^ t₂ → f h₁ * u ^ t₁ = f h₂ * u ^ t₂ := by
          intro h₁ h₂ t₁ t₂ heq
          have hz_eq : z ^ (t₁ - t₂) = h₁.1⁻¹ * h₂.1 := by
            rw [zpow_sub]
            calc z ^ t₁ * (z ^ t₂)⁻¹
                = h₁.1⁻¹ * (h₁.1 * z ^ t₁) * (z ^ t₂)⁻¹ := by group
              _ = h₁.1⁻¹ * (h₂.1 * z ^ t₂) * (z ^ t₂)⁻¹ := by rw [heq]
              _ = h₁.1⁻¹ * h₂.1 := by group
          have hz_mem : z ^ (t₁ - t₂) ∈ H := by
            rw [hz_eq]
            exact H.mul_mem (H.inv_mem h₁.2) h₂.2
          obtain ⟨q, hq⟩ := (hzk_iff (t₁ - t₂)).mp hz_mem
          have h_elt : (⟨z ^ m, hzm_mem⟩ : H) ^ q = h₁⁻¹ * h₂ := by
            ext
            simp only [Subgroup.coe_zpow, Subgroup.coe_mul, InvMemClass.coe_inv]
            rw [← zpow_natCast, ← zpow_mul, ← hq, hz_eq]
          have h_pow : f h₁⁻¹ * f h₂ = u ^ (t₁ - t₂) := by
            calc f h₁⁻¹ * f h₂
                = f (h₁⁻¹ * h₂) := (f.map_mul _ _).symm
              _ = f ((⟨z ^ m, hzm_mem⟩ : H) ^ q) := by rw [h_elt]
              _ = (f ⟨z ^ m, hzm_mem⟩) ^ q := f.map_zpow _ _
              _ = (u ^ m) ^ q := by rw [hu]
              _ = u ^ ((m : ℤ) * q) := by rw [← zpow_natCast, ← zpow_mul]
              _ = u ^ (t₁ - t₂) := by rw [hq]
          rw [map_inv] at h_pow
          have h_pow' : f h₂ = f h₁ * u ^ (t₁ - t₂) := by
            calc f h₂ = f h₁ * ((f h₁)⁻¹ * f h₂) := by group
              _ = f h₁ * u ^ (t₁ - t₂) := by rw [h_pow]
          rw [h_pow', zpow_sub]
          group
        let getH : H' → H := fun y => Classical.choose (h_decomp y)
        let getT : H' → ℤ := fun y => Classical.choose (Classical.choose_spec (h_decomp y))
        have hget : ∀ y : H', (getH y).1 * z ^ getT y = y.1 := fun y =>
          Classical.choose_spec (Classical.choose_spec (h_decomp y))
        let f' : H' →* Roots :=
          { toFun := fun y => f (getH y) * u ^ getT y
            map_one' := by
              have hw := h_well (getH 1) 1 (getT 1) 0 (by simpa using hget 1)
              simpa using hw
            map_mul' := fun y₁ y₂ => by
              have hs1 := hget y₁
              have hs2 := hget y₂
              have hs12 := hget (y₁ * y₂)
              have heq : (getH (y₁ * y₂)).1 * z ^ getT (y₁ * y₂) =
                  (getH y₁ * getH y₂).1 * z ^ (getT y₁ + getT y₂) := by
                calc (getH (y₁ * y₂)).1 * z ^ getT (y₁ * y₂) = (y₁ * y₂).1 := hs12
                  _ = y₁.1 * y₂.1 := rfl
                  _ = ((getH y₁).1 * z ^ getT y₁) * ((getH y₂).1 * z ^ getT y₂) := by
                      rw [hs1, hs2]
                  _ = (getH y₁ * getH y₂).1 * z ^ (getT y₁ + getT y₂) := by
                      rw [Subgroup.coe_mul, zpow_add]
                      exact mul_mul_mul_comm _ _ _ _
              have hw := h_well (getH (y₁ * y₂)) (getH y₁ * getH y₂)
                (getT (y₁ * y₂)) (getT y₁ + getT y₂) heq
              rw [hw, f.map_mul, zpow_add]
              exact mul_mul_mul_comm _ _ _ _ }
        have hf'_ext : ∀ x : H, f' ⟨x.1, hH_le x.2⟩ = f x := by
          intro x
          dsimp [f']
          have hw := h_well (getH ⟨x.1, hH_le x.2⟩) x (getT ⟨x.1, hH_le x.2⟩) 0
            (by simpa using hget ⟨x.1, hH_le x.2⟩)
          simpa using hw
        have hz_H' : z ∈ H' := Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
        have h_not_mem : (⟨z, hz_H'⟩ : H') ∉ Set.range (Subgroup.inclusion hH_le) := by
          rintro ⟨x, hx⟩
          have hx' : x.1 = z := congrArg Subtype.val hx
          exact hz (hx' ▸ x.2)
        have h_card_lt : Fintype.card H < Fintype.card H' :=
          Fintype.card_lt_of_injective_of_notMem (Subgroup.inclusion hH_le)
            (Subgroup.inclusion_injective hH_le) h_not_mem
        have h_card_le : Fintype.card H' ≤ Fintype.card Q :=
          Fintype.card_le_of_injective Subtype.val Subtype.coe_injective
        have hk' : Fintype.card Q - Fintype.card H' ≤ k := by omega
        obtain ⟨g, hg⟩ := ih H' hk' f'
        refine ⟨g, fun x => ?_⟩
        rw [← hf'_ext x]
        exact hg ⟨x.1, hH_le x.2⟩

lemma extend_finite_char {Q : Type} [CommGroup Q] [Finite Q] (H : Subgroup Q)
    (f : H →* Roots) : ∃ g : Q →* Roots, ∀ x : H, g x.1 = f x := by
  classical
  have := Fintype.ofFinite Q
  exact extend_finite_char_aux (Fintype.card Q - Fintype.card H) H le_rfl f

end OMA.mo_36712

theorem OMA.solution : type_of% @OMA.S_mo_36712.main := by
  intro A _ _ _ _ _ _ c hc_cont hc_inv χ hχ_open
  constructor
  · rintro ⟨ψ, _, hψ⟩ a ha
    rw [hψ a, ha, div_eq_mul_inv, mul_inv_cancel]
  · intro hfix
    let d : A →* A :=
      { toFun := fun a => c a / a
        map_one' := by simp
        map_mul' := fun a b => by
          rw [map_mul, mul_div_mul_comm] }
    have hd_cont : Continuous d := by
      change Continuous (fun a => c a / a)
      fun_prop
    let D : Subgroup A := d.range
    have h_well : ∀ a₁ a₂ : A, d a₁ = d a₂ → χ a₁ = χ a₂ := by
      intro a₁ a₂ hd
      have hca : c (a₁ / a₂) = a₁ / a₂ := by
        have hd12 : c a₁ / a₁ = c a₂ / a₂ := hd
        rw [map_div]
        calc c a₁ / c a₂ = (c a₁ / a₁) * a₁ / c a₂ := by
              rw [div_mul_cancel]
          _ = (c a₂ / a₂) * a₁ / c a₂ := by rw [hd12]
          _ = a₁ / a₂ := by
              rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
              calc c a₂ * a₂⁻¹ * a₁ * (c a₂)⁻¹
                  = (a₁ * a₂⁻¹) * (c a₂ * (c a₂)⁻¹) := by ac_rfl
                _ = a₁ * a₂⁻¹ := by rw [mul_inv_cancel, mul_one]
      have h1 : χ (a₁ / a₂) = 1 := hfix (a₁ / a₂) hca
      rw [map_div, div_eq_one] at h1
      exact h1
    let φ : D →* OMA.S_mo_36712.Roots :=
      { toFun := fun x => χ (Classical.choose x.2)
        map_one' := by
          have hs : d (Classical.choose (1 : D).2) = d 1 := by
            simpa using Classical.choose_spec (1 : D).2
          rw [h_well _ 1 hs, map_one]
        map_mul' := fun x y => by
          have hsx := Classical.choose_spec x.2
          have hsy := Classical.choose_spec y.2
          have hsxy := Classical.choose_spec (x * y).2
          have heq : d (Classical.choose (x * y).2) =
              d (Classical.choose x.2 * Classical.choose y.2) := by
            rw [map_mul, hsx, hsy, hsxy]; rfl
          rw [h_well _ _ heq, map_mul] }
    have hφ_apply : ∀ a : A, φ ⟨d a, ⟨a, rfl⟩⟩ = χ a := by
      intro a
      dsimp [φ]
      exact h_well _ a (Classical.choose_spec (⟨d a, ⟨a, rfl⟩⟩ : D).2)
    have h_ker_eq : (φ.ker : Set D) = Subtype.val ⁻¹' (d '' (χ.ker : Set A)ᶜ)ᶜ := by
      ext ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := hx
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, hφ_apply a, Set.mem_preimage,
        Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
      constructor
      · intro hχa b hb hdb
        exact hb (by rw [h_well b a hdb]; exact hχa)
      · intro h_all
        by_contra hne
        exact h_all a hne rfl
    have h_im_closed : IsClosed (d '' (χ.ker : Set A)ᶜ) := by
      have h_closed_ker : IsClosed (χ.ker : Set A)ᶜ := hχ_open.isClosed_compl
      exact (h_closed_ker.isCompact.image hd_cont).isClosed
    have hφ_ker_open : IsOpen (φ.ker : Set D) := by
      rw [h_ker_eq]
      exact h_im_closed.isOpen_compl.preimage continuous_subtype_val
    obtain ⟨V, hV_open, hV_pre⟩ := isOpen_induced_iff.mp hφ_ker_open
    have h1V : (1 : A) ∈ V := by
      have h1_mem : (1 : D) ∈ (φ.ker : Set D) := φ.ker.one_mem
      rw [← hV_pre] at h1_mem
      exact h1_mem
    obtain ⟨U, hUV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV_open h1V
    let q : A →* A ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
    have : Finite (A ⧸ U.toSubgroup) := inferInstance
    let DQ : Subgroup (A ⧸ U.toSubgroup) := D.map q
    have h_well_q : ∀ x₁ x₂ : D, q x₁.1 = q x₂.1 → φ x₁ = φ x₂ := by
      intro x₁ x₂ hq
      have hq' : q (x₁ / x₂).1 = 1 := by
        change q (x₁.1 / x₂.1) = 1
        rw [map_div, hq, div_eq_mul_inv, mul_inv_cancel]
      have h_mem_U : (x₁ / x₂).1 ∈ U.toSubgroup := (QuotientGroup.eq_one_iff _).mp hq'
      have h_mem_V : (x₁ / x₂).1 ∈ V := hUV h_mem_U
      have h_mem_ker : x₁ / x₂ ∈ (φ.ker : Set D) := by
        rw [← hV_pre]
        exact h_mem_V
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_div, div_eq_one] at h_mem_ker
      exact h_mem_ker
    have hDQ_mem : ∀ y : DQ, ∃ x : D, q x.1 = y.1 := by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    let φbar : DQ →* OMA.S_mo_36712.Roots :=
      { toFun := fun y => φ (Classical.choose (hDQ_mem y))
        map_one' := by
          have hs : q (Classical.choose (hDQ_mem 1)).1 = q (1 : D).1 := by
            simpa using Classical.choose_spec (hDQ_mem 1)
          rw [h_well_q _ 1 hs, map_one]
        map_mul' := fun y₁ y₂ => by
          have hs1 := Classical.choose_spec (hDQ_mem y₁)
          have hs2 := Classical.choose_spec (hDQ_mem y₂)
          have hs12 := Classical.choose_spec (hDQ_mem (y₁ * y₂))
          have heq : q (Classical.choose (hDQ_mem (y₁ * y₂))).1 =
              q (Classical.choose (hDQ_mem y₁) * Classical.choose (hDQ_mem y₂)).1 := by
            change q (Classical.choose (hDQ_mem (y₁ * y₂))).1 =
              q ((Classical.choose (hDQ_mem y₁)).1 * (Classical.choose (hDQ_mem y₂)).1)
            rw [map_mul, hs1, hs2, hs12]; rfl
          rw [h_well_q _ _ heq, map_mul] }
    have hφbar_apply : ∀ x : D, φbar ⟨q x.1, Subgroup.mem_map_of_mem q x.2⟩ = φ x := by
      intro x
      dsimp [φbar]
      exact h_well_q _ x (Classical.choose_spec (hDQ_mem ⟨q x.1, Subgroup.mem_map_of_mem q x.2⟩))
    obtain ⟨ψbar, hψbar⟩ := OMA.mo_36712.extend_finite_char DQ φbar
    let ψ : A →* OMA.S_mo_36712.Roots := ψbar.comp q
    have hU_le_ker : U.toSubgroup ≤ ψ.ker := by
      intro a ha
      rw [MonoidHom.mem_ker]
      change ψbar (q a) = 1
      have hqa : q a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
      rw [hqa, map_one]
    have hψ_open : IsOpen (ψ.ker : Set A) := Subgroup.isOpen_mono hU_le_ker U.isOpen
    refine ⟨ψ, hψ_open, fun a => ?_⟩
    have h_div : ψ (c a) / ψ a = ψ (d a) := by
      rw [← map_div]
      rfl
    rw [h_div]
    have h_sub := hψbar ⟨q (d a), Subgroup.mem_map_of_mem q ⟨a, rfl⟩⟩
    rw [hφbar_apply ⟨d a, ⟨a, rfl⟩⟩, hφ_apply a] at h_sub
    exact h_sub.symm
