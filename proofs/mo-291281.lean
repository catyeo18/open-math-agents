import OMAStatements.S_mo_291281

/-!
# Proof for MathOverflow 291281

For a Noetherian local ring `R` and prime ideal `p`, let `A = R ⧸ p`, which is a Noetherian local
domain whose maximal ideal pulls back to `maximalIdeal R`. Saying `maximalIdeal R = p ⊔ span {x}`
is equivalent to saying `maximalIdeal A = span {q x}` is principal.
1. Forward direction: if `maximalIdeal A` is principal, `A` is either a field (`π = 0`) or a
   discrete valuation ring (`π ≠ 0`, via Krull's intersection theorem), and in either case `A` is
   integrally closed in `FractionRing A`.
2. Backward direction: if `KrullDimLE 1 A` and `IsIntegrallyClosed A`, then either `maximalIdeal A = ⊥`
   (`x = 0`) or for any nonzero `a ∈ maximalIdeal A`, every prime containing `a` equals
   `maximalIdeal A`, so `(maximalIdeal A)^n ≤ span {a}` for a minimal `n ≥ 1`. Either `n = 1` gives
   `maximalIdeal A = span {a}`, or `b ∈ (maximalIdeal A)^(n-1) \ span {a}` yields `z = b / a` with
   `z * maximalIdeal A ⊆ A` but `z ∉ A`; integral closure forces `z * π` to be a unit for some
   `π ∈ maximalIdeal A`, making `maximalIdeal A = span {π}`.
-/

open IsLocalRing

universe u

namespace OMA.Proof_mo_291281

/-- Forward direction on a Noetherian local domain `A` with principal maximal ideal. -/
private lemma isIntegrallyClosed_of_maximalIdeal_eq_span {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] (π : A) (hπ : maximalIdeal A = Ideal.span {π}) :
    IsIntegrallyClosed A := by
  refine (isIntegrallyClosed_iff (FractionRing A)).mpr fun {z} hz => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) z
  have hb_ne : (b : A) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  by_cases hπ0 : π = 0
  · have hbot : maximalIdeal A = ⊥ := by rw [hπ, hπ0, Ideal.span_singleton_eq_bot.mpr rfl]
    have hb_notMem : (b : A) ∉ maximalIdeal A := by
      rw [hbot, Ideal.mem_bot]
      exact hb_ne
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hb_notMem
    refine ⟨a * ↑u⁻¹, ?_⟩
    apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
    rw [hab, ← map_mul, mul_assoc, ← hu, Units.inv_mul, mul_one]
  · have hpow_factor : ∀ x : A, x ≠ 0 → ∃ n : ℕ, ∃ u : Aˣ, x = π ^ n * u := by
      intro x hx
      have hinf : (⨅ k : ℕ, (Ideal.span ({π} : Set A)) ^ k) = ⊥ := by
        rw [← hπ]
        exact Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) (Ideal.IsMaximal.ne_top inferInstance)
      have hex : ∃ k : ℕ, x ∉ (Ideal.span ({π} : Set A)) ^ k := by
        by_contra h
        push Not at h
        have hxbot : x ∈ (⨅ k : ℕ, (Ideal.span ({π} : Set A)) ^ k) := Ideal.mem_iInf.mpr h
        rw [hinf, Ideal.mem_bot] at hxbot
        exact hx hxbot
      classical
      let k := Nat.find hex
      have hk0 : k ≠ 0 := by
        intro hk
        have hx0 : x ∉ (Ideal.span ({π} : Set A)) ^ k := Nat.find_spec hex
        rw [hk, pow_zero, Ideal.one_eq_top] at hx0
        exact hx0 Submodule.mem_top
      let n := k - 1
      have hn_lt : n < k := by omega
      have hxn : x ∈ (Ideal.span ({π} : Set A)) ^ n := by
        by_contra hnot
        exact absurd (Nat.find_min hex hn_lt) (not_not.mpr hnot)
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxn
      obtain ⟨c, hxc⟩ := hxn
      have hc_notMem : c ∉ maximalIdeal A := by
        intro hc
        rw [hπ, Ideal.mem_span_singleton] at hc
        obtain ⟨d, rfl⟩ := hc
        have hmem_k : x ∈ (Ideal.span ({π} : Set A)) ^ k := by
          rw [hxc, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          refine ⟨d, ?_⟩
          have hkn : k = n + 1 := by omega
          rw [hkn, pow_succ]
          ring
        exact Nat.find_spec hex hmem_k
      obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hc_notMem
      exact ⟨n, u, by rw [hxc, hu]⟩
    by_cases ha0 : a = 0
    · refine ⟨0, ?_⟩
      apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
      rw [hab, ha0, map_zero, zero_mul]
    · obtain ⟨n, u, rfl⟩ := hpow_factor a ha0
      obtain ⟨m, v, hbv⟩ := hpow_factor (b : A) hb_ne
      by_cases hmn : m ≤ n
      · refine ⟨π ^ (n - m) * u * ↑v⁻¹, ?_⟩
        apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
        rw [hab, hbv, ← map_mul]
        congr 1
        calc
          π ^ (n - m) * ↑u * ↑v⁻¹ * (π ^ m * ↑v)
              = (π ^ (n - m) * π ^ m) * ↑u * (↑v⁻¹ * ↑v) := by ring
          _ = π ^ n * ↑u * 1 := by
              rw [← pow_add, Nat.sub_add_cancel hmn, Units.inv_mul]
          _ = π ^ n * ↑u := mul_one _
      · exfalso
        have hnm : n < m := by omega
        let k := m - n
        have hk_pos : 0 < k := by omega
        have hzb : z * algebraMap A (FractionRing A) (π ^ k * ↑v) =
            algebraMap A (FractionRing A) ↑u := by
          have hnz : algebraMap A (FractionRing A) (π ^ n) ≠ 0 := by
            intro h0
            have := IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm)
            exact pow_ne_zero n hπ0 this
          apply mul_right_cancel₀ hnz
          calc
            z * algebraMap A (FractionRing A) (π ^ k * ↑v) * algebraMap A (FractionRing A) (π ^ n)
                = z * algebraMap A (FractionRing A) (π ^ n * π ^ k * ↑v) := by
                  rw [mul_assoc, ← map_mul]; ring_nf
            _ = z * algebraMap A (FractionRing A) (b : A) := by
                  rw [← pow_add, show n + k = m by omega, hbv]
            _ = algebraMap A (FractionRing A) (π ^ n * ↑u) := hab
            _ = algebraMap A (FractionRing A) ↑u * algebraMap A (FractionRing A) (π ^ n) := by
                  rw [map_mul, mul_comm]
        obtain ⟨P, hP_monic, hP_eval⟩ := hz
        let d := P.natDegree
        let w : A := π ^ k * ↑v
        have hsum0 : (algebraMap A (FractionRing A) (↑u : A)) ^ d +
            ∑ i ∈ Finset.range d, algebraMap A (FractionRing A) (P.coeff i) *
              (algebraMap A (FractionRing A) (↑u : A)) ^ i *
              (algebraMap A (FractionRing A) w) ^ (d - i) = 0 := by
          have hmul : (algebraMap A (FractionRing A) w) ^ d *
              Polynomial.eval₂ (algebraMap A (FractionRing A)) z P = 0 := by
            rw [hP_eval, mul_zero]
          rw [Polynomial.eval₂_eq_sum] at hmul
          rw [Polynomial.sum_over_range' _ _ (d + 1) (by omega)] at hmul
          swap
          · intro _
            simp
          rw [Finset.sum_range_succ, hP_monic.coeff_natDegree, map_one, one_mul,
            mul_add, Finset.mul_sum] at hmul
          have hlast : (algebraMap A (FractionRing A) w) ^ d * z ^ d =
              (algebraMap A (FractionRing A) (↑u : A)) ^ d := by
            rw [← mul_pow, mul_comm, hzb]
          rw [hlast, add_comm] at hmul
          have hterms : ∑ i ∈ Finset.range d,
              (algebraMap A (FractionRing A) w) ^ d *
                (algebraMap A (FractionRing A) (P.coeff i) * z ^ i) =
              ∑ i ∈ Finset.range d, algebraMap A (FractionRing A) (P.coeff i) *
                (algebraMap A (FractionRing A) (↑u : A)) ^ i *
                (algebraMap A (FractionRing A) w) ^ (d - i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hid : i < d := Finset.mem_range.mp hi
            have hsplit : d = i + (d - i) := by omega
            have hwd : (algebraMap A (FractionRing A) w) ^ d =
                (algebraMap A (FractionRing A) w) ^ i *
                  (algebraMap A (FractionRing A) w) ^ (d - i) := by
              conv_lhs => rw [hsplit, pow_add]
            calc
              (algebraMap A (FractionRing A) w) ^ d *
                  (algebraMap A (FractionRing A) (P.coeff i) * z ^ i)
                  = algebraMap A (FractionRing A) (P.coeff i) *
                      ((z * algebraMap A (FractionRing A) w) ^ i *
                        (algebraMap A (FractionRing A) w) ^ (d - i)) := by
                    rw [hwd, mul_pow]; ring
              _ = algebraMap A (FractionRing A) (P.coeff i) *
                    (algebraMap A (FractionRing A) (↑u : A)) ^ i *
                    (algebraMap A (FractionRing A) w) ^ (d - i) := by
                  rw [hzb, mul_assoc]
          rw [hterms] at hmul
          exact hmul
        have hsumA : (↑u : A) ^ d +
            ∑ i ∈ Finset.range d, P.coeff i * (↑u : A) ^ i * w ^ (d - i) = 0 := by
          apply IsFractionRing.injective A (FractionRing A)
          simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using hsum0
        have hdvd_sum : π ∣ ∑ i ∈ Finset.range d, P.coeff i * (↑u : A) ^ i * w ^ (d - i) := by
          refine Finset.dvd_sum fun i hi => ?_
          have hid : i < d := Finset.mem_range.mp hi
          have hπw : π ∣ w := dvd_mul_of_dvd_left (dvd_pow_self π hk_pos.ne') _
          exact dvd_mul_of_dvd_right (dvd_pow hπw (by omega)) _
        have hdvd_u : π ∣ (↑u : A) ^ d := by
          have : (↑u : A) ^ d = -(∑ i ∈ Finset.range d, P.coeff i * (↑u : A) ^ i * w ^ (d - i)) :=
            eq_neg_of_add_eq_zero_left hsumA
          rw [this]
          exact dvd_neg.mpr hdvd_sum
        have humem : (↑u : A) ^ d ∈ maximalIdeal A := by
          rw [hπ, Ideal.mem_span_singleton]
          exact hdvd_u
        exact (IsLocalRing.notMem_maximalIdeal.mpr (u.isUnit.pow d)) humem

/-- Backward direction on a 1-dimensional Noetherian local integrally closed domain `A`. -/
private lemma maximalIdeal_eq_span_of_krullDimLE {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [Ring.KrullDimLE 1 A] [IsIntegrallyClosed A] :
    ∃ π : A, maximalIdeal A = Ideal.span {π} := by
  by_cases hbot : maximalIdeal A = ⊥
  · exact ⟨0, by rw [hbot, Ideal.span_singleton_eq_bot.mpr rfl]⟩
  · rw [Submodule.eq_bot_iff] at hbot
    push Not at hbot
    obtain ⟨a, ha_mem, ha_ne⟩ := hbot
    have hrad : maximalIdeal A ≤ (Ideal.span ({a} : Set A)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun q ⟨hq_sub, hq_prime⟩ => ?_
      have hq_le : q ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hq_prime.ne_top
      by_contra hnot_le
      have hq_lt : q < maximalIdeal A := lt_of_le_of_ne hq_le (fun h => hnot_le h.ge)
      have hbot_lt : (⊥ : Ideal A) < q := by
        refine lt_of_le_of_ne bot_le fun h => ha_ne ?_
        have := hq_sub (Ideal.subset_span (Set.mem_singleton a))
        rwa [← h, Ideal.mem_bot] at this
      let p0 : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
      let p1 : PrimeSpectrum A := ⟨q, hq_prime⟩
      let p2 : PrimeSpectrum A := ⟨maximalIdeal A, (Ideal.IsMaximal.isPrime inferInstance)⟩
      let s : LTSeries (PrimeSpectrum A) :=
        { length := 2
          toFun := ![p0, p1, p2]
          step := fun i => by
            fin_cases i
            · exact hbot_lt
            · exact hq_lt }
      have hkrull : Order.krullDim (PrimeSpectrum A) ≤ (1 : ℕ) := Order.KrullDimLE.krullDim_le
      unfold Order.krullDim at hkrull
      have hle : (s.length : WithBot ℕ∞) ≤ (1 : ℕ) :=
        le_trans (le_iSup (fun t : LTSeries (PrimeSpectrum A) => (t.length : WithBot ℕ∞)) s) hkrull
      dsimp [s] at hle
      norm_cast at hle
    have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hfg
    have hex : ∃ n : ℕ, maximalIdeal A ^ n ≤ Ideal.span ({a} : Set A) := ⟨N, hN⟩
    classical
    let n := Nat.find hex
    have hn_le : maximalIdeal A ^ n ≤ Ideal.span ({a} : Set A) := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Ideal.one_eq_top, top_le_iff] at hn_le
      have : maximalIdeal A = ⊤ := eq_top_iff.mpr (by
        rw [← hn_le]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem))
      exact (Ideal.IsMaximal.ne_top (inferInstance : (maximalIdeal A).IsMaximal)) this
    by_cases hn1 : n = 1
    · rw [hn1, pow_one] at hn_le
      exact ⟨a, le_antisymm hn_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem))⟩
    · have hn2 : 2 ≤ n := by omega
      have hprev : ¬ maximalIdeal A ^ (n - 1) ≤ Ideal.span ({a} : Set A) :=
        Nat.find_min hex (by omega)
      rw [SetLike.not_le_iff_exists] at hprev
      obtain ⟨b, hb_pow, hb_notMem⟩ := hprev
      let z : FractionRing A := algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a
      have hz_not_mem : ∀ c : A, z ≠ algebraMap A (FractionRing A) c := by
        intro c hzc
        have hba : b = a * c := by
          apply IsFractionRing.injective A (FractionRing A)
          rw [map_mul, ← hzc]
          dsimp [z]
          rw [mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero ha_ne))]
        exact hb_notMem (Ideal.mem_span_singleton.mpr ⟨c, by rw [hba]⟩)
      have hz_mul_mem : ∀ t ∈ maximalIdeal A, ∃ c : A, t * b = a * c := by
        intro t ht
        have htb : t * b ∈ maximalIdeal A ^ n := by
          have : maximalIdeal A * maximalIdeal A ^ (n - 1) = maximalIdeal A ^ n := by
            rw [← pow_succ', show n - 1 + 1 = n by omega]
          rw [← this]
          exact Ideal.mul_mem_mul ht hb_pow
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hn_le htb)
        exact ⟨c, hc⟩
      have hex_nonunit : ∃ π ∈ maximalIdeal A, ∀ c : A, π * b = a * c → ¬ c ∈ maximalIdeal A := by
        by_contra hall
        push Not at hall
        let M : Submodule A (FractionRing A) :=
          Submodule.map (Algebra.linearMap A (FractionRing A)) (maximalIdeal A)
        let S : Subalgebra A (FractionRing A) :=
          { carrier := {w : FractionRing A | ∀ m ∈ M, w * m ∈ M}
            mul_mem' := fun hx hy m hm => by
              rw [mul_assoc]
              exact hx _ (hy m hm)
            one_mem' := fun m hm => by simpa using hm
            add_mem' := fun hx hy m hm => by
              rw [add_mul]
              exact M.add_mem (hx m hm) (hy m hm)
            zero_mem' := fun m _ => by
              rw [zero_mul]
              exact M.zero_mem
            algebraMap_mem' := fun r m hm => by
              rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
              exact M.smul_mem r hm }
        have haM : algebraMap A (FractionRing A) a ∈ M := ⟨a, ha_mem, rfl⟩
        have hw_mem : ∀ w : S, ∃ c : A,
            (w : FractionRing A) * algebraMap A (FractionRing A) a =
              algebraMap A (FractionRing A) c := by
          intro w
          obtain ⟨c, _, hc⟩ := w.2 _ haM
          exact ⟨c, hc.symm⟩
        let ψFun : S → A := fun w => Classical.choose (hw_mem w)
        have hψFun : ∀ w : S, algebraMap A (FractionRing A) (ψFun w) =
            (w : FractionRing A) * algebraMap A (FractionRing A) a :=
          fun w => (Classical.choose_spec (hw_mem w)).symm
        let ψ : S →ₗ[A] A :=
          { toFun := ψFun
            map_add' := fun u v => by
              apply IsFractionRing.injective A (FractionRing A)
              rw [map_add, hψFun, hψFun, hψFun]
              change ((u : FractionRing A) + (v : FractionRing A)) *
                  algebraMap A (FractionRing A) a =
                (u : FractionRing A) * algebraMap A (FractionRing A) a +
                  (v : FractionRing A) * algebraMap A (FractionRing A) a
              rw [add_mul]
            map_smul' := fun r u => by
              apply IsFractionRing.injective A (FractionRing A)
              rw [RingHom.id_apply, smul_eq_mul, map_mul, hψFun, hψFun]
              change r • (u : FractionRing A) * algebraMap A (FractionRing A) a =
                algebraMap A (FractionRing A) r *
                  ((u : FractionRing A) * algebraMap A (FractionRing A) a)
              rw [Algebra.smul_def, mul_assoc] }
        have hψ_inj : Function.Injective ψ := by
          intro u v huv
          ext1
          have hmul : (u : FractionRing A) * algebraMap A (FractionRing A) a =
              (v : FractionRing A) * algebraMap A (FractionRing A) a := by
            change ψFun u = ψFun v at huv
            rw [← hψFun u, ← hψFun v, huv]
          exact mul_right_cancel₀
            (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
              (mem_nonZeroDivisors_of_ne_zero ha_ne)) hmul
        have hS_noeth : IsNoetherian A S := isNoetherian_of_injective ψ hψ_inj
        have hzS : z ∈ S := by
          rintro m ⟨t, ht, rfl⟩
          obtain ⟨c, htc, hc_mem⟩ := hall t ht
          refine ⟨c, hc_mem, ?_⟩
          change algebraMap A (FractionRing A) c = z * algebraMap A (FractionRing A) t
          dsimp [z]
          rw [div_mul_eq_mul_div, ← map_mul, mul_comm b t, htc, map_mul,
            mul_div_cancel_left₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
              (mem_nonZeroDivisors_of_ne_zero ha_ne))]
        have hz_int : IsIntegral A z :=
          isIntegral_of_submodule_noetherian S hS_noeth z hzS
        obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz_int
        exact hz_not_mem c hc.symm
      obtain ⟨π, hπ_mem, hπ_prop⟩ := hex_nonunit
      obtain ⟨c, hπc⟩ := hz_mul_mem π hπ_mem
      have hc_notMem : c ∉ maximalIdeal A := hπ_prop c hπc
      obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hc_notMem
      have hzπ : z * algebraMap A (FractionRing A) π = algebraMap A (FractionRing A) (u : A) := by
        dsimp [z]
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm b π, hπc, map_mul,
          mul_div_cancel_left₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero ha_ne)), hu]
      refine ⟨π, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_mem))⟩
      intro t ht
      obtain ⟨d, htd⟩ := hz_mul_mem t ht
      have hzt : z * algebraMap A (FractionRing A) t = algebraMap A (FractionRing A) d := by
        dsimp [z]
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm b t, htd, map_mul,
          mul_div_cancel_left₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero ha_ne))]
      have hprod : algebraMap A (FractionRing A) (t * ↑u) =
          algebraMap A (FractionRing A) (d * π) := by
        rw [map_mul, map_mul, ← hzπ, ← hzt]
        ring
      have hA : t * (u : A) = d * π := IsFractionRing.injective A (FractionRing A) hprod
      refine Ideal.mem_span_singleton.mpr ⟨d * ↑u⁻¹, ?_⟩
      calc
        t = t * (u : A) * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = d * π * ↑u⁻¹ := by rw [hA]
        _ = π * (d * ↑u⁻¹) := by ring

end OMA.Proof_mo_291281

/-- Proof of `OMA.S_mo_291281.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by
  intro R _ _ _ p _
  have : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hiff : ∀ x : R,
      maximalIdeal R = p ⊔ Ideal.span {x} ↔
      maximalIdeal (R ⧸ p) = Ideal.span {Ideal.Quotient.mk p x} := by
    intro x
    have hunit : ∀ r : R, IsUnit (Ideal.Quotient.mk p r) ↔ IsUnit r := by
      intro r
      constructor
      · intro hqr
        by_contra hnr
        have hr_mem : r ∈ maximalIdeal R := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          exact hnr
        obtain ⟨y, hy⟩ := hqr.exists_right_inv
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hrs : r * s - 1 ∈ p := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy, sub_self]
        have hp_le : p ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
        have h1 : (1 : R) ∈ maximalIdeal R := by
          have : (1 : R) = r * s - (r * s - 1) := by ring
          rw [this]
          exact Ideal.sub_mem _ (Ideal.mul_mem_right s _ hr_mem) (hp_le hrs)
        exact (Ideal.IsMaximal.ne_top (inferInstance : (maximalIdeal R).IsMaximal))
          (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      · exact RingHom.isUnit_map (Ideal.Quotient.mk p)
    have hmem_iff : ∀ r : R, r ∈ p ⊔ Ideal.span {x} ↔
        Ideal.Quotient.mk p r ∈ Ideal.span {Ideal.Quotient.mk p x} := by
      intro r
      rw [Submodule.mem_sup]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
        refine Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk p c, ?_⟩
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul]
      · intro hmem
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hsub : r - x * c ∈ p := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hq, sub_self]
        exact ⟨r - x * c, hsub, x * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, by ring⟩
    constructor
    · intro hx
      ext z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit r, ← mem_nonunits_iff,
        ← IsLocalRing.mem_maximalIdeal, hx]
      exact hmem_iff r
    · intro hqx
      ext r
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hunit r, ← mem_nonunits_iff,
        ← IsLocalRing.mem_maximalIdeal, hqx]
      exact (hmem_iff r).symm
  constructor
  · rintro ⟨x, hx⟩
    exact OMA.Proof_mo_291281.isIntegrallyClosed_of_maximalIdeal_eq_span
      (Ideal.Quotient.mk p x) ((hiff x).mp hx)
  · intro _ _
    obtain ⟨π, hπ⟩ := OMA.Proof_mo_291281.maximalIdeal_eq_span_of_krullDimLE (A := R ⧸ p)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective π
    exact ⟨x, (hiff x).mpr hπ⟩
