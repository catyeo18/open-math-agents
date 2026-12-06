import OMAStatements.S_mo_116719

open scoped TensorProduct

namespace Mo116719Proof

private lemma isPureInjective_characterModule (R : Type) [CommRing R]
    (B : Type) [AddCommGroup B] [Module R B] :
    OMA.S_mo_116719.IsPureInjective R (CharacterModule B) := by
  intro X Y _ _ _ _ f _ hPure g
  have hsurj := rTensor_injective_iff_lcomp_surjective.mp (hPure B)
  rcases hsurj g with ⟨h, hh⟩
  exact ⟨h, hh⟩

private lemma isPureInjective_pi (R : Type) [CommRing R] {ι : Type}
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, OMA.S_mo_116719.IsPureInjective R (M i)) :
    OMA.S_mo_116719.IsPureInjective R (∀ i, M i) := by
  intro X Y _ _ _ _ f hfinj hfpure g
  have hex : ∀ i, ∃ hi : Y →ₗ[R] M i, hi ∘ₗ f = (LinearMap.proj i) ∘ₗ g :=
    fun i => hM i X Y f hfinj hfpure ((LinearMap.proj i) ∘ₗ g)
  choose h hh using hex
  refine ⟨LinearMap.pi h, ?_⟩
  ext x i
  simpa using LinearMap.congr_fun (hh i) x

private abbrev R : Type := Polynomial ℤ
private abbrev F : Type := ℕ →₀ R

private noncomputable def e (k : ℕ) : F := Finsupp.single k (1 : R)
private noncomputable def d (k : ℕ) : F := e k - (Polynomial.X : R) • e (k + 1)
private noncomputable def fMap : F →ₗ[R] F := Finsupp.linearCombination R d

private lemma fMap_e (k : ℕ) : fMap (e k) = d k := by
  simp [fMap, e]

private noncomputable def wAux : ℕ → ℕ → F
  | 0, _ => 0
  | s + 1, j => e j + (Polynomial.X : R) • wAux s (j + 1)

private noncomputable def w (m j : ℕ) : F := wAux (m - j) j
private noncomputable def piMap (m : ℕ) : F →ₗ[R] F := Finsupp.linearCombination R (w m)

private lemma piMap_e (m j : ℕ) : piMap m (e j) = w m j := by
  simp [piMap, e]

private lemma piMap_d_of_lt {m k : ℕ} (hk : k < m) : piMap m (d k) = e k := by
  have hs : m - k = (m - (k + 1)) + 1 := by omega
  calc
    piMap m (d k) = piMap m (e k) - (Polynomial.X : R) • piMap m (e (k + 1)) := by
      simp [d, map_sub, map_smul]
    _ = w m k - (Polynomial.X : R) • w m (k + 1) := by rw [piMap_e, piMap_e]
    _ = (e k + (Polynomial.X : R) • w m (k + 1)) - (Polynomial.X : R) • w m (k + 1) := by
      rw [w, hs, wAux, ← w]
    _ = e k := add_sub_cancel_right _ _

private lemma single_eq_smul_e (k : ℕ) (r : R) : Finsupp.single k r = r • e k := by
  ext j
  simp [e, Finsupp.single_apply]

private lemma piMap_comp_fMap_apply {m : ℕ} {x : F} (hx : ∀ k, x k ≠ 0 → k < m) :
    (piMap m ∘ₗ fMap) x = x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add k r y hyk hr ih =>
    have hyk0 : y k = 0 := Finsupp.notMem_support_iff.mp hyk
    have hk : k < m := hx k (by simp [hyk0, hr])
    have hy : ∀ j, y j ≠ 0 → j < m := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact absurd hyk0 hj
      · apply hx j
        simp [Ne.symm hjk, hj]
    rw [map_add, ih hy, single_eq_smul_e, map_smul]
    simp only [LinearMap.comp_apply, fMap_e, piMap_d_of_lt hk]

private lemma exists_bound_for_elem (x : F) :
    ∃ m : ℕ, ∀ m', m ≤ m' → (piMap m' ∘ₗ fMap) x = x := by
  refine ⟨x.support.sup id + 1, fun m' hm' => piMap_comp_fMap_apply ?_⟩
  intro k hk
  have hle : k ≤ x.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hk)
  omega

private lemma fMap_injective : Function.Injective fMap := by
  intro x y hxy
  rcases exists_bound_for_elem (x - y) with ⟨m, hm⟩
  have h0 : fMap (x - y) = 0 := by simp [map_sub, hxy]
  have h1 := hm m (le_refl m)
  rw [LinearMap.comp_apply, h0, map_zero] at h1
  exact sub_eq_zero.mp h1.symm

private lemma fMap_isPure : OMA.S_mo_116719.IsPure R fMap := by
  intro N _ _ z1 z2 hz
  suffices hzero : ∀ z : F ⊗[R] N, fMap.rTensor N z = 0 → z = 0 by
    exact sub_eq_zero.mp (hzero (z1 - z2) (by simp [map_sub, hz]))
  intro z
  have hex : ∃ m : ℕ, ∀ m', m ≤ m' → ((piMap m' ∘ₗ fMap).rTensor N) z = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, fun _ _ => by simp⟩
    | tmul x n =>
      rcases exists_bound_for_elem x with ⟨m, hm⟩
      exact ⟨m, fun m' hm' => by simp [LinearMap.rTensor_tmul, hm m' hm']⟩
    | add u v ihu ihv =>
      rcases ihu with ⟨m1, hm1⟩
      rcases ihv with ⟨m2, hm2⟩
      refine ⟨max m1 m2, fun m' hm' => ?_⟩
      rw [map_add, hm1 m' (le_trans (le_max_left _ _) hm'),
        hm2 m' (le_trans (le_max_right _ _) hm')]
  intro hz0
  rcases hex with ⟨m, hm⟩
  have h1 := hm m (le_refl m)
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hz0, map_zero] at h1
  exact h1.symm

private abbrev A (i N : ℕ) : Type := Fin (i + 1) → ZMod (2 ^ N)

private def shiftEnd (i N : ℕ) : Module.End ℤ (A i N) where
  toFun v j := if h : j.val + 1 < i + 1 then v ⟨j.val + 1, h⟩ else 0
  map_add' u v := by
    ext j
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' z v := by
    ext j
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private lemma shiftEnd_pow_apply (i N k : ℕ) (v : A i N) (j : Fin (i + 1)) :
    ((shiftEnd i N ^ k) v) j = if h : j.val + k < i + 1 then v ⟨j.val + k, h⟩ else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, add_zero, j.isLt, ↓reduceDIte]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if h1 : j.val + 1 < i + 1 then ((shiftEnd i N ^ k) v) ⟨j.val + 1, h1⟩ else 0) = _
    split_ifs with h1 h2
    · rw [ih]
      have h3 : (j.val + 1) + k < i + 1 := by omega
      simp only [h3, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · rw [ih]
      have h3 : ¬ ((j.val + 1) + k < i + 1) := by omega
      simp only [h3, ↓reduceDIte]
    · omega
    · rfl

private lemma two_pow_end_apply (i N m : ℕ) (w : A i N) (j : Fin (i + 1)) :
    (((2 : Module.End ℤ (A i N)) ^ m) w) j = ((2 : ZMod (2 ^ N)) ^ m) * w j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply]
    have h2 : (2 : Module.End ℤ (A i N)) = 1 + 1 := one_add_one_eq_two.symm
    rw [h2, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, ← h2, ih]
    ring

private noncomputable def phiHom (i N : ℕ) : R →+* Module.End ℤ (A i N) :=
  (Polynomial.aeval (R := ℤ) (shiftEnd i N)).toRingHom

private noncomputable instance instModuleRA (i N : ℕ) : Module R (A i N) :=
  Module.compHom (A i N) (phiHom i N)

private lemma r_smul_def (i N : ℕ) (p : R) (v : A i N) : p • v = (phiHom i N p) v := rfl

private lemma X_pow_smul_zero (i N : ℕ) (v : A i N) :
    ((Polynomial.X : R) ^ (i + 1)) • v = 0 := by
  rw [r_smul_def]
  have hp : phiHom i N ((Polynomial.X : R) ^ (i + 1)) = shiftEnd i N ^ (i + 1) := by simp [phiHom]
  rw [hp]
  ext j
  rw [shiftEnd_pow_apply]
  have hlt : ¬ (j.val + (i + 1) < i + 1) := by omega
  simp [hlt]

private lemma two_pow_smul_zero (i N : ℕ) (v : A i N) : ((2 : R) ^ N) • v = 0 := by
  rw [r_smul_def]
  have hp : phiHom i N ((2 : R) ^ N) = (2 : Module.End ℤ (A i N)) ^ N := by
    simp [phiHom, map_ofNat]
  rw [hp]
  ext j
  rw [two_pow_end_apply]
  have hz : ((2 : ZMod (2 ^ N)) ^ N) = 0 := by
    norm_cast
    exact ZMod.natCast_self (2 ^ N)
  simp [hz]

private def intToCircle (N : ℕ) : ℤ →+ AddCircle (1 : ℚ) where
  toFun z := (((z : ℚ) / ((2 : ℚ) ^ N) : ℚ) : AddCircle (1 : ℚ))
  map_zero' := by simp
  map_add' a b := by
    push_cast
    rw [add_div]
    exact QuotientAddGroup.mk_add _ _ _

private lemma intToCircle_two_pow (N : ℕ) : intToCircle N ((2 ^ N : ℕ) : ℤ) = 0 := by
  simp only [intToCircle, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast
  rw [div_self (pow_ne_zero N (by norm_num))]
  exact AddCircle.coe_period (1 : ℚ)

private noncomputable def zmodToCircle (N : ℕ) : ZMod (2 ^ N) →+ AddCircle (1 : ℚ) :=
  ZMod.lift (2 ^ N) ⟨intToCircle N, intToCircle_two_pow N⟩

private noncomputable def chi (i N : ℕ) : CharacterModule (A i N) :=
  (zmodToCircle N).comp
    (Pi.evalAddMonoidHom (fun _ : Fin (i + 1) => ZMod (2 ^ N)) ⟨0, Nat.succ_pos i⟩)

private lemma two_pow_smul_char_zero (i N : ℕ) (c : CharacterModule (A i N)) :
    ((2 : R) ^ N) • c = 0 := by
  ext v; change c (((2 : R) ^ N) • v) = 0; rw [two_pow_smul_zero, map_zero]

private lemma X_pow_smul_char_zero (i N : ℕ) (c : CharacterModule (A i N)) :
    ((Polynomial.X : R) ^ (i + 1)) • c = 0 := by
  ext v; change c (((Polynomial.X : R) ^ (i + 1)) • v) = 0; rw [X_pow_smul_zero, map_zero]

private lemma half_ne_zero_in_circle : (((1 : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  rcases h with ⟨z, hz⟩
  simp only [zsmul_eq_mul, mul_one] at hz
  have hzint : z * 2 = 1 := by exact_mod_cast (by linarith : (z : ℚ) * 2 = 1)
  omega

private lemma chi_eval_ne_zero (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (((2 : R) ^ (N - 1) * (Polynomial.X : R) ^ i) • chi i N) ≠ 0 := by
  intro hzero
  let v0 : A i N := fun j => if j.val = i then 1 else 0
  have hv := DFunLike.congr_fun hzero v0
  change chi i N ((((2 : R) ^ (N - 1) * (Polynomial.X : R) ^ i) • v0)) = 0 at hv
  rw [r_smul_def] at hv
  have hp : phiHom i N ((2 : R) ^ (N - 1) * (Polynomial.X : R) ^ i) =
      ((2 : Module.End ℤ (A i N)) ^ (N - 1)) * (shiftEnd i N ^ i) := by
    simp [phiHom, map_ofNat]
  rw [hp, Module.End.mul_apply] at hv
  have hshift : ((shiftEnd i N ^ i) v0) ⟨0, Nat.succ_pos i⟩ = 1 := by
    rw [shiftEnd_pow_apply]; simp [v0]
  have heval :
      (((2 : Module.End ℤ (A i N)) ^ (N - 1)) ((shiftEnd i N ^ i) v0)) ⟨0, Nat.succ_pos i⟩ =
        (((2 ^ (N - 1) : ℕ) : ℤ) : ZMod (2 ^ N)) := by
    rw [two_pow_end_apply, hshift, mul_one]; simp
  change zmodToCircle N
    ((((2 : Module.End ℤ (A i N)) ^ (N - 1)) ((shiftEnd i N ^ i) v0)) ⟨0, Nat.succ_pos i⟩) = 0 at hv
  rw [heval, zmodToCircle, ZMod.lift_coe] at hv
  simp only [intToCircle, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hv
  push_cast at hv
  have hfrac : ((2 : ℚ) ^ (N - 1)) / ((2 : ℚ) ^ N) = (1 : ℚ) / 2 := by
    have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ (N - 1) * 2 := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow]
    field_simp [pow_ne_zero (N - 1) (by norm_num : (2 : ℚ) ≠ 0)]
  rw [hfrac] at hv
  exact half_ne_zero_in_circle hv

private noncomputable def S : Submonoid R := Submonoid.powers (2 : R)
private abbrev M : Type := ∀ p : ℕ × ℕ, CharacterModule (A p.1 p.2)
private noncomputable def sPow (k : ℕ) : S := ⟨(2 : R) ^ k, ⟨k, rfl⟩⟩
private noncomputable def mu (k : ℕ) : M :=
  fun p => if h : k = p.1 then h ▸ chi p.1 p.2 else 0
private noncomputable def vLoc (k : ℕ) : LocalizedModule S M :=
  LocalizedModule.mk (mu k) (sPow (k + 1))
private noncomputable def gMap : F →ₗ[R] LocalizedModule S M :=
  Finsupp.linearCombination R vLoc

private lemma gMap_e (k : ℕ) : gMap (e k) = vLoc k := by simp [gMap, e]

private noncomputable def telSum : ℕ → F
  | 0 => 0
  | m + 1 => telSum m + ((Polynomial.X : R) ^ m) • d m

private lemma telSum_eq (m : ℕ) : e 0 - ((Polynomial.X : R) ^ m) • e m = telSum m := by
  induction m with
  | zero => simp [telSum]
  | succ m ih =>
    calc
      e 0 - ((Polynomial.X : R) ^ (m + 1)) • e (m + 1)
          = (e 0 - ((Polynomial.X : R) ^ m) • e m) +
              (((Polynomial.X : R) ^ m) • e m - ((Polynomial.X : R) ^ (m + 1)) • e (m + 1)) := by abel
      _ = telSum m + ((Polynomial.X : R) ^ m) • d m := by rw [ih, d, smul_sub, ← mul_smul, ← pow_succ]
      _ = telSum (m + 1) := rfl

private noncomputable def numSum : ℕ → M
  | 0 => 0
  | m + 1 => (2 : R) • numSum m + ((Polynomial.X : R) ^ m) • mu m

private lemma numSum_lt {m i N : ℕ} (hm : m ≤ i) : numSum m (i, N) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [numSum, ih (by omega), mu, show m ≠ i by omega]

private lemma numSum_succ_diag (i N : ℕ) :
    numSum (i + 1) (i, N) = ((Polynomial.X : R) ^ i) • chi i N := by
  simp [numSum, numSum_lt (le_refl i), mu]

private lemma clear_denom (x : M) (s : S) :
    (s : R) • LocalizedModule.mk x s = LocalizedModule.mk x 1 := by
  rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  exact ⟨1, by simp [Submonoid.smul_def]⟩

private lemma clear_denom_pow (x : M) (k : ℕ) :
    ((2 : R) ^ k) • LocalizedModule.mk x (sPow k) = LocalizedModule.mk x 1 :=
  clear_denom x (sPow k)

private lemma mk_one_add (x y : M) :
    LocalizedModule.mk x (1 : S) + LocalizedModule.mk y (1 : S) = LocalizedModule.mk (x + y) 1 := by
  rw [LocalizedModule.mk_add_mk]; simp

private lemma two_pow_h_telSum {h : F →ₗ[R] LocalizedModule S M} (hext : h ∘ₗ fMap = gMap) (m : ℕ) :
    ((2 : R) ^ m) • h (telSum m) = LocalizedModule.mk (numSum m) 1 := by
  induction m with
  | zero => simp [telSum, numSum]
  | succ m ih =>
    have hdm : h (d m) = vLoc m := by rw [← fMap_e, ← LinearMap.comp_apply, hext, gMap_e]
    calc
      ((2 : R) ^ (m + 1)) • h (telSum (m + 1))
          = ((2 : R) * (2 : R) ^ m) • (h (telSum m) + ((Polynomial.X : R) ^ m) • vLoc m) := by
            rw [pow_succ', telSum, map_add, map_smul, hdm]
      _ = (2 : R) • (((2 : R) ^ m) • h (telSum m)) +
            ((Polynomial.X : R) ^ m) • (((2 : R) ^ (m + 1)) • vLoc m) := by
            rw [smul_add, mul_smul, ← pow_succ', smul_comm ((2 : R) ^ (m + 1)) ((Polynomial.X : R) ^ m)]
      _ = (2 : R) • LocalizedModule.mk (numSum m) 1 +
            ((Polynomial.X : R) ^ m) • LocalizedModule.mk (mu m) 1 := by
            rw [ih, vLoc, clear_denom_pow (mu m) (m + 1)]
      _ = LocalizedModule.mk (numSum (m + 1)) 1 := by
            rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, mk_one_add]; rfl

private lemma exists_mk_rep (z : LocalizedModule S M) :
    ∃ (u : M) (K : ℕ), z = LocalizedModule.mk u (sPow K) := by
  induction z using LocalizedModule.induction_on with
  | h u s =>
    rcases s.2 with ⟨K, hK⟩
    exact ⟨u, K, by rw [show s = sPow K from Subtype.ext hK.symm]⟩

private lemma not_isPureInjective_loc :
    ¬ OMA.S_mo_116719.IsPureInjective R (LocalizedModule S M) := by
  intro hPI
  rcases hPI F F fMap fMap_injective fMap_isPure gMap with ⟨h, hext⟩
  rcases exists_mk_rep (h (e 0)) with ⟨u0, K, hu0⟩
  let i : ℕ := K + 1
  let m : ℕ := i + 1
  rcases exists_mk_rep (h (e m)) with ⟨um, Km, hum⟩
  have htel : h (e 0) - ((Polynomial.X : R) ^ m) • h (e m) = h (telSum m) := by
    rw [← map_smul, ← map_sub, telSum_eq]
  have hlhs0 : (((2 : R) ^ m * (2 : R) ^ K * (2 : R) ^ Km)) • h (e 0) =
      LocalizedModule.mk (((2 : R) ^ m * (2 : R) ^ Km) • u0) 1 := by
    calc
      (((2 : R) ^ m * (2 : R) ^ K * (2 : R) ^ Km)) • h (e 0)
          = (((2 : R) ^ m * (2 : R) ^ Km) * (2 : R) ^ K) • LocalizedModule.mk u0 (sPow K) := by
            rw [hu0]; congr 1; ring
      _ = ((2 : R) ^ m * (2 : R) ^ Km) • (((2 : R) ^ K) • LocalizedModule.mk u0 (sPow K)) := mul_smul _ _ _
      _ = ((2 : R) ^ m * (2 : R) ^ Km) • LocalizedModule.mk u0 1 := by rw [clear_denom_pow u0 K]
      _ = LocalizedModule.mk (((2 : R) ^ m * (2 : R) ^ Km) • u0) 1 := LocalizedModule.smul'_mk _ _ _
  have hlhsm : (((2 : R) ^ m * (2 : R) ^ K * (2 : R) ^ Km)) • (((Polynomial.X : R) ^ m) • h (e m)) =
      LocalizedModule.mk (((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) • um) 1 := by
    calc
      (((2 : R) ^ m * (2 : R) ^ K * (2 : R) ^ Km)) • (((Polynomial.X : R) ^ m) • h (e m))
          = (((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) * (2 : R) ^ Km) •
              LocalizedModule.mk um (sPow Km) := by rw [hum, ← mul_smul]; congr 1; ring
      _ = ((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) •
            (((2 : R) ^ Km) • LocalizedModule.mk um (sPow Km)) := mul_smul _ _ _
      _ = ((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) • LocalizedModule.mk um 1 := by
            rw [clear_denom_pow um Km]
      _ = LocalizedModule.mk (((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) • um) 1 :=
            LocalizedModule.smul'_mk _ _ _
  have hcomb : LocalizedModule.mk
      (((2 : R) ^ m * (2 : R) ^ Km) • u0 -
        ((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) • um) (1 : S) =
      LocalizedModule.mk ((((2 : R) ^ K * (2 : R) ^ Km)) • numSum m) (1 : S) := by
    have h1 : (((2 : R) ^ m * (2 : R) ^ K * (2 : R) ^ Km)) •
        (h (e 0) - ((Polynomial.X : R) ^ m) • h (e m)) =
        LocalizedModule.mk
          (((2 : R) ^ m * (2 : R) ^ Km) • u0 -
            ((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) • um) 1 := by
      rw [smul_sub, hlhs0, hlhsm, sub_eq_add_neg, ← neg_one_smul R (LocalizedModule.mk _ 1),
        LocalizedModule.smul'_mk, mk_one_add, neg_one_smul, ← sub_eq_add_neg]
    have hmul : (((2 : R) ^ m * (2 : R) ^ K * (2 : R) ^ Km)) • h (telSum m) =
        (((2 : R) ^ K * (2 : R) ^ Km)) • (((2 : R) ^ m) • h (telSum m)) := by
      rw [← mul_smul]; congr 1; ring
    rw [← h1, htel, hmul, two_pow_h_telSum hext m, LocalizedModule.smul'_mk]
  rw [LocalizedModule.mk_eq] at hcomb
  rcases hcomb with ⟨t, ht⟩
  rcases t.2 with ⟨T, hT⟩
  have ht' : (t : R) • (((2 : R) ^ m * (2 : R) ^ Km) • u0 -
      ((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) • um) =
      (t : R) • ((((2 : R) ^ K * (2 : R) ^ Km)) • numSum m) := by
    simpa only [Submonoid.smul_def, OneMemClass.coe_one, one_smul] using ht
  rw [← hT] at ht'
  let N : ℕ := T + K + Km + 1
  have hcoord := congr_fun ht' (i, N)
  simp only [Pi.smul_apply, Pi.sub_apply] at hcoord
  have hterm1 : ((2 : R) ^ T) • (((2 : R) ^ m * (2 : R) ^ Km) • u0 (i, N)) = 0 := by
    rw [← mul_smul]
    have hexp : (2 : R) ^ T * ((2 : R) ^ m * (2 : R) ^ Km) = (2 : R) * (2 : R) ^ N := by
      calc
        (2 : R) ^ T * ((2 : R) ^ m * (2 : R) ^ Km) = (2 : R) ^ (T + m + Km) := by ring
        _ = (2 : R) ^ (1 + N) := by rw [show T + m + Km = 1 + N by omega]
        _ = (2 : R) * (2 : R) ^ N := by ring
    rw [hexp, mul_smul, two_pow_smul_char_zero, smul_zero]
  have hterm2 : ((2 : R) ^ m * (2 : R) ^ K * (Polynomial.X : R) ^ m) • um (i, N) = 0 := by
    rw [mul_smul, X_pow_smul_char_zero, smul_zero]
  rw [hterm2, sub_zero, hterm1] at hcoord
  have hrhs : ((2 : R) ^ T) • ((((2 : R) ^ K * (2 : R) ^ Km)) • numSum m (i, N)) =
      (((2 : R) ^ (N - 1) * (Polynomial.X : R) ^ i) • chi i N) := by
    rw [show m = i + 1 from rfl, numSum_succ_diag, ← mul_smul, ← mul_smul]
    congr 1
    calc
      (2 : R) ^ T * ((2 : R) ^ K * (2 : R) ^ Km) * (Polynomial.X : R) ^ i
          = (2 : R) ^ (T + K + Km) * (Polynomial.X : R) ^ i := by ring
      _ = (2 : R) ^ (N - 1) * (Polynomial.X : R) ^ i := by rw [show T + K + Km = N - 1 by omega]
  rw [hrhs] at hcoord
  exact chi_eval_ne_zero i (by omega) hcoord.symm

end Mo116719Proof

theorem OMA.solution : type_of% @OMA.S_mo_116719.main := by
  intro hall
  have hPI : OMA.S_mo_116719.IsPureInjective Mo116719Proof.R Mo116719Proof.M :=
    Mo116719Proof.isPureInjective_pi Mo116719Proof.R
      (fun p : ℕ × ℕ => CharacterModule (Mo116719Proof.A p.1 p.2))
      (fun p => Mo116719Proof.isPureInjective_characterModule Mo116719Proof.R
        (Mo116719Proof.A p.1 p.2))
  exact Mo116719Proof.not_isPureInjective_loc
    (hall Mo116719Proof.R Mo116719Proof.S Mo116719Proof.M hPI)
