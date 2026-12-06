import OMAStatements.S_mo_289447

namespace OMA.S_mo_289447.Aux

open Filter Topology Uniformity

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

lemma mem_A_iff {a : ℤ → L} : a ∈ A L ↔ (∀ n, ‖a n‖ ≤ 1) ∧ Tendsto a atBot (𝓝 0) :=
  Iff.rfl

/-- The coefficient neighbourhoods `{g | ‖g n - x n‖ ≤ r ^ m for all n < m}`. -/
def Cset (r : ℝ) (m : ℕ) (x : A L) : Set (A L) :=
  {g | ∀ n : ℤ, n < m → ‖(g : ℤ → L) n - (x : ℤ → L) n‖ ≤ r ^ m}

lemma mem_Cset {r : ℝ} {m : ℕ} {x g : A L} :
    g ∈ Cset r m x ↔ ∀ n : ℤ, n < m → ‖(g : ℤ → L) n - (x : ℤ → L) n‖ ≤ r ^ m :=
  Iff.rfl

lemma norm_sub_le_one {u v : L} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u - v‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu (by rwa [norm_neg]))

lemma prod_le {u v : L} {c : ℝ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : ‖u‖ ≤ c ∨ ‖v‖ ≤ c) :
    ‖u * v‖ ≤ c := by
  rw [norm_mul]
  rcases h with h | h
  · exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans h
  · exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans h

lemma small_eventually {u : ℤ → L} (hu : Tendsto u atBot (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atBot, ‖u i‖ ≤ ε :=
  (Metric.tendsto_nhds.1 hu ε hε).mono fun i hi => by
    rw [dist_zero_right] at hi
    exact hi.le

/-- Step 1 of the argument: the coefficient criterion for membership in `U_m`. -/
lemma mem_U_iff {π : L} (hπ0 : π ≠ 0) {f : ℤ → L} (hf : f ∈ A L) (m : ℕ) :
    f ∈ U π m ↔ ∀ n : ℤ, n < m → ‖f n‖ ≤ ‖π‖ ^ m := by
  have hf' := mem_A_iff.1 hf
  constructor
  · rintro ⟨g, h, -, hg0, hh, rfl⟩ n hn
    have hh' := mem_A_iff.1 hh
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg0 n hn, zero_add, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hh'.1 n)
  · intro hs
    have hpm : π ^ m ≠ 0 := pow_ne_zero m hπ0
    have hpm' : 0 < ‖π‖ ^ m := pow_pos (norm_pos_iff.2 hπ0) m
    refine ⟨fun n => if n < (m : ℤ) then 0 else f n,
      fun n => if n < (m : ℤ) then f n / π ^ m else 0,
      fun n => ?_, fun n hn => if_pos hn, mem_A_iff.2 ⟨fun n => ?_, ?_⟩, ?_⟩
    · show ‖(if n < (m : ℤ) then (0 : L) else f n)‖ ≤ 1
      split_ifs
      · simp
      · exact hf'.1 n
    · show ‖(if n < (m : ℤ) then f n / π ^ m else 0)‖ ≤ 1
      split_ifs with hn
      · rw [norm_div, norm_pow, div_le_one hpm']
        exact hs n hn
      · simp
    · have h1 : Tendsto (fun n => f n / π ^ m) atBot (𝓝 0) := by
        simpa using hf'.2.div_const (π ^ m)
      refine h1.congr' ?_
      filter_upwards [eventually_lt_atBot (m : ℤ)] with n hn
      simp [hn]
    · funext n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · field_simp
        simp
      · simp

lemma gen_eq {π : L} (hπ0 : π ≠ 0) (f : A L) (m : ℕ) :
    {g : A L | ((g - f : A L) : ℤ → L) ∈ U π m} = Cset ‖π‖ m f := by
  ext g
  rw [Set.mem_ofPred_eq, mem_U_iff hπ0 (g - f).2, mem_Cset]
  simp only [AddSubgroup.coe_sub, Pi.sub_apply]

lemma Cset_subset {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {m k : ℕ} {x f : A L}
    (hx : x ∈ Cset r m f) (hk : m ≤ k) : Cset r k x ⊆ Cset r m f := by
  intro g hg
  rw [mem_Cset] at hg hx ⊢
  intro n hn
  have h1 := hg n (by omega)
  have h2 := hx n hn
  calc ‖(g : ℤ → L) n - (f : ℤ → L) n‖
      = ‖((g : ℤ → L) n - (x : ℤ → L) n) + ((x : ℤ → L) n - (f : ℤ → L) n)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ r ^ m := max_le (h1.trans (pow_le_pow_of_le_one hr0 hr1 hk)) h2

/-- Step 2: in the weak topology the coefficient neighbourhoods form a basis at every point. -/
lemma nhds_basis {π : L} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) (x : A L) :
    (@nhds (A L) (weakTopology π) x).HasBasis (fun m : ℕ => 1 ≤ m) (fun m => Cset ‖π‖ m x) := by
  have hr0 : 0 ≤ ‖π‖ := norm_nonneg π
  have hself : ∀ (m : ℕ) (f : A L), f ∈ Cset ‖π‖ m f := fun m f =>
    mem_Cset.2 fun n _ => by
      rw [sub_self, norm_zero]
      exact pow_nonneg hr0 m
  unfold weakTopology
  rw [TopologicalSpace.nhds_generateFrom]
  have hmem : ∀ m : ℕ, 1 ≤ m → ∀ f : A L, Cset ‖π‖ m f ∈
      {W : Set (A L) | ∃ f : A L, ∃ m : ℕ, 1 ≤ m ∧
        W = {g : A L | ((g - f : A L) : ℤ → L) ∈ U π m}} :=
    fun m hm f => ⟨f, m, hm, (gen_eq hπ0 f m).symm⟩
  have hdir : DirectedOn (id ⁻¹'o (· ≥ ·)) {s : Set (A L) | x ∈ s ∧ s ∈
      {W : Set (A L) | ∃ f : A L, ∃ m : ℕ, 1 ≤ m ∧
        W = {g : A L | ((g - f : A L) : ℤ → L) ∈ U π m}}} := by
    rintro s₁ ⟨hx₁, f₁, m₁, hm₁, rfl⟩ s₂ ⟨hx₂, f₂, m₂, hm₂, rfl⟩
    rw [gen_eq hπ0] at hx₁ hx₂
    refine ⟨Cset ‖π‖ (max m₁ m₂) x, ⟨hself _ _, hmem _ (le_max_of_le_left hm₁) x⟩, ?_, ?_⟩
    · show Cset ‖π‖ (max m₁ m₂) x ⊆ {g : A L | ((g - f₁ : A L) : ℤ → L) ∈ U π m₁}
      rw [gen_eq hπ0]
      exact Cset_subset hr0 hπ1.le hx₁ (le_max_left _ _)
    · show Cset ‖π‖ (max m₁ m₂) x ⊆ {g : A L | ((g - f₂ : A L) : ℤ → L) ∈ U π m₂}
      rw [gen_eq hπ0]
      exact Cset_subset hr0 hπ1.le hx₂ (le_max_right _ _)
  refine (hasBasis_biInf_principal hdir ⟨Cset ‖π‖ 1 x, hself 1 x, hmem 1 le_rfl x⟩).to_hasBasis
    ?_ ?_
  · rintro s ⟨hxs, f, m, hm, rfl⟩
    rw [gen_eq hπ0] at hxs
    refine ⟨m, hm, ?_⟩
    show Cset ‖π‖ m x ⊆ {g : A L | ((g - f : A L) : ℤ → L) ∈ U π m}
    rw [gen_eq hπ0]
    exact Cset_subset hr0 hπ1.le hxs le_rfl
  · intro m hm
    exact ⟨Cset ‖π‖ m x, ⟨hself m x, hmem m hm x⟩, subset_rfl⟩

/-- The weak topology is a group topology. -/
lemma topAddGroup_of_basis [τ : TopologicalSpace (A L)] {r : ℝ}
    (hB : ∀ x : A L, (𝓝 x).HasBasis (fun m : ℕ => 1 ≤ m) (fun m => Cset r m x)) :
    IsTopologicalAddGroup (A L) where
  continuous_add := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, y⟩
    refine (((hB x).prod_nhds (hB y)).tendsto_iff (hB (x + y))).2
      fun m hm => ⟨(m, m), ⟨hm, hm⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine mem_Cset.2 fun n hn => ?_
    have h1 := mem_Cset.1 ha n hn
    have h2 := mem_Cset.1 hb n hn
    dsimp only
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  continuous_neg := by
    rw [continuous_iff_continuousAt]
    intro x
    refine ((hB x).tendsto_iff (hB (-x))).2 fun m hm => ⟨m, hm, fun a ha => ?_⟩
    refine mem_Cset.2 fun n hn => ?_
    have h1 := mem_Cset.1 ha n hn
    simp only [AddSubgroup.coe_neg, Pi.neg_apply]
    rwa [neg_sub_neg, norm_sub_rev]

/-- Summability of the Cauchy product coefficients in the complete field `L`. -/
lemma summable_conv [CompleteSpace L] {a b : ℤ → L} (ha : a ∈ A L) (hb : b ∈ A L) (n : ℤ) :
    Summable (fun i => a i * b (n - i)) := by
  have ha' := mem_A_iff.1 ha
  have hb' := mem_A_iff.1 hb
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · refine squeeze_zero_norm (fun i => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 ha'.2)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb'.1 _)
  · have h1 : Tendsto (fun i : ℤ => n - i) atTop atBot :=
      tendsto_atTop_atBot.2 fun c => ⟨n - c, fun i hi => by omega⟩
    refine squeeze_zero_norm (fun i => ?_) ((tendsto_zero_iff_norm_tendsto_zero.1 hb'.2).comp h1)
    rw [norm_mul, Function.comp_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha'.1 _)

/-- Steps 5 to 7: the estimate behind the continuity of multiplication. -/
lemma conv_sub_bound [CompleteSpace L] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {a b x y : ℤ → L} (ha : a ∈ A L) (hb : b ∈ A L) (hx : x ∈ A L) (hy : y ∈ A L)
    {m k : ℕ} {N₁ N₂ : ℤ} (hk1 : (m : ℤ) ≤ k) (hk2 : (m : ℤ) - N₁ ≤ k) (hk3 : (m : ℤ) - N₂ ≤ k)
    (hN₁ : ∀ i ≤ N₁, ‖x i‖ ≤ r ^ m) (hN₂ : ∀ j ≤ N₂, ‖y j‖ ≤ r ^ m)
    (hax : ∀ i : ℤ, i < k → ‖a i - x i‖ ≤ r ^ k) (hby : ∀ j : ℤ, j < k → ‖b j - y j‖ ≤ r ^ k)
    (n : ℤ) (hn : n < m) :
    ‖cauchyProduct a b n - cauchyProduct x y n‖ ≤ r ^ m := by
  have ha' := mem_A_iff.1 ha
  have hb' := mem_A_iff.1 hb
  have hx' := mem_A_iff.1 hx
  have hy' := mem_A_iff.1 hy
  have hrk : r ^ k ≤ r ^ m := pow_le_pow_of_le_one hr0 hr1 (by exact_mod_cast hk1)
  show ‖∑' i, a i * b (n - i) - ∑' i, x i * y (n - i)‖ ≤ r ^ m
  rw [← (summable_conv ha hb n).tsum_sub (summable_conv hx hy n)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  have e : a i * b (n - i) - x i * y (n - i) =
      (a i - x i) * (b (n - i) - y (n - i)) + x i * (b (n - i) - y (n - i)) +
        (a i - x i) * y (n - i) := by ring
  have hd1 : ‖a i - x i‖ ≤ 1 := norm_sub_le_one (ha'.1 i) (hx'.1 i)
  have he1 : ‖b (n - i) - y (n - i)‖ ≤ 1 := norm_sub_le_one (hb'.1 _) (hy'.1 _)
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · refine prod_le hd1 he1 ?_
    by_cases hi : i < k
    · exact Or.inl ((hax i hi).trans hrk)
    · exact Or.inr ((hby (n - i) (by omega)).trans hrk)
  · refine prod_le (hx'.1 i) he1 ?_
    by_cases hi : i ≤ N₁
    · exact Or.inl (hN₁ i hi)
    · exact Or.inr ((hby (n - i) (by omega)).trans hrk)
  · refine prod_le hd1 (hy'.1 _) ?_
    by_cases hj : n - i ≤ N₂
    · exact Or.inr (hN₂ _ hj)
    · exact Or.inl ((hax i (by omega)).trans hrk)

/-- Multiplication is continuous. -/
lemma continuousMul_of_basis [CompleteSpace L] [τ : TopologicalSpace (A L)] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hB : ∀ x : A L, (𝓝 x).HasBasis (fun m : ℕ => 1 ≤ m) (fun m => Cset r m x)) :
    ContinuousMul (A L) where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, y⟩
    refine (((hB x).prod_nhds (hB y)).tendsto_iff (hB (x * y))).2 fun m hm => ?_
    have hx := mem_A_iff.1 x.2
    have hy := mem_A_iff.1 y.2
    obtain ⟨N₁, hN₁⟩ := eventually_atBot.1 (small_eventually hx.2 (pow_pos hr0 m))
    obtain ⟨N₂, hN₂⟩ := eventually_atBot.1 (small_eventually hy.2 (pow_pos hr0 m))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = m + (-N₁).toNat + (-N₂).toNat := ⟨_, rfl⟩
    have t1 := Int.self_le_toNat (-N₁)
    have t2 := Int.self_le_toNat (-N₂)
    have hk1 : (m : ℤ) ≤ k := by rw [hk]; push_cast; omega
    have hk2 : (m : ℤ) - N₁ ≤ k := by rw [hk]; push_cast; omega
    have hk3 : (m : ℤ) - N₂ ≤ k := by rw [hk]; push_cast; omega
    refine ⟨(k, k), ⟨by omega, by omega⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine mem_Cset.2 fun n hn => ?_
    exact conv_sub_bound hr0.le hr1 a.2 b.2 x.2 y.2 hk1 hk2 hk3 hN₁ hN₂
      (mem_Cset.1 ha) (mem_Cset.1 hb) n hn

/-- Step 3: Hausdorff. -/
lemma t2_of_basis [τ : TopologicalSpace (A L)] [IsTopologicalAddGroup (A L)] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hB : (𝓝 (0 : A L)).HasBasis (fun m : ℕ => 1 ≤ m) (fun m => Cset r m 0)) :
    T2Space (A L) := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => ?_
  obtain ⟨n, hn⟩ : ∃ n, (x : ℤ → L) n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (Subtype.ext (funext h))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hn) hr1
  have t := Int.self_le_toNat n
  have hm : n < ((k + n.toNat + 1 : ℕ) : ℤ) := by push_cast; omega
  refine ⟨Cset r (k + n.toNat + 1) 0, hB.mem_of_mem (by omega), fun hmem => ?_⟩
  have h1 : ‖(x : ℤ → L) n‖ ≤ r ^ (k + n.toNat + 1) := by
    simpa using mem_Cset.1 hmem n hm
  have h2 : r ^ (k + n.toNat + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
  linarith

/-- Step 4: coefficientwise limits of a Cauchy filter. -/
lemma exists_limit [CompleteSpace L] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (F : Filter (A L))
    [F.NeBot]
    (hc : ∀ m : ℕ, 1 ≤ m → ∃ t ∈ F, ∀ f ∈ t, ∀ g ∈ t, ∀ n : ℤ, n < m →
      ‖(f : ℤ → L) n - (g : ℤ → L) n‖ ≤ r ^ m) :
    ∃ x : A L, ∀ m : ℕ, 1 ≤ m → Cset r m x ∈ F := by
  have lev : ∀ ε : ℝ, 0 < ε → ∀ n : ℤ, ∃ m : ℕ, 1 ≤ m ∧ n < m ∧ r ^ m < ε := by
    intro ε hε n
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr1
    have t := Int.self_le_toNat n
    refine ⟨k + n.toNat + 1, by omega, by push_cast; omega, lt_of_le_of_lt
      (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) hk⟩
  have hcau : ∀ n : ℤ, Cauchy (map (fun f : A L => (f : ℤ → L) n) F) := by
    intro n
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨m, hm1, hnm, hmε⟩ := lev ε hε n
    obtain ⟨t, ht, htc⟩ := hc m hm1
    refine ⟨(fun f : A L => (f : ℤ → L) n) '' t, image_mem_map ht, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (htc f hf g hg n hnm) hmε
  choose a ha using fun n => CompleteSpace.complete (hcau n)
  have hbound : ∀ m : ℕ, ∀ t ∈ F, (∀ f ∈ t, ∀ g ∈ t, ∀ n : ℤ, n < m →
      ‖(f : ℤ → L) n - (g : ℤ → L) n‖ ≤ r ^ m) →
      ∀ f ∈ t, ∀ n : ℤ, n < m → ‖a n - (f : ℤ → L) n‖ ≤ r ^ m := by
    intro m t ht htc f hf n hn
    have hev : ∀ᶠ g : A L in F, (g : ℤ → L) n ∈ Metric.closedBall ((f : ℤ → L) n) (r ^ m) := by
      filter_upwards [ht] with g hg
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact htc g hg f hf n hn
    have h := Metric.isClosed_closedBall.mem_of_tendsto (ha n) hev
    rwa [Metric.mem_closedBall, dist_eq_norm] at h
  have haA : a ∈ A L := by
    refine mem_A_iff.2 ⟨fun n => ?_, ?_⟩
    · have hev : ∀ᶠ g : A L in F, (g : ℤ → L) n ∈ Metric.closedBall (0 : L) 1 :=
        Eventually.of_forall fun g => mem_closedBall_zero_iff.2 ((mem_A_iff.1 g.2).1 n)
      exact mem_closedBall_zero_iff.1 (Metric.isClosed_closedBall.mem_of_tendsto (ha n) hev)
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm1, -, hmε⟩ := lev ε hε 0
      obtain ⟨t, ht, htc⟩ := hc m hm1
      obtain ⟨f, hf⟩ := F.nonempty_of_mem ht
      have hfd := Metric.tendsto_nhds.1 (mem_A_iff.1 f.2).2 ε hε
      filter_upwards [hfd, eventually_lt_atBot (m : ℤ)] with n hn1 hn2
      rw [dist_zero_right] at hn1 ⊢
      have h1 := hbound m t ht htc f hf n hn2
      calc ‖a n‖ = ‖(a n - (f : ℤ → L) n) + (f : ℤ → L) n‖ := by rw [sub_add_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ < ε := max_lt (lt_of_le_of_lt h1 hmε) hn1
  refine ⟨⟨a, haA⟩, fun m hm => ?_⟩
  obtain ⟨t, ht, htc⟩ := hc m hm
  refine mem_of_superset ht fun f hf => mem_Cset.2 fun n hn => ?_
  rw [norm_sub_rev]
  exact hbound m t ht htc f hf n hn

/-- Step 4: completeness for the uniformity of the topological group. -/
lemma complete_of_basis [CompleteSpace L] [τ : TopologicalSpace (A L)]
    [hG : IsTopologicalAddGroup (A L)] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hB : ∀ x : A L, (𝓝 x).HasBasis (fun m : ℕ => 1 ≤ m) (fun m => Cset r m x)) :
    @CompleteSpace (A L) (IsTopologicalAddGroup.rightUniformSpace (A L)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace (A L)
  refine ⟨fun {F} hF => ?_⟩
  haveI := hF.1
  have hc : ∀ m : ℕ, 1 ≤ m → ∃ t ∈ F, ∀ f ∈ t, ∀ g ∈ t, ∀ n : ℤ, n < m →
      ‖(f : ℤ → L) n - (g : ℤ → L) n‖ ≤ r ^ m := by
    intro m hm
    have h1 : (fun p : A L × A L => p.2 + -p.1) ⁻¹' Cset r m 0 ∈ 𝓤 (A L) :=
      preimage_mem_comap ((hB 0).mem_of_mem hm)
    obtain ⟨t, ht, hts⟩ := mem_prod_same_iff.1 (hF.2 h1)
    refine ⟨t, ht, fun f hf g hg n hn => ?_⟩
    have h2 := mem_Cset.1 (hts (Set.mk_mem_prod hg hf)) n hn
    simpa [sub_eq_add_neg] using h2
  obtain ⟨x, hx⟩ := exists_limit hr0 hr1 F hc
  exact ⟨x, (hB x).ge_iff.2 hx⟩

lemma final [CompleteSpace L] {π : L} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) :
    ∃ hG : @IsTopologicalAddGroup (A L) (weakTopology π) _,
        (@nhds (A L) (weakTopology π) 0).HasBasis (fun m : ℕ => 1 ≤ m)
          (fun m => {f : A L | (f : ℤ → L) ∈ U π m}) ∧
        @ContinuousMul (A L) (weakTopology π) _ ∧
        @T2Space (A L) (weakTopology π) ∧
        @CompleteSpace (A L)
          (@IsTopologicalAddGroup.rightUniformSpace (A L) _ (weakTopology π) hG) := by
  have hr0 : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  have hB := nhds_basis hπ0 hπ1
  have hG := topAddGroup_of_basis (τ := weakTopology π) hB
  have hB0 : (@nhds (A L) (weakTopology π) 0).HasBasis (fun m : ℕ => 1 ≤ m)
      (fun m => {f : A L | (f : ℤ → L) ∈ U π m}) := by
    have e : ∀ m : ℕ, {f : A L | (f : ℤ → L) ∈ U π m} = Cset ‖π‖ m 0 := by
      intro m
      rw [← gen_eq hπ0 0 m]
      simp only [sub_zero]
    simp only [e]
    exact hB 0
  exact ⟨hG, hB0, continuousMul_of_basis (τ := weakTopology π) hr0 hπ1.le hB,
    t2_of_basis (τ := weakTopology π) hr0.le hπ1 (hB 0),
    complete_of_basis (τ := weakTopology π) hr0 hπ1 hB⟩

end OMA.S_mo_289447.Aux

theorem OMA.solution : type_of% @OMA.S_mo_289447.main := by
  intro p _ L _ _ _ _ π hπ hπO
  haveI : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  have hπ0 : π ≠ 0 := by
    intro h
    obtain ⟨y, -, hy⟩ := hπO (algebraMap ℚ_[p] L p) (by
      rw [norm_algebraMap']
      exact Padic.norm_p_lt_one)
    rw [h, zero_mul] at hy
    exact (map_ne_zero (algebraMap ℚ_[p] L)).2
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hy
  exact OMA.S_mo_289447.Aux.final hπ0 hπ
