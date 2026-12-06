import OMAStatements.S_mo_154427
import Mathlib

open OMA.S_mo_154427

namespace OMA.P_mo_154427
noncomputable section

lemma clamp_lip (u v : ℝ) :
    |max (-1 : ℝ) (min 1 u) - max (-1 : ℝ) (min 1 v)| ≤ |u - v| := by
  have h0 : 0 ≤ |u - v| := abs_nonneg _
  have h1 : u - v ≤ |u - v| := le_abs_self _
  have h2 : -(u - v) ≤ |u - v| := neg_le_abs _
  simp only [abs_sub_le_iff, min_def, max_def]
  split_ifs <;> constructor <;> linarith

lemma clamp_err {t u : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |t - max (-1 : ℝ) (min 1 u)| ≤ |t - u| := by
  rcases ht with ⟨ht1, ht2⟩
  have h0 : 0 ≤ |t - u| := abs_nonneg _
  have h1 : t - u ≤ |t - u| := le_abs_self _
  have h2 : -(t - u) ≤ |t - u| := neg_le_abs _
  simp only [abs_sub_le_iff, min_def, max_def]
  split_ifs <;> constructor <;> linarith

def mcshane {X : Type} [MetricSpace X] (s : Finset X) (hs : s.Nonempty) (a : X → ℝ) : Lip X :=
  ⟨fun x => max (-1) (min 1 (s.inf' hs (fun y => a y + dist x y))),
   by
     refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
     simp only [NNReal.coe_one, one_mul, Real.dist_eq]
     let g : X → ℝ := fun x => s.inf' hs (fun y => a y + dist x y)
     have hg : ∀ u v : X, g u ≤ g v + dist u v := fun u v => by
       rw [← sub_le_iff_le_add]
       refine Finset.le_inf' hs _ fun y hy => ?_
       rw [sub_le_iff_le_add]
       have h1 : g u ≤ a y + dist u y := Finset.inf'_le (fun y => a y + dist u y) hy
       have h2 : dist u y ≤ dist v y + dist u v := by
         simpa [add_comm] using dist_triangle u v y
       linarith
     have hdist : |g x₁ - g x₂| ≤ dist x₁ x₂ :=
       abs_sub_le_iff.mpr ⟨by linarith [hg x₁ x₂], by linarith [hg x₂ x₁, dist_comm x₁ x₂]⟩
     exact (clamp_lip (g x₁) (g x₂)).trans hdist,
   fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma mcshane_approx {X : Type} [MetricSpace X] {s : Finset X} (hs : s.Nonempty)
    {a : X → ℝ} {r : ℝ} {f : Lip X} (hc : BaseCover r s)
    (ha : ∀ y ∈ s, |f.1 y - a y| ≤ r) (x : X) :
    |f.1 x - (mcshane s hs a).1 x| ≤ 3 * r := by
  refine (clamp_err (f.2.2 x)).trans ?_
  rcases hc x with ⟨y₀, hy₀, hxy₀⟩
  have hlip : ∀ y : X, |f.1 x - f.1 y| ≤ dist x y := fun y => by
    have := f.2.1.dist_le_mul x y
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using this
  have h_up : s.inf' hs (fun y => a y + dist x y) ≤ f.1 x + 3 * r := by
    have h1 : s.inf' hs (fun y => a y + dist x y) ≤ a y₀ + dist x y₀ :=
      Finset.inf'_le (fun y => a y + dist x y) hy₀
    have h2 : |f.1 y₀ - a y₀| ≤ r := ha y₀ hy₀
    have h3 : |f.1 x - f.1 y₀| ≤ dist x y₀ := hlip y₀
    rw [abs_le] at h2 h3
    linarith
  have h_lo : f.1 x - 3 * r ≤ s.inf' hs (fun y => a y + dist x y) := by
    refine Finset.le_inf' hs _ fun y hy => ?_
    have h2 : |f.1 y - a y| ≤ r := ha y hy
    have h3 : |f.1 x - f.1 y| ≤ dist x y := hlip y
    have hr : 0 ≤ r := le_trans dist_nonneg hxy₀
    rw [abs_le] at h2 h3
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

lemma mesh_succ (n : ℕ) : mesh n = 2 * mesh (n + 1) := by
  unfold mesh
  have h : (-(n : ℤ)) = 1 + (-((n + 1 : ℕ) : ℤ)) := by omega
  rw [h, zpow_add₀ (by norm_num), zpow_one]

lemma funCover_mono {X : Type} [MetricSpace X] {r : ℝ} {M₁ M₂ : ℕ}
    (h : FunCover (X := X) r M₁) (hM : M₁ ≤ M₂) : FunCover (X := X) r M₂ := by
  rcases h with ⟨s, hs, hcov⟩
  exact ⟨s, hs.trans hM, hcov⟩

lemma part1 {X : Type} [MetricSpace X] [Nonempty X] :
    ∀ (n : ℕ) (s : ℕ → Finset X),
      (∀ i ≤ n, BaseCover (mesh i) (s i)) →
      FunCover (X := X) (3 * mesh n) (8 ^ (∑ i ∈ Finset.range (n + 1), (s i).card)) := by
  classical
  intro n s hs
  have hs_ne : ∀ i ≤ n, (s i).Nonempty := fun i hi => by
    obtain ⟨x⟩ := ‹Nonempty X›
    rcases hs i hi x with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  let parent : ℕ → X → X := fun i y =>
    if h : i ≤ n then (hs i h y).choose else y
  have hparent_mem : ∀ i ≤ n, ∀ y, parent i y ∈ s i := fun i hi y => by
    simp only [parent, dif_pos hi]
    exact (hs i hi y).choose_spec.1
  have hparent_dist : ∀ i ≤ n, ∀ y, dist y (parent i y) ≤ mesh i := fun i hi y => by
    simp only [parent, dif_pos hi]
    exact (hs i hi y).choose_spec.2
  let Code := ∀ i : Fin (n + 1), s i.1 → Fin 8
  let decode : Code → ℕ → X → ℝ := fun c i =>
    Nat.rec (fun _ => 0) (fun k prev y =>
      if hk : k + 1 < n + 1 then
        if hy : y ∈ s (k + 1) then
          prev (parent k y) + (((c ⟨k + 1, hk⟩ ⟨y, hy⟩ : ℕ) : ℝ) - 7 / 2) * mesh (k + 1)
        else 0
      else 0) i
  let g_of : Code → Lip X := fun c => mcshane (s n) (hs_ne n le_rfl) (decode c n)
  refine ⟨Finset.univ.image g_of, ?_, ?_⟩
  · calc (Finset.univ.image g_of).card
        ≤ (Finset.univ : Finset Code).card := Finset.card_image_le
      _ = Fintype.card Code := Finset.card_univ
      _ = ∏ i : Fin (n + 1), Fintype.card (s i.1 → Fin 8) := Fintype.card_pi
      _ = ∏ i : Fin (n + 1), 8 ^ (s i.1).card := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      _ = 8 ^ (∑ i : Fin (n + 1), (s i.1).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = 8 ^ (∑ i ∈ Finset.range (n + 1), (s i).card) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (s i).card)]
  · intro f
    let step : ℕ → (X → ℝ) × (X → Fin 8) :=
      Nat.rec (fun _ => 0, fun _ => 0) fun k prev =>
        (fun y =>
          let d := f.1 y - prev.1 (parent k y)
          let idx := min 7 ⌊d / mesh (k + 1) + 4⌋₊
          prev.1 (parent k y) + ((idx : ℝ) - 7 / 2) * mesh (k + 1),
         fun y =>
          let d := f.1 y - prev.1 (parent k y)
          let idx := min 7 ⌊d / mesh (k + 1) + 4⌋₊
          ⟨idx, Nat.lt_succ_of_le (min_le_left _ _)⟩)
    let c : Code := fun i y => (step i.1).2 y.1
    have h_eq : ∀ i ≤ n, ∀ y ∈ s i, decode c i y = (step i).1 y := by
      intro i
      induction i with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro hk y hy
        have hk' : k + 1 < n + 1 := Nat.lt_succ_of_le hk
        have hkn : k ≤ n := Nat.le_of_succ_le hk
        change (if h : k + 1 < n + 1 then
                  if hy' : y ∈ s (k + 1) then
                    decode c k (parent k y) + (((c ⟨k + 1, h⟩ ⟨y, hy'⟩ : ℕ) : ℝ) - 7 / 2) * mesh (k + 1)
                  else 0
                else 0) = (step (k + 1)).1 y
        rw [dif_pos hk', dif_pos hy]
        rw [ih hkn (parent k y) (hparent_mem k hkn y)]
    have h_err : ∀ i ≤ n, ∀ y ∈ s i, |f.1 y - (step i).1 y| ≤ mesh i := by
      intro i
      induction i with
      | zero =>
        intro _ y _
        have hf := f.2.2 y
        have hm : mesh 0 = 1 := by simp [mesh]
        rw [hm]
        change |f.1 y - 0| ≤ 1
        rw [sub_zero, abs_le]
        exact ⟨hf.1, hf.2⟩
      | succ k ih =>
        intro hk y _
        have hkn : k ≤ n := Nat.le_of_succ_le hk
        have h1 : |f.1 (parent k y) - (step k).1 (parent k y)| ≤ mesh k :=
          ih hkn (parent k y) (hparent_mem k hkn y)
        have h2 : |f.1 y - f.1 (parent k y)| ≤ mesh k := by
          have hl := f.2.1.dist_le_mul y (parent k y)
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hl
          exact hl.trans (hparent_dist k hkn y)
        set d : ℝ := f.1 y - (step k).1 (parent k y)
        set m : ℝ := mesh (k + 1)
        have hm : 0 < m := mesh_pos (k + 1)
        have hd : |d| ≤ 4 * m := by
          have h_tri : |d| ≤ |f.1 y - f.1 (parent k y)| + |f.1 (parent k y) - (step k).1 (parent k y)| := by
            simpa [d, sub_eq_add_neg, add_assoc] using abs_sub_le (f.1 y) (f.1 (parent k y)) ((step k).1 (parent k y))
          have hmk : mesh k = 2 * m := mesh_succ k
          linarith
        set idx : ℕ := min 7 ⌊d / m + 4⌋₊
        have hu_bound : 0 ≤ d / m + 4 ∧ d / m + 4 ≤ 8 := by
          rw [abs_le] at hd
          constructor
          · have : -4 ≤ d / m := (le_div_iff₀ hm).mpr (by linarith)
            linarith
          · have : d / m ≤ 4 := (div_le_iff₀ hm).mpr (by linarith)
            linarith
        have h_idx_err : |d / m - ((idx : ℝ) - 7 / 2)| ≤ 1 := by
          by_cases htop : 8 ≤ d / m + 4
          · have hu4 : d / m + 4 = 8 := le_antisymm hu_bound.2 htop
            have hfl : ⌊d / m + 4⌋₊ = 8 := by rw [hu4]; norm_num
            have hidx : idx = 7 := by simp [idx, hfl]
            rw [hidx]
            have : d / m = 4 := by linarith
            rw [this]
            norm_num
          · push_neg at htop
            have hfl_lt : ⌊d / m + 4⌋₊ < 8 := Nat.floor_lt hu_bound.1 |>.mpr (by exact_mod_cast htop)
            have hidx : idx = ⌊d / m + 4⌋₊ := min_eq_right (Nat.le_of_lt_succ hfl_lt)
            rw [hidx]
            have hfl1 : (⌊d / m + 4⌋₊ : ℝ) ≤ d / m + 4 := Nat.floor_le hu_bound.1
            have hfl2 : d / m + 4 < (⌊d / m + 4⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            rw [abs_le]
            constructor <;> linarith
        have h_step_eq : f.1 y - (step (k + 1)).1 y = (d / m - ((idx : ℝ) - 7 / 2)) * m := by
          change f.1 y - ((step k).1 (parent k y) + ((idx : ℝ) - 7 / 2) * m) = _
          have hm0 : m ≠ 0 := hm.ne'
          field_simp [hm0]
          ring
        rw [h_step_eq, abs_mul, abs_of_pos hm]
        calc |d / m - ((idx : ℝ) - 7 / 2)| * m ≤ 1 * m := by nlinarith
          _ = m := one_mul m
    refine ⟨g_of c, Finset.mem_image_of_mem g_of (Finset.mem_univ c), fun x => ?_⟩
    refine mcshane_approx (hs_ne n le_rfl) (hs n le_rfl) (fun y hy => ?_) x
    rw [h_eq n le_rfl y hy]
    exact h_err n le_rfl y hy

lemma sum_geom_le {K n : ℕ} (hK : 2 ≤ K) :
    ∑ i ∈ Finset.range (n + 1), K ^ i ≤ 2 * K ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc (∑ i ∈ Finset.range (k + 1), K ^ i) + K ^ (k + 1)
        ≤ 2 * K ^ k + K ^ (k + 1) := by gcongr
      _ ≤ K * K ^ k + K ^ (k + 1) := by gcongr
      _ = 2 * K ^ (k + 1) := by rw [← pow_succ']; ring

lemma part2 {X : Type} [MetricSpace X] [Nonempty X]
    (hdiam : ∀ x y : X, dist x y ≤ 1) :
    ∀ (K : ℕ), 2 ≤ K →
      (∀ (x : X) (r : ℝ), 0 < r → ∃ s : Finset X, s.card ≤ K ∧
        ∀ y : X, dist y x ≤ r → ∃ z ∈ s, dist y z ≤ r / 2) →
      ∀ n : ℕ, FunCover (X := X) (3 * mesh n) (8 ^ (2 * K ^ n)) := by
  classical
  intro K hK hdoub n
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let nextCover : ℕ → Finset X → Finset X := fun i s =>
    s.biUnion fun z => (hdoub z (mesh i) (mesh_pos i)).choose
  let s_seq : ℕ → Finset X := Nat.rec {x₀} nextCover
  have hbase : ∀ i, BaseCover (mesh i) (s_seq i) := by
    intro i
    induction i with
    | zero =>
      intro y
      refine ⟨x₀, Finset.mem_singleton_self x₀, ?_⟩
      simpa [mesh] using hdiam y x₀
    | succ k ih =>
      intro y
      rcases ih y with ⟨z, hz, hyz⟩
      have hspec := (hdoub z (mesh k) (mesh_pos k)).choose_spec
      rcases hspec.2 y hyz with ⟨w, hw, hyw⟩
      refine ⟨w, Finset.mem_biUnion.mpr ⟨z, hz, hw⟩, ?_⟩
      have hmk : mesh k / 2 = mesh (k + 1) := by rw [mesh_succ k]; ring
      rwa [hmk] at hyw
  have hcard : ∀ i, (s_seq i).card ≤ K ^ i := by
    intro i
    induction i with
    | zero => simp [s_seq]
    | succ k ih =>
      calc (s_seq (k + 1)).card
          = (nextCover k (s_seq k)).card := rfl
        _ ≤ ∑ z ∈ s_seq k, ((hdoub z (mesh k) (mesh_pos k)).choose).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ s_seq k, K := Finset.sum_le_sum fun z _ =>
            (hdoub z (mesh k) (mesh_pos k)).choose_spec.1
        _ = (s_seq k).card * K := by simp
        _ ≤ K ^ k * K := Nat.mul_le_mul_right K ih
        _ = K ^ (k + 1) := by rw [pow_succ]
  have hsum : ∑ i ∈ Finset.range (n + 1), (s_seq i).card ≤ 2 * K ^ n :=
    (Finset.sum_le_sum fun i _ => hcard i).trans (sum_geom_le hK)
  exact funCover_mono (part1 n s_seq fun i _ => hbase i) (Nat.pow_le_pow_right (by omega) hsum)

lemma part3 {X : Type} [MetricSpace X] [Nonempty X] :
    ∀ (r : ℝ) (t : Finset X), 0 < r → 3 * r ≤ 1 →
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → 3 * r ≤ dist x y) →
      ¬ ∃ M : ℕ, M < 2 ^ t.card ∧ FunCover (X := X) r M := by
  classical
  rintro r t hr hr3 hsep ⟨M, hM, ⟨s, hs_card, hcov⟩⟩
  by_cases ht : t.Nonempty
  · let val_c : (t → Bool) → X → ℝ := fun c y =>
      if hy : y ∈ t then if c ⟨y, hy⟩ then (3 / 2 : ℝ) * r else -((3 / 2 : ℝ) * r) else 0
    let f_of : (t → Bool) → Lip X := fun c => mcshane t ht (val_c c)
    have hf_eval : ∀ (c : t → Bool) (y : X) (hy : y ∈ t), (f_of c).1 y = val_c c y := by
      intro c y hy
      change max (-1) (min 1 (t.inf' ht (fun z => val_c c z + dist y z))) = val_c c y
      have hinf : t.inf' ht (fun z => val_c c z + dist y z) = val_c c y := by
        apply le_antisymm
        · calc t.inf' ht (fun z => val_c c z + dist y z)
              ≤ val_c c y + dist y y := Finset.inf'_le (fun z => val_c c z + dist y z) hy
            _ = val_c c y := by simp
        · refine Finset.le_inf' ht _ fun z hz => ?_
          by_cases hzy : y = z
          · subst hzy; simp
          · have hdist : 3 * r ≤ dist y z := hsep y hy z hz hzy
            have hdiff : val_c c y - val_c c z ≤ 3 * r := by
              simp only [val_c, dif_pos hy, dif_pos hz]
              split_ifs <;> linarith
            linarith
      rw [hinf]
      have hmem : val_c c y ∈ Set.Icc (-1 : ℝ) 1 := by
        simp only [val_c, dif_pos hy]
        split_ifs <;> constructor <;> linarith
      rw [min_eq_right hmem.2, max_eq_right hmem.1]
    let pick : (t → Bool) → s := fun c =>
      ⟨(hcov (f_of c)).choose, (hcov (f_of c)).choose_spec.1⟩
    have hcard_lt : Fintype.card s < Fintype.card (t → Bool) := by
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      exact hs_card.trans_lt hM
    obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick hcard_lt
    have hdiff : ∃ y : t, c₁ y ≠ c₂ y := Function.ne_iff.mp hne
    rcases hdiff with ⟨⟨y, hy⟩, hcy⟩
    have h1 : |(f_of c₁).1 y - (pick c₁).1.1 y| ≤ r :=
      (hcov (f_of c₁)).choose_spec.2 y
    have h2 : |(f_of c₂).1 y - (pick c₂).1.1 y| ≤ r :=
      (hcov (f_of c₂)).choose_spec.2 y
    have hp : (pick c₁).1 = (pick c₂).1 := congrArg Subtype.val heq
    rw [← hp] at h2
    have h12 : |(f_of c₁).1 y - (f_of c₂).1 y| ≤ 2 * r := by
      have htri := abs_sub_le ((f_of c₁).1 y) ((pick c₁).1.1 y) ((f_of c₂).1 y)
      rw [abs_sub_comm ((pick c₁).1.1 y) ((f_of c₂).1 y)] at htri
      linarith
    rw [hf_eval c₁ y hy, hf_eval c₂ y hy] at h12
    simp only [val_c, dif_pos hy] at h12
    cases hc1 : c₁ ⟨y, hy⟩ <;> cases hc2 : c₂ ⟨y, hy⟩
    · exact hcy (hc1.trans hc2.symm)
    · simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at h12
      have hval : |-((3 / 2 : ℝ) * r) - (3 / 2 : ℝ) * r| = 3 * r := by
        have : -((3 / 2 : ℝ) * r) - (3 / 2 : ℝ) * r = -(3 * r) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]
      linarith
    · simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at h12
      have hval : |(3 / 2 : ℝ) * r - -((3 / 2 : ℝ) * r)| = 3 * r := by
        have : (3 / 2 : ℝ) * r - -((3 / 2 : ℝ) * r) = 3 * r := by ring
        rw [this, abs_of_pos (by linarith)]
      linarith
    · exact hcy (hc1.trans hc2.symm)
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    subst ht
    simp only [Finset.card_empty, pow_zero, Nat.lt_one_iff] at hM
    subst hM
    rw [Nat.le_zero, Finset.card_eq_zero] at hs_card
    subst hs_card
    let f₀ : Lip X := ⟨fun _ => 0, LipschitzWith.const' 0, fun _ => ⟨by norm_num, by norm_num⟩⟩
    rcases hcov f₀ with ⟨g, hg, _⟩
    exact Finset.notMem_empty g hg

end
end OMA.P_mo_154427

theorem OMA.solution : type_of% @OMA.S_mo_154427.main := by
  intro X _ _ hdiam
  exact ⟨OMA.P_mo_154427.part1, OMA.P_mo_154427.part2 hdiam, OMA.P_mo_154427.part3⟩
