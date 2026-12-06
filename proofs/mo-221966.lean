import OMAStatements.S_mo_221966
import Mathlib

/-!
# Proof of the ribbon Schur expansion in complete homogeneous polynomials

We prove `OMA.S_mo_221966.main`:
1. Express `hsymm (Fin N) ℤ k` as the sum of `∏ i : Fin k, X (f i)` over all monotone functions
   `f : Fin k → Fin N`, via sorting `Sym (Fin N) k` using `Multiset.sort`.
2. For `T ⊆ Finset.Ioo 0 n`, partition `Finset.range n` into half-open blocks
   `Finset.Ico b (nextBd n T b)` for `b ∈ insert 0 T`, and distribute the product in `hProd n N T`
   to show `hProd n N T = ∑ w with IsWeak n N T w, ∏ i, X (w i)`.
3. Swap sums over `T ∈ D.powerset` and `w : Fin n → Fin N` and evaluate the inner inclusion-exclusion
   alternating sum over `{T ⊆ D | descInD w ⊆ T}` to recover `ribbon n N D`.
-/

namespace OMA.S_mo_221966

open MvPolynomial

section Helpers

lemma hsymm_eq_sum_monotone (N k : ℕ) :
    hsymm (Fin N) ℤ k =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin N => Monotone f), ∏ i, X (f i) := by
  unfold hsymm
  symm
  refine Finset.sum_bij
    (fun (f : Fin k → Fin N) _ => (⟨Multiset.ofList (List.ofFn f), by simp⟩ : Sym (Fin N) k))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hf₁m : Monotone f₁ := (Finset.mem_filter.mp hf₁).2
    have hf₂m : Monotone f₂ := (Finset.mem_filter.mp hf₂).2
    have hperm : (List.ofFn f₁).Perm (List.ofFn f₂) := by
      have hcoe : (Multiset.ofList (List.ofFn f₁)) = Multiset.ofList (List.ofFn f₂) :=
        congrArg Subtype.val hEq
      exact Multiset.coe_eq_coe.mp hcoe
    have hp₁ : (List.ofFn f₁).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_get]
      intro i j hij
      simp only [List.get_ofFn]
      exact hf₁m (Fin.le_of_lt (by simpa using hij))
    have hp₂ : (List.ofFn f₂).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_get]
      intro i j hij
      simp only [List.get_ofFn]
      exact hf₂m (Fin.le_of_lt (by simpa using hij))
    have hlist : List.ofFn f₁ = List.ofFn f₂ :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hp₁ hp₂
    exact List.ofFn_injective hlist
  · intro s _
    let L : List (Fin N) := (s : Multiset (Fin N)).sort (· ≤ ·)
    have hL_len : L.length = k := by
      simp [L, Multiset.length_sort]
    let f : Fin k → Fin N := fun i => L[i.1]'(by rw [hL_len]; exact i.2)
    have hf_mono : Monotone f := by
      intro i j hij
      have hpair : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort (s : Multiset (Fin N)) (· ≤ ·)
      rw [List.pairwise_iff_get] at hpair
      rcases eq_or_lt_of_le hij with rfl | hij_lt
      · exact le_rfl
      · exact hpair ⟨i.1, by rw [hL_len]; exact i.2⟩ ⟨j.1, by rw [hL_len]; exact j.2⟩ hij_lt
    have hL_ofFn : List.ofFn f = L := by
      refine List.ext_get (by simp [hL_len]) ?_
      intro i hi₁ hi₂
      simp [f]
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mono⟩, ?_⟩
    apply Subtype.ext
    change Multiset.ofList (List.ofFn f) = (s : Multiset (Fin N))
    rw [hL_ofFn]
    exact Multiset.sort_eq (s : Multiset (Fin N)) (· ≤ ·)
  · intro f _
    change ∏ i : Fin k, X (f i) = (Multiset.map X (Multiset.ofList (List.ofFn f))).prod
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl

lemma b_lt_n {n : ℕ} {T : Finset ℕ} (hn : 0 < n) (hT : T ⊆ Finset.Ioo 0 n)
    {b : ℕ} (hb : b ∈ insert 0 T) : b < n := by
  rcases Finset.mem_insert.mp hb with rfl | hbT
  · exact hn
  · exact (Finset.mem_Ioo.mp (hT hbT)).2

lemma b_lt_nextBd {n : ℕ} {T : Finset ℕ} (hn : 0 < n) (hT : T ⊆ Finset.Ioo 0 n)
    {b : ℕ} (hb : b ∈ insert 0 T) : b < nextBd n T b := by
  unfold nextBd
  rw [Finset.lt_min'_iff]
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hcF
  · exact b_lt_n hn hT hb
  · exact (Finset.mem_filter.mp hcF).2

lemma nextBd_le_n (n : ℕ) (T : Finset ℕ) (b : ℕ) : nextBd n T b ≤ n :=
  Finset.min'_le _ n (Finset.mem_insert_self _ _)

lemma add_lt_n_of_lt_blockLen {n : ℕ} {T : Finset ℕ} (hn : 0 < n) (hT : T ⊆ Finset.Ioo 0 n)
    {b r : ℕ} (hb : b ∈ insert 0 T) (hr : r < blockLen n T b) : b + r < n := by
  have hlt := b_lt_nextBd hn hT hb
  have hle := nextBd_le_n n T b
  unfold blockLen at hr
  omega

def blockOf (_n : ℕ) (T : Finset ℕ) (j : ℕ) : ℕ :=
  ((insert 0 T).filter (fun t => t ≤ j)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Nat.zero_le _⟩⟩

lemma blockOf_mem (n : ℕ) (T : Finset ℕ) (j : ℕ) : blockOf n T j ∈ insert 0 T := by
  unfold blockOf
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

lemma blockOf_le (n : ℕ) (T : Finset ℕ) (j : ℕ) : blockOf n T j ≤ j := by
  unfold blockOf
  exact (Finset.mem_filter.mp
    (Finset.max'_mem ((insert 0 T).filter (fun t => t ≤ j))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Nat.zero_le _⟩⟩)).2

lemma lt_nextBd_blockOf {n : ℕ} (T : Finset ℕ) {j : ℕ} (hj : j < n) :
    j < nextBd n T (blockOf n T j) := by
  by_contra hle
  have hle' : nextBd n T (blockOf n T j) ≤ j := le_of_not_gt hle
  have hlt_n : nextBd n T (blockOf n T j) < n := lt_of_le_of_lt hle' hj
  have hmem : nextBd n T (blockOf n T j) ∈
      insert n (T.filter (fun c => blockOf n T j < c)) :=
    Finset.min'_mem (insert n (T.filter (fun c => blockOf n T j < c)))
      (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with hEq | hF
  · omega
  · have hmemT : nextBd n T (blockOf n T j) ∈ T := (Finset.mem_filter.mp hF).1
    have hgt : blockOf n T j < nextBd n T (blockOf n T j) := (Finset.mem_filter.mp hF).2
    have hle_max : nextBd n T (blockOf n T j) ≤ blockOf n T j :=
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hmemT, hle'⟩)
    omega

lemma blockOf_add {n : ℕ} (T : Finset ℕ) {b r : ℕ} (hb : b ∈ insert 0 T)
    (hr : r < blockLen n T b) : blockOf n T (b + r) = b := by
  apply le_antisymm
  · by_contra hgt
    have hlt : b < blockOf n T (b + r) := lt_of_not_ge hgt
    have hmem_ins : blockOf n T (b + r) ∈ insert 0 T := blockOf_mem n T (b + r)
    have hmemT : blockOf n T (b + r) ∈ T := by
      rcases Finset.mem_insert.mp hmem_ins with h0 | hT
      · omega
      · exact hT
    have hmin_le : nextBd n T b ≤ blockOf n T (b + r) :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmemT, hlt⟩))
    have hle_br : blockOf n T (b + r) ≤ b + r := blockOf_le n T (b + r)
    unfold blockLen at hr
    omega
  · exact Finset.le_max' _ b (Finset.mem_filter.mpr ⟨hb, Nat.le_add_right _ _⟩)

def IsWeak (n N : ℕ) (T : Finset ℕ) (w : Fin n → Fin N) : Prop :=
  ∀ i k : Fin n, k.val = i.val + 1 → k.val ∉ T → w i ≤ w k

instance (n N : ℕ) (T : Finset ℕ) : DecidablePred (IsWeak n N T) :=
  fun _ => inferInstanceAs
    (Decidable (∀ i k : Fin n, k.val = i.val + 1 → k.val ∉ T → _))

lemma monotone_block_of_isWeak {n N : ℕ} {T : Finset ℕ} (hn : 0 < n)
    (hT : T ⊆ Finset.Ioo 0 n) {w : Fin n → Fin N} (hw : IsWeak n N T w)
    {b : ℕ} (hb : b ∈ insert 0 T) :
    Monotone (fun r : Fin (blockLen n T b) =>
      w ⟨b + r.1, add_lt_n_of_lt_blockLen hn hT hb r.2⟩) := by
  intro r₁ r₂ hr
  have hstep : ∀ d m : ℕ, (hm : m + d < blockLen n T b) →
      w ⟨b + m, add_lt_n_of_lt_blockLen hn hT hb (by omega)⟩ ≤
      w ⟨b + (m + d), add_lt_n_of_lt_blockLen hn hT hb hm⟩ := by
    intro d
    induction d with
    | zero => intro m hm; exact le_rfl
    | succ d ih =>
      intro m hm
      have hm0 : m + d < blockLen n T b := Nat.lt_of_succ_lt hm
      have h1 := ih m hm0
      have h2 : w ⟨b + (m + d), add_lt_n_of_lt_blockLen hn hT hb hm0⟩ ≤
          w ⟨b + (m + (d + 1)), add_lt_n_of_lt_blockLen hn hT hb hm⟩ := by
        apply hw
        · simp; omega
        · intro hmemT
          have hgt : b < b + (m + (d + 1)) := by omega
          have hmin : nextBd n T b ≤ b + (m + (d + 1)) :=
            Finset.min'_le (insert n (T.filter (fun c => b < c))) (b + (m + (d + 1)))
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmemT, hgt⟩))
          have hbl := b_lt_nextBd hn hT hb
          unfold blockLen at hm
          omega
      exact le_trans h1 h2
  rcases Nat.exists_eq_add_of_le hr with ⟨d, hd⟩
  have hfin : (⟨b + r₂.1, add_lt_n_of_lt_blockLen hn hT hb r₂.2⟩ : Fin n) =
      ⟨b + (r₁.1 + d), add_lt_n_of_lt_blockLen hn hT hb (by omega)⟩ :=
    Fin.ext (by simp [hd])
  dsimp only
  rw [hfin]
  exact hstep d r₁.1 (by omega)

lemma isWeak_of_monotone_blocks {n N : ℕ} {T : Finset ℕ} (hn : 0 < n)
    (hT : T ⊆ Finset.Ioo 0 n) {w : Fin n → Fin N}
    (hmono : ∀ (b : ℕ) (hb : b ∈ insert 0 T),
      Monotone (fun r : Fin (blockLen n T b) =>
        w ⟨b + r.1, add_lt_n_of_lt_blockLen hn hT hb r.2⟩)) :
    IsWeak n N T w := by
  intro i k hik hkT
  let b := blockOf n T i.1
  have hb : b ∈ insert 0 T := blockOf_mem n T i.1
  have hbi : b ≤ i.1 := blockOf_le n T i.1
  have hin : i.1 < nextBd n T b := lt_nextBd_blockOf T i.2
  have hkn : k.1 < nextBd n T b := by
    by_contra hle
    have hle' : nextBd n T b ≤ k.1 := le_of_not_gt hle
    have hEq : nextBd n T b = k.1 := by omega
    have hmem : nextBd n T b ∈ insert n (T.filter (fun c => b < c)) := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hmem with htop | hF
    · have := k.2; omega
    · exact hkT (hEq ▸ (Finset.mem_filter.mp hF).1)
  have hir : i.1 - b < blockLen n T b := by unfold blockLen; omega
  have hkr : k.1 - b < blockLen n T b := by unfold blockLen; omega
  have hle_r : (⟨i.1 - b, hir⟩ : Fin (blockLen n T b)) ≤ ⟨k.1 - b, hkr⟩ := by
    change i.1 - b ≤ k.1 - b
    omega
  have hm := hmono b hb hle_r
  dsimp only at hm
  have hi_eq : (⟨b + (i.1 - b), add_lt_n_of_lt_blockLen hn hT hb hir⟩ : Fin n) = i :=
    Fin.ext (by simp; omega)
  have hk_eq : (⟨b + (k.1 - b), add_lt_n_of_lt_blockLen hn hT hb hkr⟩ : Fin n) = k :=
    Fin.ext (by simp; omega)
  rwa [hi_eq, hk_eq] at hm

lemma sub_blockOf_lt_blockLen {n : ℕ} (T : Finset ℕ) (i : Fin n) :
    i.1 - blockOf n T i.1 < blockLen n T (blockOf n T i.1) := by
  have := blockOf_le n T i.1
  have := lt_nextBd_blockOf T i.2
  unfold blockLen
  omega

lemma hProd_eq_weakSet_pos {n N : ℕ} (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ Finset.Ioo 0 n) :
    hProd n N T = ∑ w ∈ Finset.univ.filter (IsWeak n N T), ∏ i, X (w i) := by
  unfold hProd
  have hhs : ∀ b ∈ insert 0 T,
      hsymm (Fin N) ℤ (blockLen n T b) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin (blockLen n T b) → Fin N => Monotone f),
          ∏ r, X (f r) :=
    fun b _ => hsymm_eq_sum_monotone N (blockLen n T b)
  rw [Finset.prod_congr rfl hhs, Finset.prod_sum]
  refine Finset.sum_bij'
    (fun g _ => fun i : Fin n =>
      g (blockOf n T i.1) (blockOf_mem n T i.1)
        ⟨i.1 - blockOf n T i.1, sub_blockOf_lt_blockLen T i⟩)
    (fun w _ b hb r =>
      w ⟨b + r.1, add_lt_n_of_lt_blockLen hn hT hb r.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply isWeak_of_monotone_blocks hn hT
    intro b hb r₁ r₂ hr
    have hr₁_eq : blockOf n T (b + r₁.1) = b := blockOf_add T hb r₁.2
    have hr₂_eq : blockOf n T (b + r₂.1) = b := blockOf_add T hb r₂.2
    have hg_mono : Monotone (g b hb) := (Finset.mem_filter.mp (Finset.mem_pi.mp hg b hb)).2
    have hval := hg_mono hr
    have hsub1 : (⟨b + r₁.1, add_lt_n_of_lt_blockLen hn hT hb r₁.2⟩ : Fin n).1 -
        blockOf n T (b + r₁.1) = r₁.1 := by
      simp [hr₁_eq]
    have hsub2 : (⟨b + r₂.1, add_lt_n_of_lt_blockLen hn hT hb r₂.2⟩ : Fin n).1 -
        blockOf n T (b + r₂.1) = r₂.1 := by
      simp [hr₂_eq]
    have hcongr : ∀ {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ insert 0 T) (hb₂ : b₂ ∈ insert 0 T)
        (hbb : b₁ = b₂) (s₁ : Fin (blockLen n T b₁)) (s₂ : Fin (blockLen n T b₂)),
        s₁.1 = s₂.1 → g b₁ hb₁ s₁ = g b₂ hb₂ s₂ := by
      rintro b₁ _ hb₁ hb₂ rfl s₁ s₂ hs
      congr 1
      exact Fin.ext hs
    calc
      g (blockOf n T (b + r₁.1)) (blockOf_mem n T (b + r₁.1)) _
          = g b hb r₁ := hcongr _ hb hr₁_eq _ r₁ hsub1
      _ ≤ g b hb r₂ := hval
      _ = g (blockOf n T (b + r₂.1)) (blockOf_mem n T (b + r₂.1)) _ :=
        (hcongr _ hb hr₂_eq _ r₂ hsub2).symm
  · intro w hw
    rw [Finset.mem_pi]
    intro b hb
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, monotone_block_of_isWeak hn hT (Finset.mem_filter.mp hw).2 hb⟩
  · intro g _
    funext b hb r
    have hadd : blockOf n T (b + r.1) = b := blockOf_add T hb r.2
    have hcongr : ∀ {b₁ b₂ : ℕ} (hb₁ : b₁ ∈ insert 0 T) (hb₂ : b₂ ∈ insert 0 T)
        (hbb : b₁ = b₂) (s₁ : Fin (blockLen n T b₁)) (s₂ : Fin (blockLen n T b₂)),
        s₁.1 = s₂.1 → g b₁ hb₁ s₁ = g b₂ hb₂ s₂ := by
      rintro b₁ _ hb₁ hb₂ rfl s₁ s₂ hs
      congr 1
      exact Fin.ext hs
    exact hcongr _ hb hadd _ r (by simp [hadd])
  · intro w _
    funext i
    dsimp only
    congr 1
    ext
    exact Nat.add_sub_of_le (blockOf_le n T i.1)
  · intro g _
    rw [Finset.prod_sigma']
    symm
    refine Finset.prod_bij'
      (fun i _ => ⟨⟨blockOf n T i.1, blockOf_mem n T i.1⟩,
        ⟨i.1 - blockOf n T i.1, sub_blockOf_lt_blockLen T i⟩⟩)
      (fun p _ => ⟨p.1.1 + p.2.1, add_lt_n_of_lt_blockLen hn hT p.1.2 p.2.2⟩)
      (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro i _
      ext
      exact Nat.add_sub_of_le (blockOf_le n T i.1)
    · intro p _
      have hadd : blockOf n T (p.1.1 + p.2.1) = p.1.1 := blockOf_add T p.1.2 p.2.2
      refine Sigma.ext (Subtype.ext hadd) ?_
      refine (Fin.heq_ext_iff ?_).mpr ?_
      · dsimp only
        rw [hadd]
      · dsimp only
        simp [hadd]
    · intro i _
      rfl

lemma hProd_eq_weakSet (n N : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.Ioo 0 n) :
    hProd n N T = ∑ w ∈ Finset.univ.filter (IsWeak n N T), ∏ i, X (w i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hT0 : T = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hmem := hT hx
      simp at hmem
    subst hT0
    have hbl0 : blockLen 0 ∅ 0 = 0 := by
      unfold blockLen nextBd
      simp
    unfold hProd
    rw [show (insert 0 ∅ : Finset ℕ) = {0} from rfl, Finset.prod_singleton, hbl0,
      hsymm_eq_sum_monotone]
    have h1 : Finset.univ.filter (fun f : Fin 0 → Fin N => Monotone f) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ i => Fin.elim0 i
    have h2 : Finset.univ.filter (IsWeak 0 N ∅) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ i => Fin.elim0 i
    rw [h1, h2]
  · exact hProd_eq_weakSet_pos hn T hT

def NonDescOutD (n N : ℕ) (D : Finset ℕ) (w : Fin n → Fin N) : Prop :=
  ∀ i k : Fin n, k.val = i.val + 1 → k.val ∉ D → w i ≤ w k

def descInD (n N : ℕ) (D : Finset ℕ) (w : Fin n → Fin N) : Finset ℕ :=
  D.filter (fun d => ∃ i k : Fin n, k.val = d ∧ k.val = i.val + 1 ∧ w k < w i)

lemma isWeak_iff_descInD {n N : ℕ} {D T : Finset ℕ} (hTD : T ⊆ D) (w : Fin n → Fin N) :
    IsWeak n N T w ↔ NonDescOutD n N D w ∧ descInD n N D w ⊆ T := by
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · intro i k hik hkD
      exact hw i k hik (fun hkT => hkD (hTD hkT))
    · intro d hd
      unfold descInD at hd
      rw [Finset.mem_filter] at hd
      rcases hd with ⟨_, i, k, rfl, hik, hlt⟩
      by_contra hkT
      have hle := hw i k hik hkT
      exact not_lt_of_ge hle hlt
  · rintro ⟨hnd, hsub⟩ i k hik hkT
    by_cases hkD : k.val ∈ D
    · have hkdesc : k.val ∉ descInD n N D w := fun h => hkT (hsub h)
      unfold descInD at hkdesc
      rw [Finset.mem_filter] at hkdesc
      by_contra hnot
      have hlt : w k < w i := lt_of_not_ge hnot
      exact hkdesc ⟨hkD, i, k, rfl, hik, hlt⟩
    · exact hnd i k hik hkD

lemma isRibbonFilling_iff_descInD {n N : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.Ioo 0 n)
    (w : Fin n → Fin N) :
    IsRibbonFilling n N D w ↔ NonDescOutD n N D w ∧ descInD n N D w = D := by
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · intro i k hik hkD
      exact (hw i k hik).2 hkD
    · apply Finset.Subset.antisymm (Finset.filter_subset _ _)
      intro d hd
      have hIoo := Finset.mem_Ioo.mp (hD hd)
      let i : Fin n := ⟨d - 1, by omega⟩
      let k : Fin n := ⟨d, hIoo.2⟩
      have hik : k.val = i.val + 1 := by simp [i, k]; omega
      have hlt : w k < w i := (hw i k hik).1 hd
      rw [Finset.mem_filter]
      exact ⟨hd, i, k, rfl, hik, hlt⟩
  · rintro ⟨hnd, hEq⟩ i k hik
    refine ⟨?_, ?_⟩
    · intro hkD
      rw [← hEq] at hkD
      unfold descInD at hkD
      rw [Finset.mem_filter] at hkD
      rcases hkD with ⟨_, i', k', hk', hik', hlt⟩
      have hk_eq : k = k' := Fin.ext hk'.symm
      have hi_eq : i = i' := Fin.ext (by omega)
      rwa [hk_eq, hi_eq]
    · intro hkD
      exact hnd i k hik hkD

lemma sum_powerset_neg_one_pow (s : Finset ℕ) :
    ∑ U ∈ s.powerset, (-1 : ℤ) ^ U.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro u hu huimg
      rw [Finset.mem_image] at huimg
      rcases huimg with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hu (Finset.mem_insert_self a t))
    rw [Finset.sum_union hdisj]
    have himg : ∑ u ∈ s.powerset.image (insert a), (-1 : ℤ) ^ u.card =
        - ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card := by
      rw [Finset.sum_image, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem hat, pow_succ, mul_neg, mul_one]
      · intro t₁ ht₁ t₂ ht₂ hEq
        have h1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
        rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, hEq]
    rw [himg, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]

theorem main_proof :
    ∀ (n N : ℕ) (D : Finset ℕ), D ⊆ Finset.Ioo 0 n →
      ribbon n N D = ∑ T ∈ D.powerset, (-1) ^ (D \ T).card * hProd n N T := by
  intro n N D hD
  have hcongr : ∀ T ∈ D.powerset,
      (-1 : MvPolynomial (Fin N) ℤ) ^ (D \ T).card * hProd n N T =
        ∑ w : Fin n → Fin N,
          (if IsWeak n N T w then (-1 : MvPolynomial (Fin N) ℤ) ^ (D \ T).card * ∏ i, X (w i)
           else 0) := by
    intro T hTD
    rw [hProd_eq_weakSet n N T ((Finset.mem_powerset.mp hTD).trans hD), Finset.mul_sum,
      ← Finset.sum_filter]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
  unfold ribbon
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro w _
  have hinner :
      ∑ T ∈ D.powerset,
          (if IsWeak n N T w then (-1 : MvPolynomial (Fin N) ℤ) ^ (D \ T).card * ∏ i, X (w i)
           else 0) =
        ((∑ T ∈ D.powerset.filter (fun T => IsWeak n N T w), (-1 : ℤ) ^ (D \ T).card : ℤ) :
          MvPolynomial (Fin N) ℤ) * ∏ i, X (w i) := by
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    push_cast
    rfl
  rw [hinner]
  by_cases hrf : IsRibbonFilling n N D w
  · rw [if_pos hrf]
    have hnd_desc := (isRibbonFilling_iff_descInD hD w).mp hrf
    have hnd : NonDescOutD n N D w := hnd_desc.1
    have hEq : descInD n N D w = D := hnd_desc.2
    have hfilt : D.powerset.filter (fun T => IsWeak n N T w) = {D} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hTD, hw⟩
        have hsub := ((isWeak_iff_descInD hTD w).mp hw).2
        rw [hEq] at hsub
        exact Finset.Subset.antisymm hTD hsub
      · rintro rfl
        exact ⟨Finset.Subset.refl _, (isWeak_iff_descInD (Finset.Subset.refl _) w).mpr
          ⟨hnd, by rw [hEq]⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero]
    simp
  · rw [if_neg hrf]
    have hcoeff0 :
        ∑ T ∈ D.powerset.filter (fun T => IsWeak n N T w), (-1 : ℤ) ^ (D \ T).card = 0 := by
      by_cases hnd : NonDescOutD n N D w
      · have hne_D : descInD n N D w ≠ D := by
          intro hEq
          exact hrf ((isRibbonFilling_iff_descInD hD w).mpr ⟨hnd, hEq⟩)
        have hfilt : D.powerset.filter (fun T => IsWeak n N T w) =
            D.powerset.filter (fun T => descInD n N D w ⊆ T) := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨hTD, hw⟩
            exact ⟨hTD, ((isWeak_iff_descInD hTD w).mp hw).2⟩
          · rintro ⟨hTD, hsub⟩
            exact ⟨hTD, (isWeak_iff_descInD hTD w).mpr ⟨hnd, hsub⟩⟩
        rw [hfilt]
        have hbij :
            ∑ T ∈ D.powerset.filter (fun T => descInD n N D w ⊆ T), (-1 : ℤ) ^ (D \ T).card =
              ∑ U ∈ (D \ descInD n N D w).powerset, (-1 : ℤ) ^ U.card := by
          refine Finset.sum_bij' (fun T _ => D \ T) (fun U _ => D \ U) ?_ ?_ ?_ ?_ ?_
          · intro T hT
            rcases Finset.mem_filter.mp hT with ⟨hTD, hsub⟩
            rw [Finset.mem_powerset] at hTD ⊢
            intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxD, hxT⟩
            exact Finset.mem_sdiff.mpr ⟨hxD, fun hxdesc => hxT (hsub hxdesc)⟩
          · intro U hU
            rw [Finset.mem_powerset] at hU
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.sdiff_subset, ?_⟩
            intro x hx
            have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
            exact Finset.mem_sdiff.mpr ⟨hxD, fun hxU => (Finset.mem_sdiff.mp (hU hxU)).2 hx⟩
          · intro T hT
            have hTD := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            exact Finset.sdiff_sdiff_eq_self hTD
          · intro U hU
            have hUD := (Finset.mem_powerset.mp hU).trans Finset.sdiff_subset
            exact Finset.sdiff_sdiff_eq_self hUD
          · intro T _
            rfl
        have hsdiff_ne : D \ descInD n N D w ≠ ∅ := by
          intro hsempty
          have hsub := Finset.sdiff_eq_empty_iff_subset.mp hsempty
          exact hne_D (Finset.Subset.antisymm (Finset.filter_subset _ _) hsub)
        rw [hbij, sum_powerset_neg_one_pow, if_neg hsdiff_ne]
      · have hempty : D.powerset.filter (fun T => IsWeak n N T w) = ∅ := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
          rintro ⟨hTD, hw⟩
          exact hnd ((isWeak_iff_descInD hTD w).mp hw).1
        rw [hempty, Finset.sum_empty]
    rw [hcoeff0]
    simp

end Helpers

end OMA.S_mo_221966

theorem OMA.solution : type_of% @OMA.S_mo_221966.main :=
  OMA.S_mo_221966.main_proof
