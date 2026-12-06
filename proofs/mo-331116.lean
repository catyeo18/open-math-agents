import OMAStatements.S_mo_331116
import Mathlib

/-!
# Lower bound for learning a balanced coloring with item–color queries

Proof idea (a swap / edge-cut counting argument). For a balanced coloring `a` and items
`i, j` of different colors, the coloring `a ∘ (i j)` is again balanced. Call the ordered
triple `(a, i, j)` *lost* when `a ∘ (i j)` ends in a different leaf of the strategy than `a`.

* A single query `(k, c)` at a node with world set `W` separates `a` from `a ∘ (i j)` only if
  `k ∈ {i, j}`. Counting from the yes side gives at most `2(n-s)|W_yes|` separated triples,
  from the no side at most `2s|W_no|`, and both counts agree (the swap is an involution).
  A convex combination gives at most `4(m-1)s|W|/m` per query, so in total
  `m · lost ≤ 4q(n-s)|W₀|`.
* If item `i` is determined in the leaf of `a`, all `(n-s)` triples `(a,i,j)` with
  `a j ≠ a i` are lost. Hence `E[determined] ≤ 4q/m`.
* For a guess `g` (constant on leaves), a triple `(a,i,j)` that is not lost and has `a`
  guessed correctly at `i` is mapped by the swap to one guessed wrongly at `i`. Hence
  `(n-s)(E[correct] - E[wrong]) ≤ lost / |W₀|`, i.e. `n ≤ 2 E[wrong] + 4q/m`.

The remaining clauses follow by arithmetic and averaging.
-/

namespace OMA.P331116
open Finset OMA.S_mo_331116

section
variable {n m : ℕ}

def sw (a : Coloring n m) (i j : Fin n) : Coloring n m := fun x => a (Equiv.swap i j x)

lemma sw_sw (a : Coloring n m) (i j : Fin n) : sw (sw a i j) i j = a := by
  funext x; simp [sw]

lemma sw_left (a : Coloring n m) (i j : Fin n) : sw a i j i = a j := by simp [sw]
lemma sw_right (a : Coloring n m) (i j : Fin n) : sw a i j j = a i := by simp [sw]
lemma sw_other (a : Coloring n m) {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    sw a i j k = a k := by
  simp [sw, Equiv.swap_apply_of_ne_of_ne hi hj]

lemma sw_inj (i j : Fin n) : Function.Injective (fun a : Coloring n m => sw a i j) := by
  intro a b h
  have := congrArg (fun x => sw x i j) h
  simpa [sw_sw, sw_left, sw_right] using this

lemma mem_worlds {s : ℕ} {a : Coloring n m} :
    a ∈ worlds n m s ↔ ∀ c, (univ.filter fun i => a i = c).card = s := by
  simp [worlds]

lemma sw_mem {s : ℕ} {a : Coloring n m} (ha : a ∈ worlds n m s) (i j : Fin n) :
    sw a i j ∈ worlds n m s := by
  rw [mem_worlds] at ha ⊢
  intro c
  rw [← ha c]
  apply card_nbij' (Equiv.swap i j) (Equiv.swap i j)
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨mem_univ _, by simpa [sw] using hx.2⟩
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨mem_univ _, by simpa [sw] using hx.2⟩
  · intro x _; simp
  · intro x _; simp

lemma rem_eq {q : ℕ} (T : Strategy n m q) (W : Finset (Coloring n m)) (a : Coloring n m) :
    remaining T W a = W.filter (fun b => history T b = history T a) := by
  induction T generalizing W with
  | stop => simp [remaining, history]
  | ask k c hit miss ih1 ih2 =>
    by_cases h : a k = c
    · rw [remaining, if_pos h, ih1]
      ext b
      by_cases hb : b k = c <;> simp [yes, history, h, hb]
    · rw [remaining, if_neg h, ih2]
      ext b
      by_cases hb : b k = c <;> simp [no, history, h, hb]

lemma self_mem_rem {q : ℕ} (T : Strategy n m q) {W : Finset (Coloring n m)} {a : Coloring n m}
    (ha : a ∈ W) : a ∈ remaining T W a := by
  rw [rem_eq]; simp [ha]

def lostSet {q : ℕ} (T : Strategy n m q) (W : Finset (Coloring n m)) (a : Coloring n m) :
    Finset (Fin n × Fin n) :=
  univ.filter fun p => a p.1 ≠ a p.2 ∧ sw a p.1 p.2 ∈ W ∧ sw a p.1 p.2 ∉ remaining T W a

def lost {q : ℕ} (T : Strategy n m q) (W : Finset (Coloring n m)) : ℕ :=
  ∑ a ∈ W, (lostSet T W a).card

def cutY (W : Finset (Coloring n m)) (k : Fin n) (c : Fin m) (a : Coloring n m) :
    Finset (Fin n × Fin n) :=
  univ.filter fun p => a p.1 ≠ a p.2 ∧ sw a p.1 p.2 ∈ W ∧ a k = c ∧ sw a p.1 p.2 k ≠ c

def cutN (W : Finset (Coloring n m)) (k : Fin n) (c : Fin m) (a : Coloring n m) :
    Finset (Fin n × Fin n) :=
  univ.filter fun p => a p.1 ≠ a p.2 ∧ sw a p.1 p.2 ∈ W ∧ a k ≠ c ∧ sw a p.1 p.2 k = c

lemma swap_sum {α β : Type*} [Fintype β] (W : Finset α) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a ∈ W, (univ.filter (P a)).card = ∑ b, (W.filter (fun a => P a b)).card := by
  simp only [card_filter]; exact sum_comm

lemma cut_eq (W : Finset (Coloring n m)) (k : Fin n) (c : Fin m) :
    ∑ a ∈ W, (cutY W k c a).card = ∑ a ∈ W, (cutN W k c a).card := by
  unfold cutY cutN
  rw [swap_sum W (fun (a : Coloring n m) (p : Fin n × Fin n) => a p.1 ≠ a p.2 ∧ sw a p.1 p.2 ∈ W ∧ a k = c ∧ sw a p.1 p.2 k ≠ c),
    swap_sum W (fun (a : Coloring n m) (p : Fin n × Fin n) => a p.1 ≠ a p.2 ∧ sw a p.1 p.2 ∈ W ∧ a k ≠ c ∧ sw a p.1 p.2 k = c)]
  refine sum_congr rfl fun p _ => ?_
  apply card_nbij' (fun a => sw a p.1 p.2) (fun a => sw a p.1 p.2)
  · intro a ha
    simp only [mem_coe, mem_filter] at ha ⊢
    obtain ⟨haW, h1, h2, h3, h4⟩ := ha
    exact ⟨h2, by simpa [sw_sw, sw_left, sw_right] using Ne.symm h1, by simpa [sw_sw, sw_left, sw_right] using haW, h4, by simpa [sw_sw, sw_left, sw_right] using h3⟩
  · intro a ha
    simp only [mem_coe, mem_filter] at ha ⊢
    obtain ⟨haW, h1, h2, h3, h4⟩ := ha
    exact ⟨h2, by simpa [sw_sw, sw_left, sw_right] using Ne.symm h1, by simpa [sw_sw, sw_left, sw_right] using haW, h4, by simpa [sw_sw, sw_left, sw_right] using h3⟩
  · intro a _; simp [sw_sw]
  · intro a _; simp [sw_sw]

variable {s : ℕ}

lemma card_ne_eq {a : Coloring n m} (ha : a ∈ worlds n m s) (c : Fin m) :
    (univ.filter fun j => a j ≠ c).card = n - s := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => a j = c)
  rw [(mem_worlds.1 ha) c, card_univ, Fintype.card_fin] at h1
  have h2 : (univ.filter fun j => a j ≠ c) = (univ.filter fun j => ¬ a j = c) := rfl
  rw [h2]
  omega

lemma cutY_card {a : Coloring n m} (ha : a ∈ worlds n m s) (W : Finset (Coloring n m))
    (k : Fin n) (c : Fin m) :
    (cutY W k c a).card ≤ if a k = c then 2 * (n - s) else 0 := by
  split_ifs with h
  · have hsub : cutY W k c a ⊆ (univ.filter fun j => a j ≠ c).image (fun j => (k, j)) ∪
        (univ.filter fun j => a j ≠ c).image (fun j => (j, k)) := by
      intro p hp
      simp only [cutY, mem_filter, mem_univ, true_and] at hp
      obtain ⟨_, _, _, h4⟩ := hp
      rcases p with ⟨i, j⟩
      simp only at h4
      by_cases hi : k = i
      · subst hi
        simp only [sw_left] at h4
        simp [h4]
      · by_cases hj : k = j
        · subst hj
          simp only [sw_right] at h4
          simp [h4]
        · rw [sw_other a hi hj] at h4
          exact absurd h h4
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ (n - s) + (n - s) := add_le_add (card_image_le.trans (card_ne_eq ha c).le)
          (card_image_le.trans (card_ne_eq ha c).le)
      _ = 2 * (n - s) := by ring
  · apply le_of_eq
    unfold cutY
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hp
    exact h hp.2.2.1

lemma cutN_card {a : Coloring n m} (ha : a ∈ worlds n m s) (W : Finset (Coloring n m))
    (k : Fin n) (c : Fin m) :
    (cutN W k c a).card ≤ if a k ≠ c then 2 * s else 0 := by
  split_ifs with h
  · have hsub : cutN W k c a ⊆ (univ.filter fun j => a j = c).image (fun j => (k, j)) ∪
        (univ.filter fun j => a j = c).image (fun j => (j, k)) := by
      intro p hp
      simp only [cutN, mem_filter, mem_univ, true_and] at hp
      obtain ⟨_, _, _, h4⟩ := hp
      rcases p with ⟨i, j⟩
      simp only at h4
      by_cases hi : k = i
      · subst hi
        simp only [sw_left] at h4
        simp [h4]
      · by_cases hj : k = j
        · subst hj
          simp only [sw_right] at h4
          simp [h4]
        · rw [sw_other a hi hj] at h4
          exact absurd h4 h
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ s + s := add_le_add (card_image_le.trans ((mem_worlds.1 ha) c).le)
          (card_image_le.trans ((mem_worlds.1 ha) c).le)
      _ = 2 * s := by ring
  · apply le_of_eq
    unfold cutN
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hp
    exact hp.2.2.1 (not_not.1 h)

lemma sumY {W : Finset (Coloring n m)} (hW : W ⊆ worlds n m s) (k : Fin n) (c : Fin m) :
    ∑ a ∈ W, (cutY W k c a).card ≤ (yes W k c).card * (2 * (n - s)) := by
  calc _ ≤ ∑ a ∈ W, (if a k = c then 2 * (n - s) else 0) :=
        sum_le_sum fun a ha => cutY_card (hW ha) W k c
    _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul]; rfl

lemma sumN {W : Finset (Coloring n m)} (hW : W ⊆ worlds n m s) (k : Fin n) (c : Fin m) :
    ∑ a ∈ W, (cutN W k c a).card ≤ (no W k c).card * (2 * s) := by
  calc _ ≤ ∑ a ∈ W, (if a k ≠ c then 2 * s else 0) :=
        sum_le_sum fun a ha => cutN_card (hW ha) W k c
    _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul]; rfl

lemma lost_ask {q : ℕ} (k : Fin n) (c : Fin m) (hit miss : Strategy n m q)
    (W : Finset (Coloring n m)) :
    lost (Strategy.ask k c hit miss) W ≤ lost hit (yes W k c) + lost miss (no W k c)
      + ∑ a ∈ W, (cutY W k c a).card + ∑ a ∈ W, (cutN W k c a).card := by
  have key : ∀ a ∈ W, (lostSet (Strategy.ask k c hit miss) W a).card ≤
      (if a k = c then (lostSet hit (yes W k c) a).card else (lostSet miss (no W k c) a).card)
      + (cutY W k c a).card + (cutN W k c a).card := by
    intro a _
    split_ifs with h
    · have hr : remaining (Strategy.ask k c hit miss) W a = remaining hit (yes W k c) a := by
        rw [remaining, if_pos h]
      have hsub : lostSet (Strategy.ask k c hit miss) W a ⊆
          lostSet hit (yes W k c) a ∪ cutY W k c a := by
        intro p hp
        simp only [lostSet, cutY, hr, mem_filter, mem_univ, true_and, mem_union, yes] at hp ⊢
        obtain ⟨h1, h2, h3⟩ := hp
        by_cases hb : sw a p.1 p.2 k = c
        · exact Or.inl ⟨h1, ⟨h2, hb⟩, h3⟩
        · exact Or.inr ⟨h1, h2, h, hb⟩
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    · have hr : remaining (Strategy.ask k c hit miss) W a = remaining miss (no W k c) a := by
        rw [remaining, if_neg h]
      have hsub : lostSet (Strategy.ask k c hit miss) W a ⊆
          lostSet miss (no W k c) a ∪ cutN W k c a := by
        intro p hp
        simp only [lostSet, cutN, hr, mem_filter, mem_univ, true_and, mem_union, no] at hp ⊢
        obtain ⟨h1, h2, h3⟩ := hp
        by_cases hb : sw a p.1 p.2 k = c
        · exact Or.inr ⟨h1, h2, h, hb⟩
        · exact Or.inl ⟨h1, ⟨h2, hb⟩, h3⟩
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
  calc lost (Strategy.ask k c hit miss) W ≤ ∑ a ∈ W, ((if a k = c then
        (lostSet hit (yes W k c) a).card else (lostSet miss (no W k c) a).card)
        + (cutY W k c a).card + (cutN W k c a).card) := sum_le_sum key
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, sum_ite]; rfl

lemma lost_le (hn : n = m * s) (hm : 1 ≤ m) {q : ℕ} (T : Strategy n m q) :
    ∀ W ⊆ worlds n m s, m * lost T W ≤ 4 * q * (n - s) * W.card := by
  induction T with
  | stop =>
    intro W _
    simp [lost, lostSet, remaining]
  | @ask q k c hit miss ih1 ih2 =>
    intro W hW
    have hY : yes W k c ⊆ worlds n m s := (filter_subset _ _).trans hW
    have hN : no W k c ⊆ worlds n m s := (filter_subset _ _).trans hW
    have e1 := ih1 _ hY
    have e2 := ih2 _ hN
    have r := lost_ask k c hit miss W
    have ce := cut_eq W k c
    have cy := sumY hW k c
    have cn := sumN hW k c
    have hc : (yes W k c).card + (no W k c).card = W.card :=
      card_filter_add_card_filter_not (s := W) (fun a => a k = c)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hd : n - s = m' * s := by rw [hn, add_mul, one_mul, Nat.add_sub_cancel]
    rw [hd] at e1 e2 cy ⊢
    rw [← hc]
    rw [← ce] at cn
    have h5 := Nat.mul_le_mul_left m' cn
    have h6 := Nat.mul_le_mul_left (m' + 1) r
    nlinarith

lemma card_pairs {a : Coloring n m} (ha : a ∈ worlds n m s) (R : Fin n → Prop)
    [DecidablePred R] :
    (univ.filter fun p : Fin n × Fin n => a p.1 ≠ a p.2 ∧ R p.1).card
      = (univ.filter R).card * (n - s) := by
  rw [card_filter, Fintype.sum_prod_type, card_filter, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : R i
  · simp only [h, and_true, if_true, one_mul]
    rw [← card_filter, ← card_ne_eq ha (a i)]
    congr 1
    ext j
    simp [eq_comm]
  · simp [h]

lemma pair_sum {W : Finset (Coloring n m)} (hW : W ⊆ worlds n m s)
    (R : Coloring n m → Fin n → Prop) [∀ a i, Decidable (R a i)] :
    ∑ p : Fin n × Fin n, (W.filter fun a => a p.1 ≠ a p.2 ∧ R a p.1).card
      = ∑ a ∈ W, (univ.filter (R a)).card * (n - s) := by
  rw [← swap_sum W (fun (a : Coloring n m) (p : Fin n × Fin n) => a p.1 ≠ a p.2 ∧ R a p.1)]
  exact sum_congr rfl fun a ha => card_pairs (hW ha) (R a)

lemma lost_pairs {q : ℕ} (T : Strategy n m q) (W : Finset (Coloring n m)) :
    lost T W = ∑ p : Fin n × Fin n, (W.filter fun a => p ∈ lostSet T W a).card := by
  rw [lost, ← swap_sum W (fun (a : Coloring n m) (p : Fin n × Fin n) => p ∈ lostSet T W a)]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext p
  simp

lemma det_bound {q : ℕ} (T : Strategy n m q) :
    ∑ a ∈ worlds n m s,
      (univ.filter fun i => i ∉ uncertain (remaining T (worlds n m s) a)).card * (n - s)
      ≤ lost T (worlds n m s) := by
  rw [← pair_sum subset_rfl (fun a i => i ∉ uncertain (remaining T (worlds n m s) a)),
    lost_pairs]
  refine sum_le_sum fun p _ => card_le_card ?_
  intro a ha
  simp only [mem_filter] at ha ⊢
  obtain ⟨haW, hne, hdet⟩ := ha
  refine ⟨haW, ?_⟩
  simp only [lostSet, mem_filter, mem_univ, true_and]
  refine ⟨hne, sw_mem haW _ _, fun hmem => hdet ?_⟩
  simp only [uncertain, mem_filter, mem_univ, true_and]
  exact ⟨a, self_mem_rem T haW, _, hmem, by simpa [sw_sw, sw_left, sw_right] using hne⟩

lemma guess_bound {q : ℕ} (T : Strategy n m q) (g : List Bool → Coloring n m) :
    ∑ a ∈ worlds n m s, (univ.filter fun i => g (history T a) i = a i).card * (n - s)
      ≤ ∑ a ∈ worlds n m s, (univ.filter fun i => g (history T a) i ≠ a i).card * (n - s)
        + lost T (worlds n m s) := by
  rw [← pair_sum subset_rfl (fun a i => g (history T a) i = a i),
    ← pair_sum subset_rfl (fun a i => g (history T a) i ≠ a i), lost_pairs, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  set W := worlds n m s
  have hsub : (W.filter fun a => a p.1 ≠ a p.2 ∧ g (history T a) p.1 = a p.1) ⊆
      (W.filter fun a => a p.1 ≠ a p.2 ∧ g (history T a) p.1 = a p.1 ∧
        sw a p.1 p.2 ∈ remaining T W a) ∪ (W.filter fun a => p ∈ lostSet T W a) := by
    intro a ha
    simp only [mem_filter, mem_union] at ha ⊢
    obtain ⟨haW, hne, hc⟩ := ha
    by_cases hm : sw a p.1 p.2 ∈ remaining T W a
    · exact Or.inl ⟨haW, hne, hc, hm⟩
    · refine Or.inr ⟨haW, ?_⟩
      simp only [lostSet, mem_filter, mem_univ, true_and]
      exact ⟨hne, sw_mem haW _ _, hm⟩
  have hinj : (W.filter fun a => a p.1 ≠ a p.2 ∧ g (history T a) p.1 = a p.1 ∧
        sw a p.1 p.2 ∈ remaining T W a).card ≤
      (W.filter fun a => a p.1 ≠ a p.2 ∧ g (history T a) p.1 ≠ a p.1).card := by
    apply card_le_card_of_injOn (fun a => sw a p.1 p.2)
    · intro a ha
      simp only [mem_coe, mem_filter] at ha ⊢
      obtain ⟨_, hne, hc, hm⟩ := ha
      rw [rem_eq, mem_filter] at hm
      refine ⟨hm.1, by simpa [sw_sw, sw_left, sw_right] using Ne.symm hne, ?_⟩
      rw [hm.2, hc]
      simpa [sw_sw, sw_left, sw_right] using hne
    · intro a _ b _ h
      exact sw_inj p.1 p.2 h
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

end

theorem part1 (n m s q : ℕ) (T : Strategy n m q) (hn : n = m * s) (hm : 2 ≤ m) (hs : 0 < s) :
    (worlds n m s).Nonempty ∧
      ((n:ℚ) ≤ expectedUnknown T s + 4*q/m ∧
        ∀ g, (n:ℚ) ≤ 2*expectedWrong T s g + 4*q/m) := by
  have hne : (worlds n m s).Nonempty := by
    subst hn
    refine ⟨fun i => (finProdFinEquiv.symm i).1, ?_⟩
    rw [mem_worlds]
    intro c
    refine Eq.trans ?_ (card_fin s)
    apply card_nbij' (fun i : Fin (m * s) => ((finProdFinEquiv (m := m) (n := s)).symm i).2)
      (fun j : Fin s => (finProdFinEquiv (m := m) (n := s)) (c, j))
    · intro i _; simp
    · intro j _
      rw [mem_coe, mem_filter]
      simp
    · intro i hi
      rw [mem_coe, mem_filter] at hi
      replace hi := hi.2
      simp only
      rw [← hi, Prod.mk.eta, Equiv.apply_symm_apply]
    · intro j _; simp
  refine ⟨hne, ?_, ?_⟩
  · set W := worlds n m s
    have hN : (0:ℚ) < W.card := by exact_mod_cast hne.card_pos
    have hmq : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    have hds : 0 < n - s := by
      have : s < n := by rw [hn]; nlinarith
      omega
    have hL := lost_le hn (by omega) T W subset_rfl
    have hD := det_bound (s := s) T
    rw [← sum_mul] at hD
    set D := ∑ a ∈ W, (univ.filter fun i => i ∉ uncertain (remaining T W a)).card
    have hDm : m * D ≤ 4 * q * W.card := by
      have : m * D * (n - s) ≤ 4 * q * W.card * (n - s) := by
        calc m * D * (n - s) = m * (D * (n - s)) := by ring
          _ ≤ m * lost T W := Nat.mul_le_mul_left m hD
          _ ≤ _ := hL
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right this hds
    have hTU : totalUnknown T W + D = n * W.card := by
      rw [totalUnknown, ← sum_add_distrib]
      rw [show n * W.card = ∑ a ∈ W, n by rw [sum_const, smul_eq_mul, mul_comm]]
      refine sum_congr rfl fun a _ => ?_
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => i ∈ uncertain (remaining T W a))
      rw [card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter] at this
      exact this
    have hTUq : (totalUnknown T W : ℚ) + D = n * W.card := by exact_mod_cast hTU
    have hDq : (m:ℚ) * D ≤ 4 * q * W.card := by exact_mod_cast hDm
    unfold expectedUnknown
    rw [div_add_div _ _ hN.ne' hmq.ne', le_div_iff₀ (by positivity)]
    have h1 : (n:ℚ) * (W.card * m) = (totalUnknown T W + D) * m := by rw [hTUq]; ring
    rw [h1]
    nlinarith
  · intro g
    set W := worlds n m s
    have hN : (0:ℚ) < W.card := by exact_mod_cast hne.card_pos
    have hmq : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    have hds : 0 < n - s := by
      have : s < n := by rw [hn]; nlinarith
      omega
    have hL := lost_le hn (by omega) T W subset_rfl
    have hG := guess_bound (s := s) T g
    rw [← sum_mul, ← sum_mul] at hG
    set C := ∑ a ∈ W, (univ.filter fun i => g (history T a) i = a i).card
    set E := ∑ a ∈ W, (univ.filter fun i => g (history T a) i ≠ a i).card
    have hCm : m * C ≤ m * E + 4 * q * W.card := by
      have : (m * C) * (n - s) ≤ (m * E + 4 * q * W.card) * (n - s) := by
        calc (m * C) * (n - s) = m * (C * (n - s)) := by ring
          _ ≤ m * (E * (n - s) + lost T W) := Nat.mul_le_mul_left m hG
          _ = m * E * (n - s) + m * lost T W := by ring
          _ ≤ m * E * (n - s) + 4 * q * (n - s) * W.card := by omega
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right this hds
    have hCE : C + E = n * W.card := by
      rw [← sum_add_distrib]
      rw [show n * W.card = ∑ a ∈ W, n by rw [sum_const, smul_eq_mul, mul_comm]]
      refine sum_congr rfl fun a _ => ?_
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => g (history T a) i = a i)
      rw [card_univ, Fintype.card_fin] at this
      exact this
    have hTW : totalWrong T W g = E := rfl
    have hCEq : (C:ℚ) + E = n * W.card := by exact_mod_cast hCE
    have hCq : (m:ℚ) * C ≤ m * E + 4 * q * W.card := by exact_mod_cast hCm
    unfold expectedWrong
    rw [hTW, mul_div_assoc', div_add_div _ _ hN.ne' hmq.ne', le_div_iff₀ (by positivity)]
    have h1 : (n:ℚ) * (W.card * m) = (C + E) * m := by rw [hCEq]; ring
    rw [h1]
    nlinarith

end OMA.P331116

open Finset OMA.S_mo_331116

theorem OMA.solution : type_of% @OMA.S_mo_331116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m s q T hn hm hs
    obtain ⟨hne, hA, hB⟩ := OMA.P331116.part1 n m s q T hn hm hs
    refine ⟨hne, ⟨hA, hB⟩, fun h8 => ⟨?_, fun g => ?_⟩⟩
    · have : (4:ℚ) * q / m ≤ n / 2 := by
        have hmq : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
        rw [div_le_div_iff₀ hmq (by norm_num)]
        have : (8 * q : ℚ) ≤ n * m := by exact_mod_cast h8
        nlinarith
      linarith
    · have : (4:ℚ) * q / m ≤ n / 2 := by
        have hmq : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
        rw [div_le_div_iff₀ hmq (by norm_num)]
        have : (8 * q : ℚ) ≤ n * m := by exact_mod_cast h8
        nlinarith
      linarith [hB g]
  · intro n m s q k p T g hn hm hs h8 hp hp1
    have key : ∀ i, (n:ℝ) / 2 ≤ expectedUnknown (T i) s ∧ (n:ℝ) / 4 ≤ expectedWrong (T i) s (g i) := by
      intro i
      obtain ⟨_, hA, hB⟩ := OMA.P331116.part1 n m s q (T i) hn hm hs
      have hmq : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
      have : (4:ℚ) * q / m ≤ n / 2 := by
        rw [div_le_div_iff₀ hmq (by norm_num)]
        have : (8 * q : ℚ) ≤ n * m := by exact_mod_cast h8
        nlinarith
      have e1 : (n:ℚ) / 2 ≤ expectedUnknown (T i) s := by linarith
      have e2 : (n:ℚ) / 4 ≤ expectedWrong (T i) s (g i) := by linarith [hB (g i)]
      have e1' := (Rat.cast_le (K := ℝ)).2 e1
      have e2' := (Rat.cast_le (K := ℝ)).2 e2
      push_cast at e1' e2'
      exact ⟨e1', e2'⟩
    constructor
    · calc (n:ℝ) / 2 = ∑ i, p i * ((n:ℝ) / 2) := by rw [← sum_mul, hp1, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i).1 (hp i)
    · calc (n:ℝ) / 4 = ∑ i, p i * ((n:ℝ) / 4) := by rw [← sum_mul, hp1, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i).2 (hp i)
  · intro n q T
    constructor
    · have : totalUnknown T (worlds n 1 n) = 0 := by
        apply sum_eq_zero
        intro a _
        unfold uncertain
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro i - ⟨x, -, y, -, hxy⟩
        exact hxy (Subsingleton.elim _ _)
      simp [expectedUnknown, this]
    · intro g
      have : totalWrong T (worlds n 1 n) g = 0 := by
        apply sum_eq_zero
        intro a _
        rw [mistakes, card_eq_zero, filter_eq_empty_iff]
        intro i _ h
        exact h (Subsingleton.elim _ _)
      simp [expectedWrong, this]
