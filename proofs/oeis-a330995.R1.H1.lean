-- Credit: @Qwer2077
import OMAReductions.R_oeis_a330995_R1

open OMA.S_oeis_a330995

private def pRec : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    if k + 1 ≤ n + 1 then pRec (n + 1) k + pRec (n - k) (k + 1) else pRec (n + 1) k

private def qRec : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    if k + 1 ≤ n + 1 then qRec (n + 1) k + qRec (n - k) k else qRec (n + 1) k

private lemma part_le_sum {n : ℕ} (π : Nat.Partition n) {x : ℕ} (hx : x ∈ π.parts) : x ≤ n := by
  calc x ≤ π.parts.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
    _ = n := π.parts_sum

private lemma card_pBnd (n k : ℕ) :
    Fintype.card {π : Nat.Partition n // ∀ x ∈ π.parts, x ≤ k} = pRec n k := by
  classical
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [pRec]
      have : Unique {π : Nat.Partition 0 // ∀ x ∈ π.parts, x ≤ 0} :=
        { default := ⟨⟨0, by simp, by simp⟩, by simp⟩
          uniq := fun ⟨π, _⟩ => by
            apply Subtype.ext; ext1
            exact Multiset.eq_zero_of_forall_notMem fun x hx =>
              (π.parts_pos hx).ne' (Nat.eq_zero_of_le_zero (part_le_sum π hx)) }
      exact Fintype.card_unique
    | succ m =>
      simp only [pRec]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨π, hle⟩ => ?_⟩
      have hne : π.parts ≠ 0 := by intro h0; have := π.parts_sum; simp [h0] at this
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := π.parts_pos hx
      have hx0 := hle x hx
      omega
  | succ k ihk =>
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      cases n with
      | zero =>
        simp only [pRec]
        have : Unique {π : Nat.Partition 0 // ∀ x ∈ π.parts, x ≤ k + 1} :=
          { default := ⟨⟨0, by simp, by simp⟩, by simp⟩
            uniq := fun ⟨π, _⟩ => by
              apply Subtype.ext; ext1
              exact Multiset.eq_zero_of_forall_notMem fun x hx =>
                (π.parts_pos hx).ne' (Nat.eq_zero_of_le_zero (part_le_sum π hx)) }
        exact Fintype.card_unique
      | succ m =>
        simp only [pRec]
        split_ifs with hle_km
        · let e : {π : Nat.Partition (m + 1) // ∀ x ∈ π.parts, x ≤ k + 1} ≃
              {π : Nat.Partition (m + 1) // ∀ x ∈ π.parts, x ≤ k} ⊕
              {π : Nat.Partition (m - k) // ∀ x ∈ π.parts, x ≤ k + 1} :=
            { toFun := fun ⟨π, hle⟩ =>
                if hm : k + 1 ∈ π.parts then
                  Sum.inr ⟨⟨π.parts.erase (k + 1),
                    fun hx => π.parts_pos (Multiset.mem_of_mem_erase hx),
                    by
                      have hs := Multiset.sum_cons (k + 1) (π.parts.erase (k + 1))
                      rw [Multiset.cons_erase hm, π.parts_sum] at hs
                      omega⟩,
                    fun x hx => hle x (Multiset.mem_of_mem_erase hx)⟩
                else
                  Sum.inl ⟨π, fun x hx => by
                    have := hle x hx
                    have hne : x ≠ k + 1 := fun heq => hm (heq ▸ hx)
                    omega⟩
              invFun := fun s => match s with
                | Sum.inl ⟨π, hle⟩ => ⟨π, fun x hx => Nat.le_succ_of_le (hle x hx)⟩
                | Sum.inr ⟨π, hle⟩ =>
                  ⟨⟨(k + 1) ::ₘ π.parts,
                    fun hx => by
                      rcases Multiset.mem_cons.mp hx with rfl | hx'
                      · omega
                      · exact π.parts_pos hx',
                    by rw [Multiset.sum_cons, π.parts_sum]; omega⟩,
                    fun x hx => by
                      rcases Multiset.mem_cons.mp hx with rfl | hx'
                      · exact le_refl _
                      · exact hle x hx'⟩
              left_inv := fun ⟨π, hle⟩ => by
                dsimp only
                split_ifs with hm
                · apply Subtype.ext; ext1; exact Multiset.cons_erase hm
                · rfl
              right_inv := fun s => match s with
                | Sum.inl ⟨π, hle⟩ => by
                  dsimp only
                  have hnm : k + 1 ∉ π.parts := fun hm => by have := hle (k + 1) hm; omega
                  simp [hnm]
                | Sum.inr ⟨π, hle⟩ => by
                  dsimp only
                  have hm : k + 1 ∈ (k + 1) ::ₘ π.parts := Multiset.mem_cons_self _ _
                  rw [dif_pos hm]
                  apply congrArg Sum.inr
                  apply Subtype.ext; ext1
                  exact Multiset.erase_cons_head (k + 1) π.parts }
          rw [Fintype.card_congr e, Fintype.card_sum, ihk (m + 1), ihn (m - k) (by omega)]
        · let e : {π : Nat.Partition (m + 1) // ∀ x ∈ π.parts, x ≤ k + 1} ≃
              {π : Nat.Partition (m + 1) // ∀ x ∈ π.parts, x ≤ k} :=
            { toFun := fun ⟨π, hle⟩ => ⟨π, fun x hx => by
                have := part_le_sum π hx; omega⟩
              invFun := fun ⟨π, hle⟩ => ⟨π, fun x hx => Nat.le_succ_of_le (hle x hx)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr e, ihk (m + 1)]

private lemma card_qBnd (n k : ℕ) :
    Fintype.card {π : Nat.Partition n // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k} = qRec n k := by
  classical
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [qRec]
      have : Unique {π : Nat.Partition 0 // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ 0} :=
        { default := ⟨⟨0, by simp, by simp⟩, by simp, by simp⟩
          uniq := fun ⟨π, _⟩ => by
            apply Subtype.ext; ext1
            exact Multiset.eq_zero_of_forall_notMem fun x hx =>
              (π.parts_pos hx).ne' (Nat.eq_zero_of_le_zero (part_le_sum π hx)) }
      exact Fintype.card_unique
    | succ m =>
      simp only [qRec]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨π, _, hle⟩ => ?_⟩
      have hne : π.parts ≠ 0 := by intro h0; have := π.parts_sum; simp [h0] at this
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := π.parts_pos hx
      have hx0 := hle x hx
      omega
  | succ k ihk =>
    cases n with
    | zero =>
      simp only [qRec]
      have : Unique {π : Nat.Partition 0 // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k + 1} :=
        { default := ⟨⟨0, by simp, by simp⟩, by simp, by simp⟩
          uniq := fun ⟨π, _⟩ => by
            apply Subtype.ext; ext1
            exact Multiset.eq_zero_of_forall_notMem fun x hx =>
              (π.parts_pos hx).ne' (Nat.eq_zero_of_le_zero (part_le_sum π hx)) }
      exact Fintype.card_unique
    | succ m =>
      simp only [qRec]
      split_ifs with hle_km
      · let e : {π : Nat.Partition (m + 1) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k + 1} ≃
            {π : Nat.Partition (m + 1) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k} ⊕
            {π : Nat.Partition (m - k) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k} :=
          { toFun := fun ⟨π, hnd, hle⟩ =>
              if hm : k + 1 ∈ π.parts then
                Sum.inr ⟨⟨π.parts.erase (k + 1),
                  fun hx => π.parts_pos (Multiset.mem_of_mem_erase hx),
                  by
                    have hs := Multiset.sum_cons (k + 1) (π.parts.erase (k + 1))
                    rw [Multiset.cons_erase hm, π.parts_sum] at hs
                    omega⟩,
                  hnd.erase _,
                  fun x hx => by
                    have hle' := hle x (Multiset.mem_of_mem_erase hx)
                    have hne : x ≠ k + 1 := by
                      intro heq; subst heq
                      have hnd' := hnd
                      rw [← Multiset.cons_erase hm, Multiset.nodup_cons] at hnd'
                      exact hnd'.1 hx
                    omega⟩
              else
                Sum.inl ⟨π, hnd, fun x hx => by
                  have := hle x hx
                  have hne : x ≠ k + 1 := fun heq => hm (heq ▸ hx)
                  omega⟩
            invFun := fun s => match s with
              | Sum.inl ⟨π, hnd, hle⟩ => ⟨π, hnd, fun x hx => Nat.le_succ_of_le (hle x hx)⟩
              | Sum.inr ⟨π, hnd, hle⟩ =>
                ⟨⟨(k + 1) ::ₘ π.parts,
                  fun hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'
                    · omega
                    · exact π.parts_pos hx',
                  by rw [Multiset.sum_cons, π.parts_sum]; omega⟩,
                  Multiset.nodup_cons.mpr ⟨fun hm => by have := hle (k + 1) hm; omega, hnd⟩,
                  fun x hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'
                    · exact le_refl _
                    · exact Nat.le_succ_of_le (hle x hx')⟩
            left_inv := fun ⟨π, hnd, hle⟩ => by
              dsimp only
              split_ifs with hm
              · apply Subtype.ext; ext1; exact Multiset.cons_erase hm
              · rfl
            right_inv := fun s => match s with
              | Sum.inl ⟨π, hnd, hle⟩ => by
                dsimp only
                have hnm : k + 1 ∉ π.parts := fun hm => by have := hle (k + 1) hm; omega
                simp [hnm]
              | Sum.inr ⟨π, hnd, hle⟩ => by
                dsimp only
                have hm : k + 1 ∈ (k + 1) ::ₘ π.parts := Multiset.mem_cons_self _ _
                rw [dif_pos hm]
                apply congrArg Sum.inr
                apply Subtype.ext; ext1
                exact Multiset.erase_cons_head (k + 1) π.parts }
        rw [Fintype.card_congr e, Fintype.card_sum, ihk (m + 1), ihk (m - k)]
      · let e : {π : Nat.Partition (m + 1) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k + 1} ≃
            {π : Nat.Partition (m + 1) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k} :=
          { toFun := fun ⟨π, hnd, hle⟩ => ⟨π, hnd, fun x hx => by
              have := part_le_sum π hx; omega⟩
            invFun := fun ⟨π, hnd, hle⟩ => ⟨π, hnd, fun x hx => Nat.le_succ_of_le (hle x hx)⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [Fintype.card_congr e, ihk (m + 1)]

private lemma P_eq_pRec (n : ℕ) : P n = pRec n n := by
  classical
  rw [← card_pBnd n n]
  unfold P
  refine Fintype.card_congr
    { toFun := fun π => ⟨π, fun x hx => part_le_sum π hx⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma Q_eq_qRec (n : ℕ) : Q n = qRec n n := by
  classical
  rw [← card_qBnd n n]
  unfold Q
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨π, hπ⟩ => ⟨π, (Finset.mem_filter.mp hπ).2, fun x hx => part_le_sum π hx⟩
      invFun := fun ⟨π, hnd, _⟩ => ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

-- Bottom-up O(N^2) structural DP matching pRec and qRec
private def nextPRow (k : ℕ) (prev : List ℕ) : List ℕ :=
  let rec go : ℕ → ℕ → List ℕ → List ℕ
    | 0, _, acc => acc.reverse
    | rem + 1, n, acc =>
      let v1 := prev.getD n 0
      let v2 := if k ≤ n then acc.getD (k - 1) 0 else 0
      go rem (n + 1) ((v1 + v2) :: acc)
  go prev.length 0 []

private def pTable (N : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate N 0
  | k + 1 => nextPRow (k + 1) (pTable N k)

private def nextQRow (k : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range prev.length).map fun n =>
    prev.getD n 0 + if k ≤ n then prev.getD (n - k) 0 else 0

private def qTable (N : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate N 0
  | k + 1 => nextQRow (k + 1) (qTable N k)

-- Even simpler: prove row agreement via explicit coefficient list checker!
private def checkPRows : ℕ → List ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | k, prev, cur :: rest =>
    decide (cur.length = 31) &&
    (List.range 31).all (fun n =>
      decide (cur.getD n 0 =
        if n = 0 then 1
        else if k ≤ n then prev.getD n 0 + cur.getD (n - k) 0
        else prev.getD n 0)) &&
    checkPRows (k + 1) cur rest

private def checkQRows : ℕ → List ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | k, prev, cur :: rest =>
    decide (cur.length = 31) &&
    (List.range 31).all (fun n =>
      decide (cur.getD n 0 =
        if n = 0 then 1
        else if k ≤ n then prev.getD n 0 + prev.getD (n - k) 0
        else prev.getD n 0)) &&
    checkQRows (k + 1) cur rest

private lemma checkPRows_sound : ∀ (k : ℕ) (prev : List ℕ) (rows : List (List ℕ)),
    1 ≤ k →
    (∀ n ≤ 30, prev.getD n 0 = pRec n (k - 1)) →
    checkPRows k prev rows = true →
    ∀ n ≤ 30, (rows.getLastD prev).getD n 0 = pRec n (k - 1 + rows.length)
  | _, prev, [], _, hprev, _, n, hn => by simpa [List.getLastD] using hprev n hn
  | k, prev, cur :: rest, hk, hprev, hc, n, hn => by
    unfold checkPRows at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
    rcases hc with ⟨⟨_, hall⟩, hrest⟩
    have hcur : ∀ m ≤ 30, cur.getD m 0 = pRec m k := by
      intro m hm
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        have hcm := hall m (by omega)
        cases m with
        | zero => simp [pRec] at hcm ⊢; exact hcm
        | succ m' =>
          cases k with
          | zero => omega
          | succ k' =>
            simp only [pRec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcm ⊢
            split_ifs at hcm ⊢ with hle
            · rw [hcm, hprev (m' + 1) hm, ihm (m' + 1 - (k' + 1)) (by omega) (by omega)]
              simp [show m' + 1 - (k' + 1) = m' - k' by omega]
            · rw [hcm, hprev (m' + 1) hm]; simp
    have hres := checkPRows_sound (k + 1) cur rest (by omega) (by simpa using hcur) hrest n hn
    have hlen : k - 1 + (cur :: rest).length = k + 1 - 1 + rest.length := by simp; omega
    have hlast : (cur :: rest).getLastD prev = rest.getLastD cur := by
      cases rest <;> simp [List.getLastD]
    rw [hlast, hlen]
    exact hres

private lemma checkQRows_sound : ∀ (k : ℕ) (prev : List ℕ) (rows : List (List ℕ)),
    1 ≤ k →
    (∀ n ≤ 30, prev.getD n 0 = qRec n (k - 1)) →
    checkQRows k prev rows = true →
    ∀ n ≤ 30, (rows.getLastD prev).getD n 0 = qRec n (k - 1 + rows.length)
  | _, prev, [], _, hprev, _, n, hn => by simpa [List.getLastD] using hprev n hn
  | k, prev, cur :: rest, hk, hprev, hc, n, hn => by
    unfold checkQRows at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
    rcases hc with ⟨⟨_, hall⟩, hrest⟩
    have hcur : ∀ m ≤ 30, cur.getD m 0 = qRec m k := by
      intro m hm
      have hcm := hall m (by omega)
      cases m with
      | zero => simp [qRec] at hcm ⊢; exact hcm
      | succ m' =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [qRec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcm ⊢
          split_ifs at hcm ⊢ with hle
          · rw [hcm, hprev (m' + 1) hm, hprev (m' + 1 - (k' + 1)) (by omega)]
            simp [show m' + 1 - (k' + 1) = m' - k' by omega]
          · rw [hcm, hprev (m' + 1) hm]; simp
    have hres := checkQRows_sound (k + 1) cur rest (by omega) (by simpa using hcur) hrest n hn
    have hlen : k - 1 + (cur :: rest).length = k + 1 - 1 + rest.length := by simp; omega
    have hlast : (cur :: rest).getLastD prev = rest.getLastD cur := by
      cases rest <;> simp [List.getLastD]
    rw [hlast, hlen]
    exact hres

private lemma pRec_eq_of_ge {n k : ℕ} (hk : n ≤ k) : pRec n k = pRec n n := by
  induction k with
  | zero =>
    have hn0 : n = 0 := by omega
    rw [hn0]
  | succ k ih =>
    by_cases h : n = k + 1
    · subst h; rfl
    · have hle : n ≤ k := by omega
      cases n with
      | zero => simp [pRec]
      | succ m =>
        conv_lhs => simp only [pRec, show ¬ (k + 1 ≤ m + 1) by omega, ↓reduceIte]
        exact ih hle

private lemma qRec_eq_of_ge {n k : ℕ} (hk : n ≤ k) : qRec n k = qRec n n := by
  induction k with
  | zero =>
    have hn0 : n = 0 := by omega
    rw [hn0]
  | succ k ih =>
    by_cases h : n = k + 1
    · subst h; rfl
    · have hle : n ≤ k := by omega
      cases n with
      | zero => simp [qRec]
      | succ m =>
        conv_lhs => simp only [qRec, show ¬ (k + 1 ≤ m + 1) by omega, ↓reduceIte]
        exact ih hle

private def row0 : List ℕ := 1 :: List.replicate 30 0

private def pRows : List (List ℕ) := (List.range 30).map fun i => pTable 30 (i + 1)
private def qRows : List (List ℕ) := (List.range 30).map fun i => qTable 30 (i + 1)

private lemma row0_getD_succ {m : ℕ} (hm : m < 30) : row0.getD (m + 1) 0 = 0 := by
  change (List.replicate 30 0).getD m 0 = 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hm]
  rfl

private lemma row0_p : ∀ n ≤ 30, row0.getD n 0 = pRec n 0 := by
  intro n hn; cases n with
  | zero => simp [row0, pRec]
  | succ m => rw [row0_getD_succ (by omega)]; simp [pRec]

private lemma row0_q : ∀ n ≤ 30, row0.getD n 0 = qRec n 0 := by
  intro n hn; cases n with
  | zero => simp [row0, qRec]
  | succ m => rw [row0_getD_succ (by omega)]; simp [qRec]

private lemma pRows_ok : checkPRows 1 row0 pRows = true := by decide +kernel
private lemma qRows_ok : checkQRows 1 row0 qRows = true := by decide +kernel
private lemma pRows_len : pRows.length = 30 := by decide +kernel
private lemma qRows_len : qRows.length = 30 := by decide +kernel

private lemma check_div_iff_den_one {m d : ℕ} (hd : 0 < d) :
    ((m : ℚ) / (d : ℚ)).den = 1 ↔ d ∣ m := by
  constructor
  · intro hden
    set r : ℚ := (m : ℚ) / (d : ℚ) with hrdef
    have hr_int : r = (r.num : ℚ) := by
      have := (Rat.num_div_den r).symm
      rw [hden, Nat.cast_one, div_one] at this
      exact this
    have hmul : (m : ℚ) = (r.num : ℚ) * (d : ℚ) := by
      have hd0 : (d : ℚ) ≠ 0 := by positivity
      calc (m : ℚ) = r * d := by rw [hrdef, div_mul_cancel₀ _ hd0]
        _ = (r.num : ℚ) * d := by conv_lhs => rw [hr_int]
    have hmulZ : (m : ℤ) = r.num * (d : ℤ) := by exact_mod_cast hmul
    have hr_nn : 0 ≤ r.num := by
      by_contra hlt; push Not at hlt
      have : r.num * (d : ℤ) < 0 := mul_neg_of_neg_of_pos hlt (by omega)
      omega
    refine ⟨r.num.toNat, ?_⟩
    have : (m : ℤ) = (d : ℤ) * (r.num.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hr_nn]; linarith
    exact_mod_cast this
  · rintro ⟨q, rfl⟩
    have hd0 : (d : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hd0]
    simp

private lemma check_last_30 :
    let pf := pRows.getLastD row0
    let qf := qRows.getLastD row0
    (List.range 31).all (fun n =>
      decide (0 < qf.getD n 0) &&
      decide ((pf.getD n 0 % qf.getD n 0 = 0) ↔ (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 7))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a330995_R1.H1 := by
  intro n hn
  have hp : (pRows.getLastD row0).getD n 0 = pRec n n := by
    have := checkPRows_sound 1 row0 pRows (by omega) row0_p pRows_ok n hn
    rw [pRows_len] at this
    simpa [pRec_eq_of_ge hn] using this
  have hq : (qRows.getLastD row0).getD n 0 = qRec n n := by
    have := checkQRows_sound 1 row0 qRows (by omega) row0_q qRows_ok n hn
    rw [qRows_len] at this
    simpa [qRec_eq_of_ge hn] using this
  have hc := (List.all_eq_true.mp check_last_30) n (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [hp, hq] at hc
  unfold a
  rw [P_eq_pRec, Q_eq_qRec, check_div_iff_den_one hc.1, Nat.dvd_iff_mod_eq_zero]
  exact hc.2
