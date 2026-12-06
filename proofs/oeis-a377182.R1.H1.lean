import OMAReductions.R_oeis_a377182_R1

-- Credit: @DTitovAI

/-!
The positive even sequence is valid. Minimize one coordinate at a time
among valid extensions of the prefix already chosen. Each validity
condition concerns finitely many coordinates, so the prefixes determine
a valid sequence. Its first differing coordinate with any other valid
sequence establishes lexicographic minimality.
-/

open OMA.S_oeis_a377182
open scoped Classical

private abbrev ValidSeq := {a : ℕ → ℕ // Valid a}

private theorem evenSequence_valid : Valid (fun i => 2 * (i + 1)) := by
  let e : ℕ → ℕ := fun i => 2 * (i + 1)
  change Valid e
  have he (i : ℕ) : remainder e i = e i := by
    exact Nat.mod_eq_of_lt (by dsimp [e]; omega)
  have hinj : Function.Injective e := by
    intro i j hij
    dsimp [e] at hij
    omega
  refine ⟨hinj, fun i => by dsimp [e]; omega, ?_, ?_⟩
  · intro i j hij
    apply hinj
    simpa only [he] using hij
  · intro i
    rw [he]
    have hpos : 0 < (e (i + 2)).gcd (e i) :=
      Nat.gcd_pos_of_pos_left _ (by dsimp [e]; omega)
    have hdiv : 2 ∣ (e (i + 2)).gcd (e i) :=
      Nat.dvd_gcd ⟨i + 2 + 1, rfl⟩ ⟨i + 1, rfl⟩
    exact ⟨by dsimp [e]; omega, (by decide : 1 < 2).trans_le (Nat.le_of_dvd hpos hdiv)⟩

private def possible (old : ValidSeq) (n value : ℕ) : Prop :=
  ∃ b : ValidSeq, (∀ j < n, b.1 j = old.1 j) ∧ b.1 n = value

private theorem possible_exists (old : ValidSeq) (n : ℕ) : ∃ v, possible old n v :=
  ⟨old.1 n, old, fun _ _ => rfl, rfl⟩

private noncomputable def chooseNext (old : ValidSeq) (n : ℕ) : ValidSeq :=
  Classical.choose (Nat.find_spec (possible_exists old n))

private theorem chooseNext_spec (old : ValidSeq) (n : ℕ) :
    (∀ j < n, (chooseNext old n).1 j = old.1 j) ∧
      (chooseNext old n).1 n = Nat.find (possible_exists old n) :=
  Classical.choose_spec (Nat.find_spec (possible_exists old n))

private noncomputable def prefixes (seed : ValidSeq) : ℕ → ValidSeq
  | 0 => seed
  | n + 1 => chooseNext (prefixes seed n) n

private theorem prefixes_agree (seed : ValidSeq) {n m i : ℕ} (hnm : n ≤ m) (hi : i < n) :
    (prefixes seed m).1 i = (prefixes seed n).1 i := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact ((chooseNext_spec (prefixes seed m) m).1 i (hi.trans_le hm)).trans ih

theorem OMA.solution : OMA.R_oeis_a377182_R1.H1 := by
  let seed : ValidSeq := ⟨fun i => 2 * (i + 1), evenSequence_valid⟩
  let a : ℕ → ℕ := fun i => (prefixes seed (i + 1)).1 i
  have hagree (m i : ℕ) (hi : i < m) : a i = (prefixes seed m).1 i :=
    (prefixes_agree seed (Nat.succ_le_of_lt hi) (Nat.lt_succ_self i)).symm
  have hrem (m i : ℕ) (hi : i + 1 < m) :
      remainder a i = remainder (prefixes seed m).1 i := by
    unfold remainder
    rw [hagree m i (by omega), hagree m (i + 1) hi]
  have hvalid : Valid a := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      let m := max i j + 1
      have hi : i < m := Nat.lt_succ_of_le (le_max_left i j)
      have hj : j < m := Nat.lt_succ_of_le (le_max_right i j)
      exact (prefixes seed m).2.1 (by simpa only [hagree m i hi, hagree m j hj] using hij)
    · intro i
      exact (prefixes seed (i + 1)).2.2.1 i
    · intro i j hij
      let m := max (i + 1) (j + 1) + 1
      have hi : i + 1 < m := Nat.lt_succ_of_le (le_max_left _ _)
      have hj : j + 1 < m := Nat.lt_succ_of_le (le_max_right _ _)
      exact (prefixes seed m).2.2.2.1 (by simpa only [hrem m i hi, hrem m j hj] using hij)
    · intro i
      rw [hagree (i + 3) (i + 2) (by omega), hrem (i + 3) i (by omega)]
      exact (prefixes seed (i + 3)).2.2.2.2 i
  refine ⟨a, hvalid, fun b hb => ?_⟩
  by_cases heq : a = b
  · exact Or.inl heq
  right
  have hex : ∃ i, a i ≠ b i := by
    by_contra! huniform
    exact heq (funext huniform)
  let i := Nat.find hex
  have hprefix (j : ℕ) (hj : j < i) : a j = b j :=
    not_not.mp (Nat.find_min hex hj)
  have hbpossible : possible (prefixes seed i) i (b i) :=
    ⟨⟨b, hb⟩, fun j hj => (hprefix j hj).symm.trans (hagree i j hj), rfl⟩
  have hle : a i ≤ b i := by
    change (chooseNext (prefixes seed i) i).1 i ≤ b i
    rw [(chooseNext_spec (prefixes seed i) i).2]
    exact Nat.find_min' (possible_exists (prefixes seed i) i) hbpossible
  exact ⟨i, hprefix, lt_of_le_of_ne hle (Nat.find_spec hex)⟩
