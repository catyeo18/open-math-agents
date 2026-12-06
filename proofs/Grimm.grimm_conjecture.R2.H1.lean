import OMAReductions.R_Grimm_grimm_conjecture_R2

private lemma grimm_dvd_dist {n a b d : ℕ} (ha : d ∣ n + a) (hb : d ∣ n + b) :
    d ∣ Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.add_sub_add_left n b a]
    exact Nat.dvd_sub hb ha
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.add_sub_add_left n a b]
    exact Nat.dvd_sub ha hb

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R2.H1 := by
  classical
  intro n k T hn hbad
  let P := T.biUnion (fun i => (n + i.val).primeFactors)
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hbad
  have hmax (p : ℕ) := Finset.exists_max_image T (fun i => (n + i.val).factorization p) hne
  choose atMax hmem hbest using hmax
  have hlt : (P.image atMax).card < T.card := lt_of_le_of_lt Finset.card_image_le hbad
  obtain ⟨i, hi, hfree⟩ : ∃ i ∈ T, i ∉ P.image atMax := by
    by_contra h
    push_neg at h
    exact (not_le.mpr hlt) (Finset.card_le_card h)
  refine ⟨i, hi, ?_⟩
  let L := (T.erase i).lcm (fun j => Nat.dist i.val j.val)
  have hL : L ≠ 0 := by
    intro hz
    obtain ⟨j, hj, hzero⟩ := Finset.lcm_eq_zero_iff.mp hz
    exact (Finset.mem_erase.mp hj).1 (Fin.ext (Nat.eq_of_dist_eq_zero hzero).symm)
  have hni := hn i hi
  change n + i.val ∣ L
  rw [← Nat.factorization_le_iff_dvd hni hL, Finsupp.le_def]
  intro p
  by_cases hp : p ∈ (n + i.val).primeFactors
  · have hprime := Nat.prime_of_mem_primeFactors hp
    have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨i, hi, hp⟩
    have hdiff : atMax p ≠ i := fun e => hfree (Finset.mem_image.mpr ⟨p, hpP, e⟩)
    have hpow : p ^ (n + i.val).factorization p ∣ n + (atMax p).val :=
      (hprime.pow_dvd_iff_le_factorization (hn _ (hmem p))).mpr (hbest p i hi)
    have hdist := grimm_dvd_dist (Nat.ordProj_dvd (n + i.val) p) hpow
    exact (hprime.pow_dvd_iff_le_factorization hL).mp
      (dvd_trans hdist (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hdiff, hmem p⟩)))
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    rw [hp]
    exact Nat.zero_le _
