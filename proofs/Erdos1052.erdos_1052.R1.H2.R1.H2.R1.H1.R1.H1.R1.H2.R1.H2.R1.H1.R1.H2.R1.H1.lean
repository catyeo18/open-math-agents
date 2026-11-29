import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Unconditional contradiction for step
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1`
via the Graham chain-potential bound on simple odd prime factors >= 49468
and a fixed-point rational branch-and-bound certificate over smooth leaves
for both S = {67280421310721, 274177} and S = {67280421310721, 137089}.
-/

namespace OMA.Proof_H1_F6Pair

open scoped BigOperators
open Finset

private def D : ℕ := 1000000000000000
private def Q : ℕ := 67280421310721

private def KList : List ℕ := [3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423]

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private def allSubsets : List ℕ → List ℕ
  | [] => [1]
  | r :: rs =>
    let rest := allSubsets rs
    rest ++ rest.map (· * r)

private def smallSubsets : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | r :: rs, lim =>
    let rest := smallSubsets rs lim
    rest ++ rest.filterMap (fun d => if d * r ≤ lim then some (d * r) else none)

private def prodOnePlusInvHi : List ℕ → ℕ
  | [] => D
  | r :: rs => ceilDiv (prodOnePlusInvHi rs * (r + 1)) r

private def oddK0PowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p2 => p2
  | fuel + 1, base, M, p2 =>
    if p2 * base ≤ M then oddK0PowAux fuel base M (4 * p2) else p2

private def oddK0Pow (base M : ℕ) : ℕ := oddK0PowAux 30 base M 2

private def genPowersAux : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, base, M, p2 =>
    if p2 * base ≤ M then
      (if 49469 ≤ p2 * base then [p2 * base - 1] else []) ++
        genPowersAux fuel base M (4 * p2)
    else []

private def genCands (U M : ℕ) (avail : List ℕ) : List ℕ :=
  (smallSubsets avail M).flatMap (fun d => genPowersAux 25 d M 2) ++
  (smallSubsets avail (M / U)).flatMap (fun d => genPowersAux 25 (d * U) M 2)

private def extraWits : List (ℕ × ℕ) := [
  (1243063, 89), (8388607, 47), (8773663, 281), (8773693, 919), (14152471, 991),
  (16777087, 71), (17547391, 569), (34650631, 97), (39778303, 2693), (56609887, 43),
  (113217991, 59), (129972223, 373), (134216671, 229), (259948543, 67), (308165317, 131),
  (318224383, 37), (452871967, 127), (489133543, 719), (536870911, 233), (905758207, 103),
  (935328007, 113), (1073733631, 8941), (1811514631, 167), (2079586303, 281), (2175054073, 311),
  (2246065663, 109), (2465283697, 43), (3741312031, 107)
]

private def isSmallComposite (w : ℕ) : Bool :=
  ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).any (fun f => f < w && w % f == 0) ||
  extraWits.any (fun p => p.1 == w && 1 < p.2 && p.2 < w && w % p.2 == 0)

private def checkCand (L_prod : ℕ) (chosen excl vleaves : List ℕ) (w : ℕ) : Bool :=
  vleaves.contains w || excl.contains w || chosen.contains w ||
  decide (2 * D * w ≤ L_prod * (w + 1)) || isSmallComposite w

private def tailBoundFP (U M : ℕ) (avail : List ℕ) : ℕ :=
  let P_hi := prodOnePlusInvHi avail
  let t1 := ceilDiv (2 * P_hi * U) ((U - 1) * (Q - 1))
  let t2 := ceilDiv (4 * P_hi) (3 * U * (U - 1))
  let ds0 := smallSubsets avail M
  let sum0 := (ds0.map (fun d => D / d)).sum
  let rem0 := P_hi - sum0
  let t3_rem := ceilDiv (4 * rem0) 3
  let t3_small := (ds0.map (fun d => ceilDiv (8 * D) (3 * oddK0Pow d M * d))).sum
  let ds1 := smallSubsets avail (M / U)
  let sum1 := (ds1.map (fun d => D / d)).sum
  let rem1 := P_hi - sum1
  let t4_rem := ceilDiv (4 * rem1) (3 * U)
  let t4_small := (ds1.map (fun d => ceilDiv (8 * D) (3 * oddK0Pow (d * U) M * d * U))).sum
  t1 + t2 + t3_rem + t3_small + t4_rem + t4_small

private inductive ProofTree
  | close (M : ℕ) (vleaves : List ℕ)
  | branch (w : ℕ) (consumed : List ℕ) (noW yesW : ProofTree)

private def checkTree (U : ℕ) (L_prod U_prod : ℕ)
    (chosen avail excl : List ℕ) : ProofTree → Bool
  | .close M vleaves =>
    decide (U ≤ M) &&
    decide (1 ≤ M) &&
    decide (M < 2 * 4 ^ 25) &&
    decide (M < U * U) &&
    decide (M < Q) &&
    (genCands U M avail).all (checkCand L_prod chosen excl vleaves) &&
    (let s_fp := (vleaves.map (fun w => ceilDiv (2 * D) (w + 1))).sum + tailBoundFP U M avail
     let U_eps := ceilDiv (U_prod * (D + 1)) D
     decide (s_fp < D) && decide (U_eps < 2 * (D - s_fp)))
  | .branch w consumed noW yesW =>
    decide (1 ≤ w) &&
    decide (w % 3 == 1) &&
    !chosen.contains w &&
    !avail.contains w &&
    consumed.all (fun r => (w + 1) % r == 0) &&
    checkTree U L_prod U_prod chosen avail (w :: excl) noW &&
    checkTree U ((L_prod * (w + 1)) / w) (ceilDiv (U_prod * (w + 1)) w)
      (w :: chosen) (avail.filter (fun r => !consumed.contains r) ++ [w]) excl yesW

private def stepLo (acc : ℕ) (p : ℕ) : ℕ := (acc * (p + 1)) / p
private def stepHi (acc : ℕ) (p : ℕ) : ℕ := ceilDiv (acc * (p + 1)) p

private def L_K : ℕ := KList.foldl stepLo D
private def U_K : ℕ := KList.foldl stepHi D

private def tree274177 : ProofTree :=
  .branch 63463 [7933]
    (
      .branch 131071 []
        (
          .close 200000000 [155383, 524287, 1015423, 8662657, 116916223]
        )
        (
          .branch 155383 [19423]
            (
              .close 200000000 [524287, 1015423, 4194271, 8662657, 67108351, 116916223]
            )
            (
              .branch 524287 []
                (
                  .close 200000000 [1015423, 4194271, 67108351, 116916223]
                )
                (
                  .branch 1015423 [7933]
                    (
                      .close 200000000 [1048573, 4194271, 16777183, 67108351, 116916223]
                    )
                    (
                      .close 200000000 [1048573, 4194271, 8123383, 16777183, 67108351, 116916223]
                    )
                )
            )
        )
    )
    (
      .close 200000000 [524287, 8662657, 116916223]
    )

private def tree137089 : ProofTree :=
  .branch 63463 [7933]
    (
      .branch 131071 []
        (
          .branch 155383 [19423]
            (
              .close 4000000000 [524287, 1015423, 4386847, 8662657, 61141693, 116916223, 280758271, 489131767, 554410111, 636452863, 2147483647]
            )
            (
              .close 4000000000 [524287, 1015423, 4386847, 61141693, 116916223, 280758271, 489131767, 1108813087, 2147483647]
            )
        )
        (
          .branch 155383 [19423]
            (
              .close 4000000000 [524287, 1015423, 4194271, 4386847, 8662657, 61141693, 67108351, 116916223, 280758271, 489131767, 554410111, 636452863, 2147483647]
            )
            (
              .branch 524287 []
                (
                  .branch 1015423 [7933]
                    (
                      .close 4000000000 [4194271, 4386847, 61141693, 67108351, 116916223, 280758271, 489131767, 1108813087, 2147483647]
                    )
                    (
                      .close 4000000000 [4194271, 4386847, 8123383, 61141693, 67108351, 116916223, 280758271, 489131767, 1108813087, 2147483647]
                    )
                )
                (
                  .branch 4194271 [131071]
                    (
                      .branch 4386847 []
                        (
                          .close 4000000000 [16777183, 61141693, 67108351, 116916223, 280758271, 489131767, 1108813087, 2147483647]
                        )
                        (
                          .close 4000000000 [16777183, 61141693, 67108351, 116916223, 140379103, 280758271, 489131767, 1108813087, 2147483647]
                        )
                    )
                    (
                      .branch 4386847 []
                        (
                          .close 4000000000 [16777183, 33554167, 61141693, 116916223, 280758271, 489131767, 1108813087, 2147483647]
                        )
                        (
                          .branch 16777183 [524287]
                            (
                              .branch 33554167 [4194271]
                                (
                                  .close 4000000000 [61141693, 116916223, 140379103, 280758271, 489131767, 1108813087, 2147483647]
                                )
                                (
                                  .close 4000000000 [61141693, 116916223, 140379103, 280758271, 489131767, 1073733343, 1108813087, 2147483647]
                                )
                            )
                            (
                              .branch 33554167 [4194271]
                                (
                                  .branch 61141693 [223]
                                    (
                                      .close 4000000000 [116916223, 140379103, 280758271, 489131767, 1108813087, 2147483647]
                                    )
                                    (
                                      .close 4000000000 [140379103, 280758271, 2147483647]
                                    )
                                )
                                (
                                  .branch 61141693 [223]
                                    (
                                      .branch 116916223 [223]
                                        (
                                          .close 4000000000 [140379103, 280758271, 489131767, 1073733343, 1108813087, 2147483647]
                                        )
                                        (
                                          .close 4000000000 [140379103, 280758271, 1073733343, 2147483647]
                                        )
                                    )
                                    (
                                      .branch 140379103 [4386847]
                                        (
                                          .close 4000000000 [280758271, 1073733343, 2147483647]
                                        )
                                        (
                                          .close 4000000000 [280758271, 1073733343, 2147483647]
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )
    (
      .close 4000000000 [4386847, 8662657, 61141693, 116916223, 280758271, 489131767, 554410111, 636452863, 2147483647]
    )

private theorem check_274177 :
    checkTree 274177 L_K U_K [] [223, 7933, 19423] [] tree274177 = true := by
  decide

private theorem check_137089 :
    checkTree 137089 (stepLo L_K 274177) (stepHi U_K 274177)
      [274177] [223, 7933, 19423, 274177] [] tree137089 = true := by
  decide

private theorem weierstrass_prod_one_sub {ι : Type*} (A : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ A, f i ≤ ∏ i ∈ A, (1 - f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha01 := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private noncomputable def activeSet (P L : Finset ℕ) (parent : ℕ → ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun x => ∀ p ∈ P \ L, parent p ≠ x)

private theorem chain_potential_le :
    ∀ k : ℕ, ∀ P L : Finset ℕ, P.card ≤ k → L ⊆ P →
      (∀ p ∈ P, 2 ≤ p) →
      ∀ parent : ℕ → ℕ,
        (∀ p ∈ P \ L, parent p ∈ P ∧ 2 * parent p ≤ p + 1) →
        (∀ p₁ ∈ P \ L, ∀ p₂ ∈ P \ L, parent p₁ = parent p₂ → p₁ = p₂) →
        (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) *
          (∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1))) ≤
          ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro P L hcard hLP _ parent _ _
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hL0 : L = ∅ := Finset.subset_empty.mp (hP0 ▸ hLP)
    simp [hP0, hL0, activeSet]
  | succ k ih =>
    intro P L hcard hLP hge2 parent hpar hinj
    by_cases hPne : P.Nonempty
    · let m := P.max' hPne
      have hmP : m ∈ P := Finset.max'_mem P hPne
      have hm2 : 2 ≤ m := hge2 m hmP
      have hm_not_par : ∀ p ∈ P \ L, parent p ≠ m := by
        intro p hp heq
        have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
        have hpm : p ≤ m := Finset.le_max' P p hpP
        have hstep := (hpar p hp).2
        rw [heq] at hstep
        omega
      have hm_act : m ∈ activeSet P L parent := by
        simp only [activeSet, Finset.mem_filter]
        exact ⟨hmP, hm_not_par⟩
      let P' := P.erase m
      let L' := L.erase m
      have hcard' : P'.card ≤ k := by
        have h1 : P'.card = P.card - 1 := Finset.card_erase_of_mem hmP
        omega
      have hLP' : L' ⊆ P' := Finset.erase_subset_erase m hLP
      have hge2' : ∀ p ∈ P', 2 ≤ p := fun p hp => hge2 p (Finset.mem_of_mem_erase hp)
      have hsdiff_sub : P' \ L' ⊆ P \ L := by
        intro p hp
        obtain ⟨hpP', hpL'⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hpm, hpP⟩ := Finset.mem_erase.mp hpP'
        refine Finset.mem_sdiff.mpr ⟨hpP, ?_⟩
        intro hpL
        exact hpL' (Finset.mem_erase.mpr ⟨hpm, hpL⟩)
      have hpar' : ∀ p ∈ P' \ L', parent p ∈ P' ∧ 2 * parent p ≤ p + 1 := by
        intro p hp
        have hp' := hsdiff_sub hp
        have h1 := hpar p hp'
        exact ⟨Finset.mem_erase.mpr ⟨hm_not_par p hp', h1.1⟩, h1.2⟩
      have hinj' : ∀ p₁ ∈ P' \ L', ∀ p₂ ∈ P' \ L', parent p₁ = parent p₂ → p₁ = p₂ :=
        fun p₁ hp₁ p₂ hp₂ heq => hinj p₁ (hsdiff_sub hp₁) p₂ (hsdiff_sub hp₂) heq
      have hIH := ih P' L' hcard' hLP' hge2' parent hpar' hinj'
      have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
      have hm1Q : (0 : ℚ) < (m : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
        linarith
      by_cases hmL : m ∈ L
      · have hsdiff_eq : P' \ L' = P \ L := by
          ext p
          simp only [P', L', Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hpm, hpP⟩, hpL'⟩
            exact ⟨hpP, fun hpL => hpL' ⟨hpm, hpL⟩⟩
          · rintro ⟨hpP, hpL⟩
            have hpm : p ≠ m := fun h => hpL (h ▸ hmL)
            exact ⟨⟨hpm, hpP⟩, fun h => hpL h.2⟩
        have hact_eq : activeSet P' L' parent = (activeSet P L parent).erase m := by
          ext x
          simp only [activeSet, Finset.mem_filter, Finset.mem_erase, P', hsdiff_eq]
          tauto
        have hPmul : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
            (((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p => ((p : ℚ) + 1) / (p : ℚ)) hmP).symm
        have hAmul : ∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1)) =
            ((m : ℚ) / ((m : ℚ) - 1)) * ∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1)) := by
          rw [hact_eq]
          exact (Finset.mul_prod_erase (activeSet P L parent)
            (fun x => (x : ℚ) / ((x : ℚ) - 1)) hm_act).symm
        have hLmul : ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) =
            (((m : ℚ) + 1) / ((m : ℚ) - 1)) * ∏ w ∈ L', (((w : ℚ) + 1) / ((w : ℚ) - 1)) :=
          (Finset.mul_prod_erase L (fun w => ((w : ℚ) + 1) / ((w : ℚ) - 1)) hmL).symm
        have hcancel : (((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1)) =
            ((m : ℚ) + 1) / ((m : ℚ) - 1) := by
          field_simp [hmQ.ne', hm1Q.ne']
        have hfnn : (0 : ℚ) ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) := by positivity
        rw [hPmul, hAmul, hLmul]
        calc ((((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
              (((m : ℚ) / ((m : ℚ) - 1)) * ∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1)))
            = (((m : ℚ) + 1) / ((m : ℚ) - 1)) *
                ((∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
                  (∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1)))) := by
              rw [← hcancel]; ring
          _ ≤ (((m : ℚ) + 1) / ((m : ℚ) - 1)) * ∏ w ∈ L', (((w : ℚ) + 1) / ((w : ℚ) - 1)) :=
              mul_le_mul_of_nonneg_left hIH hfnn
      · have hL'eq : L' = L := Finset.erase_eq_of_notMem hmL
        have hmSL : m ∈ P \ L := Finset.mem_sdiff.mpr ⟨hmP, hmL⟩
        let u := parent m
        have huP : u ∈ P := (hpar m hmSL).1
        have huStep : 2 * u ≤ m + 1 := (hpar m hmSL).2
        have hum : u ≠ m := hm_not_par m hmSL
        have hu2 : 2 ≤ u := hge2 u huP
        have hu_not_act : u ∉ (activeSet P L parent).erase m := by
          intro huA
          have huA' := (Finset.mem_erase.mp huA).2
          simp only [activeSet, Finset.mem_filter] at huA'
          exact huA'.2 m hmSL rfl
        have hact_eq : activeSet P' L' parent = insert u ((activeSet P L parent).erase m) := by
          ext x
          simp only [activeSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, P', hL'eq]
          constructor
          · rintro ⟨⟨hxm, hxP⟩, hxfor⟩
            by_cases hxu : x = u
            · exact Or.inl hxu
            · refine Or.inr ⟨hxm, hxP, ?_⟩
              intro p hp
              by_cases hpm : p = m
              · subst hpm
                exact fun h => hxu h.symm
              · exact hxfor p (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hpm, (Finset.mem_sdiff.mp hp).1⟩,
                    (Finset.mem_sdiff.mp hp).2⟩)
          · rintro (rfl | ⟨hxm, hxP, hxfor⟩)
            · refine ⟨⟨hum, huP⟩, ?_⟩
              intro p hp hpu
              have hp' := Finset.mem_sdiff.mp hp
              have hpm : p ≠ m := (Finset.mem_erase.mp hp'.1).1
              have hpSL : p ∈ P \ L :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hp'.1).2, hp'.2⟩
              exact hpm (hinj p hpSL m hmSL hpu)
            · refine ⟨⟨hxm, hxP⟩, ?_⟩
              intro p hp
              have hp' := Finset.mem_sdiff.mp hp
              exact hxfor p (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hp'.1).2, hp'.2⟩)
        have hPmul : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
            (((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p => ((p : ℚ) + 1) / (p : ℚ)) hmP).symm
        have hAmul : ∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1)) =
            ((m : ℚ) / ((m : ℚ) - 1)) *
              ∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)) :=
          (Finset.mul_prod_erase (activeSet P L parent)
            (fun x => (x : ℚ) / ((x : ℚ) - 1)) hm_act).symm
        have hA'mul : ∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1)) =
            ((u : ℚ) / ((u : ℚ) - 1)) *
              ∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)) := by
          rw [hact_eq, Finset.prod_insert hu_not_act]
        have huQ : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (by omega : 0 < u)
        have hu1Q : (0 : ℚ) < (u : ℚ) - 1 := by
          have : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu2
          linarith
        have hratio : (((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1)) ≤
            (u : ℚ) / ((u : ℚ) - 1) := by
          have h1 : (((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1)) =
              ((m : ℚ) + 1) / ((m : ℚ) - 1) := by field_simp [hmQ.ne', hm1Q.ne']
          rw [h1, div_le_div_iff₀ hm1Q hu1Q]
          have hstepQ : 2 * (u : ℚ) ≤ (m : ℚ) + 1 := by exact_mod_cast huStep
          nlinarith
        have hP'nn : 0 ≤ ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ)) :=
          Finset.prod_nonneg fun p hp => by
            have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by have := hge2' p hp; omega : 0 < p)
            positivity
        have hAnn : 0 ≤ ∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)) :=
          Finset.prod_nonneg fun x hx => by
            have hxP : x ∈ P := by
              have h1 := (Finset.mem_erase.mp hx).2
              simp only [activeSet, Finset.mem_filter] at h1
              exact h1.1
            have hx2 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge2 x hxP
            have : (0 : ℚ) < (x : ℚ) - 1 := by linarith
            positivity
        rw [hPmul, hAmul]
        calc ((((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
              (((m : ℚ) / ((m : ℚ) - 1)) *
                ∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)))
            = ((((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1))) *
                ((∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
                  (∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)))) := by ring
          _ ≤ ((u : ℚ) / ((u : ℚ) - 1)) *
                ((∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
                  (∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)))) :=
              mul_le_mul_of_nonneg_right hratio (mul_nonneg hP'nn hAnn)
          _ = (∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
                (∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1))) := by
              rw [hA'mul]; ring
          _ ≤ ∏ w ∈ L', (((w : ℚ) + 1) / ((w : ℚ) - 1)) := hIH
          _ = ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := by rw [hL'eq]
    · have hP0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPne
      have hL0 : L = ∅ := Finset.subset_empty.mp (hP0 ▸ hLP)
      simp [hP0, hL0, activeSet]

private theorem chain_prod_bound (P L : Finset ℕ) (hLP : L ⊆ P)
    (hge2 : ∀ p ∈ P, 2 ≤ p) (parent : ℕ → ℕ)
    (hpar : ∀ p ∈ P \ L, parent p ∈ P ∧ 2 * parent p ≤ p + 1)
    (hinj : ∀ p₁ ∈ P \ L, ∀ p₂ ∈ P \ L, parent p₁ = parent p₂ → p₁ = p₂) :
    ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := by
  have hpot := chain_potential_le P.card P L le_rfl hLP hge2 parent hpar hinj
  have hPnn : 0 ≤ ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by have := hge2 p hp; omega : 0 < p)
      positivity
  have hA1 : 1 ≤ ∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1)) :=
    Finset.one_le_prod fun x hx => by
      have hxP : x ∈ P := by
        simp only [activeSet, Finset.mem_filter] at hx
        exact hx.1
      have hx2 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge2 x hxP
      have hx1 : (0 : ℚ) < (x : ℚ) - 1 := by linarith
      rw [one_le_div hx1]
      linarith
  calc ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))
      = (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) * 1 := (mul_one _).symm
    _ ≤ (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) *
          (∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1))) :=
        mul_le_mul_of_nonneg_left hA1 hPnn
    _ ≤ ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := hpot

private theorem geom_sum_pos_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := by linarith
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have hne : r - 1 ≠ 0 := by linarith
    have hne' : 1 - r ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  rw [hrew, div_le_div_iff_of_pos_right h1r]
  linarith

private theorem geom_sum_icc_one_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, r ^ k ≤ r / (1 - r) := by
  have hbij : ∑ k ∈ Finset.Icc 1 N, r ^ k = ∑ i ∈ Finset.range N, r ^ (i + 1) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      congr 1
      omega
  rw [hbij]
  have hmul : ∑ i ∈ Finset.range N, r ^ (i + 1) = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
  rw [hmul]
  calc r * ∑ i ∈ Finset.range N, r ^ i
      ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (geom_sum_pos_le hr0 hr1 N) hr0
    _ = r / (1 - r) := by ring

private theorem div_le_ceilDiv {a b : ℕ} (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (ceilDiv a b : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  have hnat : a ≤ ceilDiv a b * b := by
    dsimp [ceilDiv]
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hdiv
    omega
  exact_mod_cast hnat

private theorem div_le_ceilDiv_scaled {a b : ℕ} (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (ceilDiv (a * D) b : ℚ) / (D : ℚ) := by
  have hDpos : (0 : ℚ) < (D : ℚ) := by dsimp [D]; positivity
  have h1 := div_le_ceilDiv (a := a * D) hb
  rw [le_div_iff₀ hDpos]
  calc (a : ℚ) / (b : ℚ) * (D : ℚ)
      = ((a * D : ℕ) : ℚ) / (b : ℚ) := by push_cast; ring
    _ ≤ (ceilDiv (a * D) b : ℚ) := h1

private theorem nat_div_le_div {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbQ]
  have hnat : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  exact_mod_cast hnat

private theorem allSubsets_pos :
    ∀ rs : List ℕ, (∀ r ∈ rs, 1 ≤ r) → ∀ d ∈ allSubsets rs, 1 ≤ d := by
  intro rs
  induction rs with
  | nil =>
    intro _ d hd
    simp [allSubsets] at hd
    omega
  | cons r rs ih =>
    intro hpos d hd
    simp only [allSubsets, List.mem_append, List.mem_map] at hd
    rcases hd with h1 | ⟨x, hx, rfl⟩
    · exact ih (fun y hy => hpos y (List.mem_cons_of_mem r hy)) d h1
    · have hx1 := ih (fun y hy => hpos y (List.mem_cons_of_mem r hy)) x hx
      have hr1 := hpos r (List.mem_cons_self ..)
      exact Nat.mul_pos hx1 hr1

private theorem allSubsets_sum_inv :
    ∀ rs : List ℕ, (∀ r ∈ rs, 1 ≤ r) →
      ((allSubsets rs).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
      (rs.map (fun r : ℕ => 1 + (1 : ℚ) / (r : ℚ))).prod := by
  intro rs
  induction rs with
  | nil => intro _; simp [allSubsets]
  | cons r rs ih =>
    intro hpos
    have hIH := ih (fun y hy => hpos y (List.mem_cons_of_mem r hy))
    have hmap : (((allSubsets rs).map (· * r)).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
        ((allSubsets rs).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum * ((1 : ℚ) / (r : ℚ)) := by
      rw [List.map_map, ← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply, Nat.cast_mul]
      ring
    simp only [allSubsets, List.map_append, List.sum_append, List.map_cons, List.prod_cons]
    rw [hmap, hIH]
    ring

private theorem smallSubsets_eq_filter :
    ∀ rs : List ℕ, ∀ lim : ℕ, 1 ≤ lim → (∀ r ∈ rs, 1 ≤ r) →
      smallSubsets rs lim = (allSubsets rs).filter (fun d => decide (d ≤ lim)) := by
  intro rs lim hlim
  induction rs with
  | nil =>
    intro _
    simp [smallSubsets, allSubsets, hlim]
  | cons r rs ih =>
    intro hpos
    have hr1 : 1 ≤ r := hpos r (List.mem_cons_self ..)
    have hIH := ih (fun y hy => hpos y (List.mem_cons_of_mem r hy))
    simp only [smallSubsets, allSubsets, List.filter_append, hIH]
    congr 1
    clear hIH ih hpos
    induction (allSubsets rs) with
    | nil => simp
    | cons d ds ih2 =>
      simp only [List.filter_cons, List.map_cons]
      by_cases hdr : d * r ≤ lim
      · have hd : d ≤ lim := by nlinarith
        simp [hdr, hd, ih2]
      · by_cases hd : d ≤ lim
        · simp [hdr, hd, ih2]
        · simp [hdr, hd, ih2]

private theorem prod_subset_mem_allSubsets :
    ∀ rs : List ℕ, rs.Nodup →
      ∀ T : Finset ℕ, T ⊆ rs.toFinset → (∏ r ∈ T, r) ∈ allSubsets rs := by
  classical
  intro rs
  induction rs with
  | nil =>
    intro _ T hT
    have hTe : T = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have := hT hx
      simp at this
    subst hTe
    simp [allSubsets]
  | cons r rs ih =>
    intro hnd T hT
    obtain ⟨hr_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hsub : T.erase r ⊆ rs.toFinset := by
      intro x hx
      obtain ⟨hxr, hxT⟩ := Finset.mem_erase.mp hx
      have hx' := hT hxT
      simp only [List.toFinset_cons, Finset.mem_insert] at hx'
      exact hx'.resolve_left hxr
    have hIH := ih hnd' (T.erase r) hsub
    simp only [allSubsets, List.mem_append, List.mem_map]
    by_cases hrT : r ∈ T
    · right
      refine ⟨∏ x ∈ T.erase r, x, hIH, ?_⟩
      rw [mul_comm, Finset.mul_prod_erase T (fun x => x) hrT]
    · left
      rwa [Finset.erase_eq_of_notMem hrT] at hIH

private theorem prodOnePlusInvHi_spec :
    ∀ rs : List ℕ, (∀ r ∈ rs, 1 ≤ r) →
      (rs.map (fun r : ℕ => 1 + (1 : ℚ) / (r : ℚ))).prod ≤
      (prodOnePlusInvHi rs : ℚ) / (D : ℚ) := by
  intro rs
  induction rs with
  | nil =>
    intro _
    have hD : (D : ℚ) ≠ 0 := by dsimp [D]; positivity
    simp [prodOnePlusInvHi, div_self hD]
  | cons r rs ih =>
    intro hpos
    have hr1 : 1 ≤ r := hpos r (List.mem_cons_self ..)
    have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    have hDpos : (0 : ℚ) < (D : ℚ) := by dsimp [D]; positivity
    have hIH := ih (fun y hy => hpos y (List.mem_cons_of_mem r hy))
    have h1r_nn : (0 : ℚ) ≤ 1 + (1 : ℚ) / (r : ℚ) := by positivity
    have hstep := div_le_ceilDiv (a := prodOnePlusInvHi rs * (r + 1)) (b := r) (by omega)
    simp only [List.map_cons, List.prod_cons, prodOnePlusInvHi]
    calc (1 + (1 : ℚ) / (r : ℚ)) * (rs.map (fun x : ℕ => 1 + (1 : ℚ) / (x : ℚ))).prod
        ≤ (1 + (1 : ℚ) / (r : ℚ)) * ((prodOnePlusInvHi rs : ℚ) / (D : ℚ)) :=
          mul_le_mul_of_nonneg_left hIH h1r_nn
      _ = (((prodOnePlusInvHi rs * (r + 1) : ℕ) : ℚ) / (r : ℚ)) / (D : ℚ) := by
          push_cast
          field_simp [hrQ.ne', hDpos.ne']
      _ ≤ (ceilDiv (prodOnePlusInvHi rs * (r + 1)) r : ℚ) / (D : ℚ) :=
          div_le_div_of_nonneg_right hstep hDpos.le

private theorem oddK0PowAux_pos :
    ∀ fuel base M p2 : ℕ, 0 < p2 → 0 < oddK0PowAux fuel base M p2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ p2 hp; exact hp
  | succ f ih =>
    intro base M p2 hp
    dsimp [oddK0PowAux]
    split
    · exact ih base M (4 * p2) (by omega)
    · exact hp

private theorem oddK0PowAux_factor :
    ∀ fuel base M i j : ℕ, i ≤ j → M < 2 * 4 ^ j * base →
      ∃ t : ℕ, 2 * 4 ^ j = oddK0PowAux fuel base M (2 * 4 ^ i) * 4 ^ t := by
  intro fuel
  induction fuel with
  | zero =>
    intro base M i j hij _
    refine ⟨j - i, ?_⟩
    dsimp [oddK0PowAux]
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
  | succ f ih =>
    intro base M i j hij hgt
    dsimp [oddK0PowAux]
    split
    · rename_i hle
      have hij' : i + 1 ≤ j := by
        by_contra h
        have heq : i = j := by omega
        subst heq
        omega
      have h4 : 4 * (2 * 4 ^ i) = 2 * 4 ^ (i + 1) := by ring
      rw [h4]
      exact ih base M (i + 1) j hij' hgt
    · refine ⟨j - i, ?_⟩
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]

private theorem mem_genPowersAux :
    ∀ fuel base M i j : ℕ, i ≤ j → j < i + fuel →
      49469 ≤ 2 * 4 ^ j * base → 2 * 4 ^ j * base ≤ M →
      2 * 4 ^ j * base - 1 ∈ genPowersAux fuel base M (2 * 4 ^ i) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hj; omega
  | succ f ih =>
    intro base M i j hij hlt hlo hhi
    have hmono : 2 * 4 ^ i * base ≤ 2 * 4 ^ j * base := by
      have hpow : 4 ^ i ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hij
      exact Nat.mul_le_mul_right base (Nat.mul_le_mul_left 2 hpow)
    have hleM : 2 * 4 ^ i * base ≤ M := hmono.trans hhi
    simp only [genPowersAux, hleM, ↓reduceIte, List.mem_append]
    by_cases heq : i = j
    · subst heq
      left
      simp [hlo]
    · right
      have h4 : 4 * (2 * 4 ^ i) = 2 * 4 ^ (i + 1) := by ring
      rw [h4]
      exact ih base M (i + 1) j (by omega) (by omega) hlo hhi

private theorem sum_toFinset_le (l : List ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
    have hIH := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    have ha0 : 0 ≤ f a := hf a (List.mem_cons_self ..)
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hat : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem hat]
      linarith
    · rw [Finset.sum_insert hat]
      linarith

private theorem list_sum_filter_add (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℚ) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp [hpa, ← ih] <;> ring

private theorem list_sum_le_sum {l : List ℕ} {f g : ℕ → ℚ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_sum_nat_div_le (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) :
    ((l.map (fun d : ℕ => D / d)).sum : ℚ) / (D : ℚ) ≤
    (l.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum := by
  have hDpos : (0 : ℚ) < (D : ℚ) := by dsimp [D]; positivity
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha1 : 1 ≤ a := hl a (List.mem_cons_self ..)
    have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
    have hIH := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
    have h1 : ((D / a : ℕ) : ℚ) / (D : ℚ) ≤ (1 : ℚ) / (a : ℚ) := by
      have hdiv := nat_div_le_div (a := D) (b := a) (by omega)
      calc ((D / a : ℕ) : ℚ) / (D : ℚ)
          ≤ ((D : ℚ) / (a : ℚ)) / (D : ℚ) := div_le_div_of_nonneg_right hdiv hDpos.le
        _ = (1 : ℚ) / (a : ℚ) := by field_simp [hDpos.ne', haQ.ne']
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    linarith

private theorem list_sum_ceilDiv_le (l : List ℕ) (num den : ℕ → ℕ) (hd : ∀ x ∈ l, 0 < den x) :
    (l.map (fun x => (num x : ℚ) / (den x : ℚ))).sum ≤
    ((l.map (fun x => ceilDiv (num x * D) (den x))).sum : ℚ) / (D : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := div_le_ceilDiv_scaled (a := num a) (b := den a) (hd a (List.mem_cons_self ..))
    have hIH := ih (fun x hx => hd x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    linarith

private theorem isSmallComposite_not_prime {w : ℕ} (h : isSmallComposite w = true) :
    ¬ w.Prime := by
  intro hp
  unfold isSmallComposite at h
  rw [Bool.or_eq_true] at h
  rcases h with hsmall | hextra
  · rw [List.any_eq_true] at hsmall
    obtain ⟨f, hfmem, hfcond⟩ := hsmall
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfcond
    have hfgt1 : 1 < f := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfmem
      omega
    have hdvd : f ∣ w := Nat.dvd_of_mod_eq_zero hfcond.2
    rcases hp.eq_one_or_self_of_dvd f hdvd with h1 | h2 <;> omega
  · rw [List.any_eq_true] at hextra
    obtain ⟨⟨x, f⟩, _, hfcond⟩ := hextra
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfcond
    obtain ⟨⟨⟨rfl, hf1⟩, hfw⟩, hmod⟩ := hfcond
    have hdvd : f ∣ x := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd f hdvd with h1 | h2 <;> omega

private theorem stepLo_spec {acc p : ℕ} {x : ℚ} (hp : 0 < p) (hacc : (acc : ℚ) / (D : ℚ) ≤ x) :
    (stepLo acc p : ℚ) / (D : ℚ) ≤ x * (((p : ℚ) + 1) / (p : ℚ)) := by
  have hDpos : (0 : ℚ) < (D : ℚ) := by dsimp [D]; positivity
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hdiv := nat_div_le_div (a := acc * (p + 1)) (b := p) hp
  calc (stepLo acc p : ℚ) / (D : ℚ)
      ≤ (((acc * (p + 1) : ℕ) : ℚ) / (p : ℚ)) / (D : ℚ) :=
        div_le_div_of_nonneg_right hdiv hDpos.le
    _ = ((acc : ℚ) / (D : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) := by
        push_cast; field_simp [hDpos.ne', hpQ.ne']
    _ ≤ x * (((p : ℚ) + 1) / (p : ℚ)) :=
        mul_le_mul_of_nonneg_right hacc (by positivity)

private theorem stepHi_spec {acc p : ℕ} {x : ℚ} (hp : 0 < p) (hacc : x ≤ (acc : ℚ) / (D : ℚ)) :
    x * (((p : ℚ) + 1) / (p : ℚ)) ≤ (stepHi acc p : ℚ) / (D : ℚ) := by
  have hDpos : (0 : ℚ) < (D : ℚ) := by dsimp [D]; positivity
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hdiv := div_le_ceilDiv (a := acc * (p + 1)) (b := p) hp
  calc x * (((p : ℚ) + 1) / (p : ℚ))
      ≤ ((acc : ℚ) / (D : ℚ)) * (((p : ℚ) + 1) / (p : ℚ)) :=
        mul_le_mul_of_nonneg_right hacc (by positivity)
    _ = (((acc * (p + 1) : ℕ) : ℚ) / (p : ℚ)) / (D : ℚ) := by
        push_cast; field_simp [hDpos.ne', hpQ.ne']
    _ ≤ (stepHi acc p : ℚ) / (D : ℚ) :=
        div_le_div_of_nonneg_right hdiv hDpos.le

private theorem foldl_stepLo_spec (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) :
    ∀ acc : ℕ, ∀ x : ℚ, (acc : ℚ) / (D : ℚ) ≤ x →
      ((l.foldl stepLo acc : ℕ) : ℚ) / (D : ℚ) ≤
      x * (l.map (fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ))).prod := by
  induction l with
  | nil => intro acc x h; simp [h]
  | cons p ps ih =>
    intro acc x h
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have h1 := stepLo_spec (hl p (List.mem_cons_self ..)) h
    have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem p hq)) (stepLo acc p) _ h1
    linarith [show x * (((p : ℚ) + 1) / (p : ℚ)) *
        (ps.map (fun q : ℕ => ((q : ℚ) + 1) / (q : ℚ))).prod =
        x * ((((p : ℚ) + 1) / (p : ℚ)) *
        (ps.map (fun q : ℕ => ((q : ℚ) + 1) / (q : ℚ))).prod) by ring]

private theorem foldl_stepHi_spec (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) :
    ∀ acc : ℕ, ∀ x : ℚ, x ≤ (acc : ℚ) / (D : ℚ) →
      x * (l.map (fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ))).prod ≤
      ((l.foldl stepHi acc : ℕ) : ℚ) / (D : ℚ) := by
  induction l with
  | nil => intro acc x h; simp [h]
  | cons p ps ih =>
    intro acc x h
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have h1 := stepHi_spec (hl p (List.mem_cons_self ..)) h
    have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem p hq)) (stepHi acc p) _ h1
    linarith [show x * (((p : ℚ) + 1) / (p : ℚ)) *
        (ps.map (fun q : ℕ => ((q : ℚ) + 1) / (q : ℚ))).prod =
        x * ((((p : ℚ) + 1) / (p : ℚ)) *
        (ps.map (fun q : ℕ => ((q : ℚ) + 1) / (q : ℚ))).prod) by ring]

private theorem prod_unitary_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ((((p ^ n.factorization p : ℕ) : ℚ) + 1) /
      ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpow := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  have hden_ne : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) ≠ 0 := by
    rw [← Nat.cast_prod, hpow]
    exact_mod_cast hn0
  rw [Finset.prod_div_distrib, div_eq_iff hden_ne]
  have hL : ∏ p ∈ n.primeFactors, ((((p ^ n.factorization p : ℕ) : ℚ) + 1)) =
      ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [hL, hprod, ← Nat.cast_prod, hpow]
  push_cast
  ring

private theorem simple_div_unique {n r c₁ c₂ : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hrPF : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr1 : n.factorization r = 1)
    (hc₁ : c₁ ∈ n.primeFactors) (hc₂ : c₂ ∈ n.primeFactors) (hne : c₁ ≠ c₂)
    (hd₁ : r ∣ 1 + c₁ ^ n.factorization c₁) :
    ¬ r ∣ 1 + c₂ ^ n.factorization c₂ := by
  intro hd₂
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsub : ({c₁, c₂} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hmul_dvd : (1 + c₁ ^ n.factorization c₁) * (1 + c₂ ^ n.factorization c₂) ∣ 2 * n := by
    rw [← hprod]
    have h1 := Finset.prod_dvd_prod_of_subset ({c₁, c₂} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    simpa [Finset.prod_pair hne] using h1
  have hr2_dvd_2n : r ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (Nat.mul_dvd_mul hd₁ hd₂).trans hmul_dvd
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrPF
  have hcop : (r ^ 2).Coprime 2 :=
    ((hrp.coprime_iff_not_dvd.mpr fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h)).pow_left 2)
  have hr2_dvd : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hr2_dvd_2n
  have hge2 : 2 ≤ n.factorization r := (hrp.pow_dvd_iff_le_factorization hn.2.ne').mp hr2_dvd
  omega

private theorem simple_sq_not_dvd {n r c : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hrPF : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr1 : n.factorization r = 1)
    (hc : c ∈ n.primeFactors) :
    ¬ r ^ 2 ∣ 1 + c ^ n.factorization c := by
  intro hd
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd_2n : r ^ 2 ∣ 2 * n := by
    rw [← hprod]
    exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hc)
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrPF
  have hcop : (r ^ 2).Coprime 2 :=
    ((hrp.coprime_iff_not_dvd.mpr fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h)).pow_left 2)
  have hr2_dvd : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hdvd_2n
  have hge2 : 2 ≤ n.factorization r := (hrp.pow_dvd_iff_le_factorization hn.2.ne').mp hr2_dvd
  omega

private theorem prime_274177 : Nat.Prime 274177 := by norm_num
private theorem prime_137089 : Nat.Prime 137089 := by norm_num

private structure Context (n U : ℕ) where
  hn : Erdos1052.IsUnitaryPerfect n
  hU_prime : U.Prime
  hU_ge : 137089 ≤ U
  hU_mod3 : U % 3 = 1
  hU_ne_Q : U ≠ Q
  hQ_prime : Q.Prime
  h2_mem : 2 ∈ n.primeFactors
  hS_eq : ∀ p, p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 → p = U ∨ p = Q
  hU_mem : U ∈ n.primeFactors
  hQ_mem : Q ∈ n.primeFactors
  hU_e : 8 ≤ n.factorization U
  hQ_e : 8 ≤ n.factorization Q
  hK_simple : ∀ q ∈ KList, q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1
  hP0_prop : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) \ KList.toFinset,
    p.Prime ∧ p ≠ 2 ∧ 49468 ≤ p ∧ p % 3 = 1
  hBase_le :
    ((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
    (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
     ((((Q ^ n.factorization Q : ℕ) : ℚ) + 1) / ((Q ^ n.factorization Q : ℕ) : ℚ))) ≤
    ((D : ℚ) + 1) / (D : ℚ)
  hBase_gt_one :
    1 < ((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
        (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
         ((((Q ^ n.factorization Q : ℕ) : ℚ) + 1) / ((Q ^ n.factorization Q : ℕ) : ℚ)))

private def P0 (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) \ KList.toFinset

private theorem Context.decomp {n U : ℕ} (ctx : Context n U) :
    2 =
      (((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
       (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
        ((((Q ^ n.factorization Q : ℕ) : ℚ) + 1) / ((Q ^ n.factorization Q : ℕ) : ℚ)))) *
      (∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
      (∏ p ∈ P0 n, (((p : ℚ) + 1) / (p : ℚ))) := by
  classical
  have h2eq := prod_unitary_eq_two ctx.hn
  let f : ℕ → ℚ := fun p => (((p ^ n.factorization p : ℕ) : ℚ) + 1) / ((p ^ n.factorization p : ℕ) : ℚ)
  have hpf_eq : n.primeFactors =
      insert 2 (insert U (insert Q (KList.toFinset ∪ P0 n))) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union, P0, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_erase]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h1 : n.factorization p = 1
        · by_cases hK : p ∈ KList.toFinset
          · exact Or.inr (Or.inr (Or.inr (Or.inl hK)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨⟨h2, hp⟩, h1⟩, hK⟩)))
        · rcases ctx.hS_eq p hp h2 h1 with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | hK | ⟨⟨⟨_, hp⟩, _⟩, _⟩)
      · exact ctx.h2_mem
      · exact ctx.hU_mem
      · exact ctx.hQ_mem
      · exact (ctx.hK_simple p (List.mem_toFinset.mp hK)).1
      · exact hp
  have hU2 : U ≠ 2 := by have := ctx.hU_ge; omega
  have hQ2 : Q ≠ 2 := by dsimp [Q]; omega
  have h2_not_KP : 2 ∉ KList.toFinset ∪ P0 n := by
    simp only [Finset.mem_union, List.mem_toFinset, P0, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_erase]
    rintro (hK | ⟨⟨⟨h2, _⟩, _⟩, _⟩)
    · exact (ctx.hK_simple 2 hK).2.1 rfl
    · exact h2 rfl
  have hU_not_KP : U ∉ KList.toFinset ∪ P0 n := by
    simp only [Finset.mem_union, List.mem_toFinset, P0, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_erase]
    rintro (hK | ⟨⟨_, h1⟩, _⟩)
    · have := (ctx.hK_simple U hK).2.2; have := ctx.hU_e; omega
    · have := ctx.hU_e; omega
  have hQ_not_KP : Q ∉ KList.toFinset ∪ P0 n := by
    simp only [Finset.mem_union, List.mem_toFinset, P0, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_erase]
    rintro (hK | ⟨⟨_, h1⟩, _⟩)
    · have := (ctx.hK_simple Q hK).2.2; have := ctx.hQ_e; omega
    · have := ctx.hQ_e; omega
  have hdisj : Disjoint KList.toFinset (P0 n) := disjoint_sdiff_self_right
  have h2eq' : ∏ p ∈ n.primeFactors, f p = 2 := h2eq
  rw [hpf_eq,
    Finset.prod_insert (by simp [hU2.symm, hQ2.symm, h2_not_KP]),
    Finset.prod_insert (by simp [ctx.hU_ne_Q, hU_not_KP]),
    Finset.prod_insert hQ_not_KP,
    Finset.prod_union hdisj] at h2eq'
  have hK_eq : ∏ q ∈ KList.toFinset, f q = ∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ)) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have h1 := (ctx.hK_simple q (List.mem_toFinset.mp hq)).2.2
    simp [f, h1]
  have hP_eq : ∏ p ∈ P0 n, f p = ∏ p ∈ P0 n, (((p : ℚ) + 1) / (p : ℚ)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : n.factorization p = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    simp [f, h1]
  rw [hK_eq, hP_eq] at h2eq'
  rw [← h2eq']
  dsimp [f]
  ring

private structure StateOK {n U : ℕ} (ctx : Context n U)
    (L_prod U_prod : ℕ) (chosen avail excl : List ℕ) : Prop where
  hch_nodup : chosen.Nodup
  hch_sub : ∀ p ∈ chosen, p ∈ P0 n
  hav_nodup : avail.Nodup
  hav_prop : ∀ r ∈ avail, r ∈ KList.toFinset ∪ chosen.toFinset ∧ r.Prime ∧ r ≠ 2 ∧
    n.factorization r = 1 ∧ r % 3 = 1
  hcons : ∀ r ∈ KList.toFinset ∪ chosen.toFinset, r ∉ avail →
    ∃ c ∈ KList.toFinset ∪ chosen.toFinset, r ∣ c + 1
  hexcl : ∀ e ∈ excl, e ∉ P0 n \ chosen.toFinset
  hL_le : (L_prod : ℚ) / (D : ℚ) ≤
    ∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))
  hU_ge : ∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ)) ≤
    (U_prod : ℚ) / (D : ℚ)

private theorem StateOK.leaf_factorization {n U : ℕ} {ctx : Context n U}
    {L_prod U_prod : ℕ} {chosen avail excl : List ℕ}
    (st : StateOK ctx L_prod U_prod chosen avail excl)
    {w : ℕ} (hwP : w ∈ P0 n \ chosen.toFinset)
    (hwL : ∀ q ∈ P0 n \ chosen.toFinset, ¬ q ∣ w + 1) :
    let d := ∏ r ∈ avail.toFinset.filter (fun r => r ∣ w + 1), r
    d ∈ allSubsets avail ∧
    (∀ r ∈ avail, 1 ≤ r) ∧
    (∀ r ∈ avail, r % 3 = 1) ∧
    d % 3 = 1 ∧
    1 ≤ (w + 1).factorization 2 ∧
    w + 1 = 2 ^ ((w + 1).factorization 2) * d *
      U ^ ((w + 1).factorization U) * Q ^ ((w + 1).factorization Q) := by
  classical
  have hwP0 : w ∈ P0 n := (Finset.mem_sdiff.mp hwP).1
  have hw_not_ch : w ∉ chosen.toFinset := (Finset.mem_sdiff.mp hwP).2
  have hwPF : w ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwP0).1).1).2
  have hw1 : n.factorization w = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwP0).1).2
  have hwp : w.Prime := (ctx.hP0_prop w hwP0).1
  have hw2 : w ≠ 2 := (ctx.hP0_prop w hwP0).2.1
  have hw_not_KC : w ∉ KList.toFinset ∪ chosen.toFinset := by
    simp only [Finset.mem_union]
    rintro (hK | hC)
    · exact (Finset.mem_sdiff.mp hwP0).2 hK
    · exact hw_not_ch hC
  have hw_odd : w % 2 = 1 := Nat.odd_iff.mp (hwp.odd_of_ne_two hw2)
  have h2_dvd : 2 ∣ w + 1 := by omega
  have hk1 : 1 ≤ (w + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) h2_dvd
  have hprod_eq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul ctx.hn
  have hw_dvd_2n : w + 1 ∣ 2 * n := by
    have h1 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hwPF
    rw [hprod_eq, hw1, pow_one, add_comm] at h1
    exact h1
  have hpf_sub : (w + 1).primeFactors ⊆ insert 2 (insert U (insert Q avail.toFinset)) := by
    intro r hr
    obtain ⟨hrp, hrdvd, _⟩ := Nat.mem_primeFactors.mp hr
    simp only [Finset.mem_insert]
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · have hcop : r.Coprime 2 :=
        hrp.coprime_iff_not_dvd.mpr fun h =>
          hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h)
      have hrn : r ∣ n := hcop.dvd_of_dvd_mul_left (hrdvd.trans hw_dvd_2n)
      have hrPF : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, ctx.hn.2.ne'⟩
      by_cases hr1 : n.factorization r = 1
      · by_cases hrKC : r ∈ KList.toFinset ∪ chosen.toFinset
        · by_cases hrav : r ∈ avail
          · exact Or.inr (Or.inr (Or.inr (List.mem_toFinset.mpr hrav)))
          · exfalso
            obtain ⟨c, hcKC, hrc⟩ := st.hcons r hrKC hrav
            have hcPF : c ∈ n.primeFactors ∧ n.factorization c = 1 := by
              simp only [Finset.mem_union] at hcKC
              rcases hcKC with hK | hC
              · have h := ctx.hK_simple c (List.mem_toFinset.mp hK)
                exact ⟨h.1, h.2.2⟩
              · have hP0 := st.hch_sub c (List.mem_toFinset.mp hC)
                have hf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hP0).1
                exact ⟨(Finset.mem_erase.mp hf.1).2, hf.2⟩
            have hcw : c ≠ w := fun h => hw_not_KC (h ▸ hcKC)
            have h1 : r ∣ 1 + c ^ n.factorization c := by rw [hcPF.2, pow_one, add_comm]; exact hrc
            have h2 : r ∣ 1 + w ^ n.factorization w := by rw [hw1, pow_one, add_comm]; exact hrdvd
            exact simple_div_unique ctx.hn hrPF hr2 hr1 hcPF.1 hwPF hcw h1 h2
        · exfalso
          have hrP : r ∈ P0 n \ chosen.toFinset := by
            simp only [P0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase, Finset.mem_union] at hrKC ⊢
            exact ⟨⟨⟨⟨hr2, hrPF⟩, hr1⟩, fun hK => hrKC (Or.inl hK)⟩, fun hC => hrKC (Or.inr hC)⟩
          exact hwL r hrP hrdvd
      · rcases ctx.hS_eq r hrPF hr2 hr1 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
  have hav_pos : ∀ r ∈ avail, 1 ≤ r := fun r hr => (st.hav_prop r hr).2.1.one_le
  have hav_mod3 : ∀ r ∈ avail, r % 3 = 1 := fun r hr => (st.hav_prop r hr).2.2.2.2
  let T := avail.toFinset.filter (fun r => r ∣ w + 1)
  let d := ∏ r ∈ T, r
  have hd_mem : d ∈ allSubsets avail :=
    prod_subset_mem_allSubsets avail st.hav_nodup T (Finset.filter_subset _ _)
  have hd_mod3 : d % 3 = 1 := by
    have hprod_mod : ∀ S : Finset ℕ, (∀ r ∈ S, r % 3 = 1) → (∏ r ∈ S, r) % 3 = 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha, Nat.mul_mod, h a (Finset.mem_insert_self a s),
          ih fun x hx => h x (Finset.mem_insert_of_mem hx)]
    exact hprod_mod T fun r hr => hav_mod3 r (List.mem_toFinset.mp (Finset.mem_filter.mp hr).1)
  have h2_not_av : 2 ∉ avail.toFinset := by
    intro h
    exact (st.hav_prop 2 (List.mem_toFinset.mp h)).2.2.1 rfl
  have hU_not_av : U ∉ avail.toFinset := by
    intro h
    have h1 := (st.hav_prop U (List.mem_toFinset.mp h)).2.2.2.1
    have := ctx.hU_e
    omega
  have hQ_not_av : Q ∉ avail.toFinset := by
    intro h
    have h1 := (st.hav_prop Q (List.mem_toFinset.mp h)).2.2.2.1
    have := ctx.hQ_e
    omega
  have hU2 : U ≠ 2 := by have := ctx.hU_ge; omega
  have hQ2 : Q ≠ 2 := by dsimp [Q]; omega
  have hfact_eq : w + 1 =
      2 ^ ((w + 1).factorization 2) * d *
        U ^ ((w + 1).factorization U) * Q ^ ((w + 1).factorization Q) := by
    have h1 : ∏ p ∈ (w + 1).primeFactors, p ^ (w + 1).factorization p = w + 1 :=
      OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self (by omega)
    have h2 : ∏ p ∈ (w + 1).primeFactors, p ^ (w + 1).factorization p =
        ∏ p ∈ insert 2 (insert U (insert Q avail.toFinset)), p ^ (w + 1).factorization p := by
      refine Finset.prod_subset hpf_sub fun p _ hp_not => ?_
      have hz : (w + 1).factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp_not
      simp [hz]
    rw [h2,
      Finset.prod_insert (by simp [hU2.symm, hQ2.symm, h2_not_av]),
      Finset.prod_insert (by simp [ctx.hU_ne_Q, hU_not_av]),
      Finset.prod_insert hQ_not_av] at h1
    have hav_prod : ∏ r ∈ avail.toFinset, r ^ (w + 1).factorization r = d := by
      have hsplit : ∏ r ∈ avail.toFinset, r ^ (w + 1).factorization r =
          (∏ r ∈ T, r ^ (w + 1).factorization r) *
          (∏ r ∈ avail.toFinset.filter (fun r => ¬ r ∣ w + 1), r ^ (w + 1).factorization r) :=
        (Finset.prod_filter_mul_prod_filter_not avail.toFinset (fun r => r ∣ w + 1) _).symm
      rw [hsplit]
      have hpart2 : ∏ r ∈ avail.toFinset.filter (fun r => ¬ r ∣ w + 1), r ^ (w + 1).factorization r = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hndvd := (Finset.mem_filter.mp hr).2
        have hz : (w + 1).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
        simp [hz]
      have hpart1 : ∏ r ∈ T, r ^ (w + 1).factorization r = d := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrav : r ∈ avail := List.mem_toFinset.mp (Finset.mem_filter.mp hr).1
        have hrdvd : r ∣ w + 1 := (Finset.mem_filter.mp hr).2
        have hprop := st.hav_prop r hrav
        have hrPF : r ∈ n.primeFactors := by
          rcases Finset.mem_union.mp hprop.1 with hK | hC
          · exact (ctx.hK_simple r (List.mem_toFinset.mp hK)).1
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp (st.hch_sub r (List.mem_toFinset.mp hC))).1).1).2
        have hpos : 1 ≤ (w + 1).factorization r :=
          hprop.2.1.factorization_pos_of_dvd (by omega) hrdvd
        have hnsq : ¬ r ^ 2 ∣ w + 1 := by
          intro hsq
          have hsq' : r ^ 2 ∣ 1 + w ^ n.factorization w := by rw [hw1, pow_one, add_comm]; exact hsq
          exact simple_sq_not_dvd ctx.hn hrPF hprop.2.2.1 hprop.2.2.2.1 hwPF hsq'
        have hle1 : (w + 1).factorization r ≤ 1 := by
          by_contra hgt
          exact hnsq ((hprop.2.1.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
        rw [show (w + 1).factorization r = 1 by omega, pow_one]
      rw [hpart1, hpart2, mul_one]
    rw [hav_prod] at h1
    calc w + 1
        = 2 ^ ((w + 1).factorization 2) * (U ^ ((w + 1).factorization U) *
            (Q ^ ((w + 1).factorization Q) * d)) := h1.symm
      _ = 2 ^ ((w + 1).factorization 2) * d *
            U ^ ((w + 1).factorization U) * Q ^ ((w + 1).factorization Q) := by ring
  exact ⟨hd_mem, hav_pos, hav_mod3, hd_mod3, hk1, hfact_eq⟩

private theorem odd_of_two_pow_mod3 {k : ℕ} (h : 2 ^ k % 3 = 2) : Odd k := by
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  obtain ⟨j, rfl⟩ := hev
  have h1 : 2 ^ (j + j) % 3 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod, show 2 ^ 2 % 3 = 1 by decide, one_pow]
    decide
  omega

private theorem sum_union_le_add {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

private theorem sum_box_le {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (B : Finset ι)
    (φ : ℕ → ι) (f : ℕ → ℚ) (g : ι → ℚ)
    (hmem : ∀ w ∈ A, φ w ∈ B)
    (hinj : ∀ w₁ ∈ A, ∀ w₂ ∈ A, φ w₁ = φ w₂ → w₁ = w₂)
    (heq : ∀ w ∈ A, f w = g (φ w))
    (hnn : ∀ y ∈ B, 0 ≤ g y) :
    ∑ w ∈ A, f w ≤ ∑ y ∈ B, g y := by
  calc ∑ w ∈ A, f w
      = ∑ w ∈ A, g (φ w) := Finset.sum_congr rfl heq
    _ = ∑ y ∈ A.image φ, g y := (Finset.sum_image (fun x hx y hy h => hinj x hx y hy h)).symm
    _ ≤ ∑ y ∈ B, g y := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmem) (fun y hy _ => hnn y hy)

private theorem rat_two_div_add_one_nonneg (w : ℕ) : (0 : ℚ) ≤ (2 : ℚ) / ((w : ℚ) + 1) :=
  div_nonneg (by norm_num) (by positivity)

private theorem rat_add_one_div_pos {q : ℕ} (hq : 0 < q) : (0 : ℚ) < ((q : ℚ) + 1) / (q : ℚ) := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  exact div_pos (by linarith) hqQ

private theorem rat_add_one_div_nonneg (q : ℕ) : (0 : ℚ) ≤ ((q : ℚ) + 1) / (q : ℚ) :=
  div_nonneg (by linarith [Nat.cast_nonneg (α := ℚ) q]) (Nat.cast_nonneg q)

private theorem rat_one_div_nat_nonneg (n : ℕ) : (0 : ℚ) ≤ (1 : ℚ) / (n : ℚ) :=
  div_nonneg zero_le_one (Nat.cast_nonneg n)

private theorem rat_div_nat_nonneg (a b : ℕ) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem KList_prime : ∀ q ∈ KList, q.Prime := by
  intro q hq
  simp only [KList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 1600000 in
private theorem tailBoundFP_spec {n U M : ℕ} {ctx : Context n U}
    {L_prod U_prod : ℕ} {chosen avail excl : List ℕ}
    (st : StateOK ctx L_prod U_prod chosen avail excl)
    (L : Finset ℕ) (hLP : L ⊆ P0 n \ chosen.toFinset)
    (hLleaf : ∀ w ∈ L, ∀ q ∈ P0 n \ chosen.toFinset, ¬ q ∣ w + 1)
    (hM1 : 1 ≤ M) (hUleM : U ≤ M) :
    ∑ w ∈ L.filter (fun w => M < w + 1), (2 : ℚ) / ((w : ℚ) + 1) ≤
    (tailBoundFP U M avail : ℚ) / (D : ℚ) := by
  classical
  let Lbig := L.filter (fun w => M < w + 1)
  have hDpos : (0 : ℚ) < (D : ℚ) := by dsimp [D]; positivity
  have hU_gt1 : 1 < U := by have := ctx.hU_ge; omega
  have hQ_gt1 : 1 < Q := by dsimp [Q]; omega
  have hav_pos : ∀ r ∈ avail, 1 ≤ r := fun r hr => (st.hav_prop r hr).2.1.one_le
  have hav_mod3 : ∀ r ∈ avail, r % 3 = 1 := fun r hr => (st.hav_prop r hr).2.2.2.2
  let N : ℕ := Lbig.sup (fun w => w + 1) + 2
  have hN_lt : ∀ w ∈ Lbig, ∀ p : ℕ, p.Prime → (w + 1).factorization p < N := by
    intro w hw p hp
    have hle1 : (w + 1).factorization p ≤ w + 1 := by
      have hpow : p ^ (w + 1).factorization p ≤ w + 1 :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (w + 1) p)
      have hlin : (w + 1).factorization p < p ^ (w + 1).factorization p :=
        Nat.lt_pow_self hp.one_lt
      omega
    have hsup : w + 1 ≤ Lbig.sup (fun x => x + 1) := Finset.le_sup (f := fun x => x + 1) hw
    omega
  let dOf : ℕ → ℕ := fun w => ∏ r ∈ avail.toFinset.filter (fun r => r ∣ w + 1), r
  let Lc := Lbig.filter (fun w => 1 ≤ (w + 1).factorization Q)
  let Lb2 := Lbig.filter (fun w => (w + 1).factorization Q = 0 ∧ 2 ≤ (w + 1).factorization U)
  let Lb0 := Lbig.filter (fun w => (w + 1).factorization Q = 0 ∧ (w + 1).factorization U = 0)
  let Lb1 := Lbig.filter (fun w => (w + 1).factorization Q = 0 ∧ (w + 1).factorization U = 1)
  have hsplit : ∑ w ∈ Lbig, (2 : ℚ) / ((w : ℚ) + 1) ≤
      (∑ w ∈ Lc, (2 : ℚ) / ((w : ℚ) + 1)) +
      (∑ w ∈ Lb2, (2 : ℚ) / ((w : ℚ) + 1)) +
      (∑ w ∈ Lb0, (2 : ℚ) / ((w : ℚ) + 1)) +
      (∑ w ∈ Lb1, (2 : ℚ) / ((w : ℚ) + 1)) := by
    have hsub : Lbig ⊆ Lc ∪ Lb2 ∪ Lb0 ∪ Lb1 := by
      intro w hw
      simp only [Finset.mem_union, Lc, Lb2, Lb0, Lb1, Finset.mem_filter]
      by_cases hc : 1 ≤ (w + 1).factorization Q
      · exact Or.inl (Or.inl (Or.inl ⟨hw, hc⟩))
      · have hc0 : (w + 1).factorization Q = 0 := by omega
        by_cases hb : 2 ≤ (w + 1).factorization U
        · exact Or.inl (Or.inl (Or.inr ⟨hw, hc0, hb⟩))
        · by_cases hb0 : (w + 1).factorization U = 0
          · exact Or.inl (Or.inr ⟨hw, hc0, hb0⟩)
          · exact Or.inr ⟨hw, hc0, by omega⟩
    calc ∑ w ∈ Lbig, (2 : ℚ) / ((w : ℚ) + 1)
        ≤ ∑ w ∈ Lc ∪ Lb2 ∪ Lb0 ∪ Lb1, (2 : ℚ) / ((w : ℚ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (∑ w ∈ Lc ∪ Lb2 ∪ Lb0, (2 : ℚ) / ((w : ℚ) + 1)) +
            ∑ w ∈ Lb1, (2 : ℚ) / ((w : ℚ) + 1) :=
          sum_union_le_add _ _ _ (fun _ _ => by positivity)
      _ ≤ ((∑ w ∈ Lc ∪ Lb2, (2 : ℚ) / ((w : ℚ) + 1)) +
            ∑ w ∈ Lb0, (2 : ℚ) / ((w : ℚ) + 1)) +
            ∑ w ∈ Lb1, (2 : ℚ) / ((w : ℚ) + 1) := by
          linarith [sum_union_le_add (Lc ∪ Lb2) Lb0 (fun w : ℕ => (2 : ℚ) / ((w : ℚ) + 1)) (fun _ _ => by positivity)]
      _ ≤ (∑ w ∈ Lc, (2 : ℚ) / ((w : ℚ) + 1)) +
          (∑ w ∈ Lb2, (2 : ℚ) / ((w : ℚ) + 1)) +
          (∑ w ∈ Lb0, (2 : ℚ) / ((w : ℚ) + 1)) +
          (∑ w ∈ Lb1, (2 : ℚ) / ((w : ℚ) + 1)) := by
          linarith [sum_union_le_add Lc Lb2 (fun w : ℕ => (2 : ℚ) / ((w : ℚ) + 1)) (fun _ _ => by positivity)]
  let P_rat : ℚ := (avail.map (fun r : ℕ => 1 + (1 : ℚ) / (r : ℚ))).prod
  have hP_rat_le : P_rat ≤ (prodOnePlusInvHi avail : ℚ) / (D : ℚ) :=
    prodOnePlusInvHi_spec avail hav_pos
  have hP_rat_eq : ((allSubsets avail).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum = P_rat :=
    allSubsets_sum_inv avail hav_pos
  have hP_fin_le : ∑ d ∈ (allSubsets avail).toFinset, (1 : ℚ) / (d : ℚ) ≤ P_rat := by
    rw [← hP_rat_eq]
    exact sum_toFinset_le (allSubsets avail) (fun d : ℕ => (1 : ℚ) / (d : ℚ)) fun _ _ => by positivity
  have hnat_sub_le : ∀ a b : ℕ, ((a : ℚ) - (b : ℚ)) ≤ ((a - b : ℕ) : ℚ) := by
    intro a b
    by_cases h : b ≤ a
    · rw [Nat.cast_sub h]
    · have : a - b = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [this, Nat.cast_zero]
      have hlt : (a : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : a < b)
      linarith
  have hoddK0_gt : ∀ base : ℕ, M < base → oddK0Pow base M = 2 := by
    intro base hgt
    dsimp [oddK0Pow, oddK0PowAux]
    have hnot : ¬ (2 * base ≤ M) := by omega
    simp [hnot]
  -- Part 1: Lc (c >= 1)
  have hLc_le : ∑ w ∈ Lc, (2 : ℚ) / ((w : ℚ) + 1) ≤
      (ceilDiv (2 * prodOnePlusInvHi avail * U) ((U - 1) * (Q - 1)) : ℚ) / (D : ℚ) := by
    let Box := (allSubsets avail).toFinset ×ˢ
      (Finset.Icc 1 N ×ˢ (Finset.range N ×ˢ Finset.Icc 1 N))
    let φ : ℕ → ℕ × ℕ × ℕ × ℕ := fun w =>
      (dOf w, (w + 1).factorization 2, (w + 1).factorization U, (w + 1).factorization Q)
    let g : ℕ × ℕ × ℕ × ℕ → ℚ := fun t =>
      (1 / (t.1 : ℚ)) * ((2 * (1 / 2 : ℚ) ^ t.2.1) *
        ((1 / (U : ℚ)) ^ t.2.2.1 * (1 / (Q : ℚ)) ^ t.2.2.2))
    have hbox_le : ∑ w ∈ Lc, (2 : ℚ) / ((w : ℚ) + 1) ≤ ∑ t ∈ Box, g t := by
      refine sum_box_le Lc Box φ (fun w => (2 : ℚ) / ((w : ℚ) + 1)) g ?_ ?_ ?_ (fun t _ => ?_)
      · intro w hw
        have hwbig : w ∈ Lbig := (Finset.mem_filter.mp hw).1
        have hwc : 1 ≤ (w + 1).factorization Q := (Finset.mem_filter.mp hw).2
        have hwL : w ∈ L := (Finset.mem_filter.mp hwbig).1
        have hfac := st.leaf_factorization (hLP hwL) (hLleaf w hwL)
        simp only [Box, Finset.mem_product, List.mem_toFinset, Finset.mem_Icc, Finset.mem_range, φ]
        refine ⟨hfac.1, ⟨hfac.2.2.2.2.1, (hN_lt w hwbig 2 Nat.prime_two).le⟩,
          hN_lt w hwbig U ctx.hU_prime, ⟨hwc, (hN_lt w hwbig Q ctx.hQ_prime).le⟩⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw₁L : w₁ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1
        have hw₂L : w₂ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1
        have hf1 := (st.leaf_factorization (hLP hw₁L) (hLleaf w₁ hw₁L)).2.2.2.2.2
        have hf2 := (st.leaf_factorization (hLP hw₂L) (hLleaf w₂ hw₂L)).2.2.2.2.2
        simp only [φ, Prod.mk.injEq] at heq
        obtain ⟨hd, hk, hb, hc⟩ := heq
        dsimp [dOf] at hd
        have hsum : w₁ + 1 = w₂ + 1 := by rw [hf1, hf2, hd, hk, hb, hc]
        omega
      · intro w hw
        have hwL : w ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
        have hfac := st.leaf_factorization (hLP hwL) (hLleaf w hwL)
        have hcast : ((w : ℚ) + 1) =
            (2 : ℚ) ^ ((w + 1).factorization 2) * (dOf w : ℚ) *
            (U : ℚ) ^ ((w + 1).factorization U) * (Q : ℚ) ^ ((w + 1).factorization Q) := by
          exact_mod_cast hfac.2.2.2.2.2
        dsimp [g, φ]
        rw [hcast]
        have hd_pos : (0 : ℚ) < (dOf w : ℚ) := by
          exact_mod_cast allSubsets_pos avail hav_pos (dOf w) hfac.1
        have hU_pos : (0 : ℚ) < (U : ℚ) := by exact_mod_cast (by omega : 0 < U)
        have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast (by omega : 0 < Q)
        simp only [one_div, inv_pow]
        field_simp [hd_pos.ne', hU_pos.ne', hQ_pos.ne']
      · exact mul_nonneg (rat_one_div_nat_nonneg t.1)
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
            (mul_nonneg (pow_nonneg (rat_one_div_nat_nonneg U) _)
              (pow_nonneg (rat_one_div_nat_nonneg Q) _)))
    have hprod_box : ∑ t ∈ Box, g t =
        (∑ d ∈ (allSubsets avail).toFinset, (1 : ℚ) / (d : ℚ)) *
        ((2 * ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℚ) ^ k) *
         ((∑ b ∈ Finset.range N, (1 / (U : ℚ)) ^ b) *
          (∑ c ∈ Finset.Icc 1 N, (1 / (Q : ℚ)) ^ c))) := by
      simp only [Box, g, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    have hk_le : 2 * ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℚ) ^ k ≤ 2 := by
      have h := geom_sum_icc_one_le (r := (1 / 2 : ℚ)) (by norm_num) (by norm_num) N
      linarith
    have hb_le : ∑ b ∈ Finset.range N, (1 / (U : ℚ)) ^ b ≤ (U : ℚ) / ((U : ℚ) - 1) := by
      have hU1 : (1 : ℚ) < (U : ℚ) := by exact_mod_cast hU_gt1
      have h1 : (1 / (U : ℚ)) < 1 := by rw [div_lt_one (by linarith)]; exact hU1
      have h := geom_sum_pos_le (r := 1 / (U : ℚ)) (by positivity) h1 N
      have hrew : 1 / (1 - 1 / (U : ℚ)) = (U : ℚ) / ((U : ℚ) - 1) := by
        field_simp [show (U : ℚ) ≠ 0 by linarith, show (U : ℚ) - 1 ≠ 0 by linarith]
      linarith
    have hc_le : ∑ c ∈ Finset.Icc 1 N, (1 / (Q : ℚ)) ^ c ≤ 1 / ((Q : ℚ) - 1) := by
      have hQ1 : (1 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ_gt1
      have h1 : (1 / (Q : ℚ)) < 1 := by rw [div_lt_one (by linarith)]; exact hQ1
      have h := geom_sum_icc_one_le (r := 1 / (Q : ℚ)) (by positivity) h1 N
      have hrew : (1 / (Q : ℚ)) / (1 - 1 / (Q : ℚ)) = 1 / ((Q : ℚ) - 1) := by
        field_simp [show (Q : ℚ) ≠ 0 by linarith, show (Q : ℚ) - 1 ≠ 0 by linarith]
      linarith
    have hU1Q : (0 : ℚ) < (U : ℚ) - 1 := by
      have : (1 : ℚ) < (U : ℚ) := by exact_mod_cast hU_gt1
      linarith
    have hQ1Q : (0 : ℚ) < (Q : ℚ) - 1 := by
      have : (1 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ_gt1
      linarith
    have hceil := div_le_ceilDiv (a := 2 * prodOnePlusInvHi avail * U)
      (b := (U - 1) * (Q - 1)) (Nat.mul_pos (by omega) (by omega))
    have hcast_den : (((U - 1) * (Q - 1) : ℕ) : ℚ) = ((U : ℚ) - 1) * ((Q : ℚ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    calc ∑ w ∈ Lc, (2 : ℚ) / ((w : ℚ) + 1)
        ≤ ∑ t ∈ Box, g t := hbox_le
      _ = (∑ d ∈ (allSubsets avail).toFinset, (1 : ℚ) / (d : ℚ)) *
          ((2 * ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℚ) ^ k) *
           ((∑ b ∈ Finset.range N, (1 / (U : ℚ)) ^ b) *
            (∑ c ∈ Finset.Icc 1 N, (1 / (Q : ℚ)) ^ c))) := hprod_box
      _ ≤ ((prodOnePlusInvHi avail : ℚ) / (D : ℚ)) *
          (2 * (((U : ℚ) / ((U : ℚ) - 1)) * (1 / ((Q : ℚ) - 1)))) := by
            have h1 := hP_fin_le.trans hP_rat_le
            have hnn1 : 0 ≤ ∑ d ∈ (allSubsets avail).toFinset, (1 : ℚ) / (d : ℚ) :=
              Finset.sum_nonneg fun d _ => rat_one_div_nat_nonneg d
            have hnn2 : 0 ≤ 2 * ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℚ) ^ k :=
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
            have hnn3 : 0 ≤ ∑ b ∈ Finset.range N, (1 / (U : ℚ)) ^ b :=
              Finset.sum_nonneg fun _ _ => pow_nonneg (rat_one_div_nat_nonneg U) _
            have hnn4 : 0 ≤ ∑ c ∈ Finset.Icc 1 N, (1 / (Q : ℚ)) ^ c :=
              Finset.sum_nonneg fun _ _ => pow_nonneg (rat_one_div_nat_nonneg Q) _
            gcongr
      _ = (((2 * prodOnePlusInvHi avail * U : ℕ) : ℚ) / (((U - 1) * (Q - 1) : ℕ) : ℚ)) / (D : ℚ) := by
            rw [hcast_den]
            push_cast
            field_simp [hDpos.ne', hU1Q.ne', hQ1Q.ne']
      _ ≤ (ceilDiv (2 * prodOnePlusInvHi avail * U) ((U - 1) * (Q - 1)) : ℚ) / (D : ℚ) :=
            div_le_div_of_nonneg_right hceil hDpos.le
  -- Helper: when Q-exponent is 0, 2-exponent is odd
  have hodd_k_of_c0 : ∀ w ∈ Lbig, (w + 1).factorization Q = 0 →
      Odd ((w + 1).factorization 2) := by
    intro w hwbig hc0
    have hwL : w ∈ L := (Finset.mem_filter.mp hwbig).1
    have hwP0 : w ∈ P0 n := (Finset.mem_sdiff.mp (hLP hwL)).1
    have hw3 : w % 3 = 1 := (ctx.hP0_prop w hwP0).2.2.2
    have hfac := st.leaf_factorization (hLP hwL) (hLleaf w hwL)
    have hfeq := hfac.2.2.2.2.2
    rw [hc0, pow_zero, mul_one] at hfeq
    have hpowU : U ^ ((w + 1).factorization U) % 3 = 1 := by
      rw [Nat.pow_mod, ctx.hU_mod3, one_pow]
      decide
    have hmod : 2 ^ ((w + 1).factorization 2) % 3 = 2 := by
      have h1 : (w + 1) % 3 = 2 := by omega
      rw [hfeq, Nat.mul_mod, Nat.mul_mod (2 ^ _), hfac.2.2.2.1, hpowU] at h1
      omega
    exact odd_of_two_pow_mod3 hmod
  -- Part 2: Lb2 (c = 0, b >= 2)
  have hLb2_le : ∑ w ∈ Lb2, (2 : ℚ) / ((w : ℚ) + 1) ≤
      (ceilDiv (4 * prodOnePlusInvHi avail) (3 * U * (U - 1)) : ℚ) / (D : ℚ) := by
    let Box := (allSubsets avail).toFinset ×ˢ (Finset.range N ×ˢ Finset.range N)
    let φ : ℕ → ℕ × ℕ × ℕ := fun w =>
      (dOf w, (w + 1).factorization 2 / 2, (w + 1).factorization U - 2)
    let g : ℕ × ℕ × ℕ → ℚ := fun t =>
      (1 / (t.1 : ℚ)) * (((1 / 4 : ℚ) ^ t.2.1) * ((1 / ((U : ℚ) ^ 2)) * (1 / (U : ℚ)) ^ t.2.2))
    have hbox_le : ∑ w ∈ Lb2, (2 : ℚ) / ((w : ℚ) + 1) ≤ ∑ t ∈ Box, g t := by
      refine sum_box_le Lb2 Box φ (fun w => (2 : ℚ) / ((w : ℚ) + 1)) g ?_ ?_ ?_ (fun t _ => ?_)
      · intro w hw
        have hwbig : w ∈ Lbig := (Finset.mem_filter.mp hw).1
        have hwL : w ∈ L := (Finset.mem_filter.mp hwbig).1
        have hfac := st.leaf_factorization (hLP hwL) (hLleaf w hwL)
        have hkN := hN_lt w hwbig 2 Nat.prime_two
        have hbN := hN_lt w hwbig U ctx.hU_prime
        simp only [Box, Finset.mem_product, List.mem_toFinset, Finset.mem_range, φ]
        exact ⟨hfac.1, by omega, by omega⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw₁big : w₁ ∈ Lbig := (Finset.mem_filter.mp hw₁).1
        have hw₂big : w₂ ∈ Lbig := (Finset.mem_filter.mp hw₂).1
        have hc₁ : (w₁ + 1).factorization Q = 0 := (Finset.mem_filter.mp hw₁).2.1
        have hc₂ : (w₂ + 1).factorization Q = 0 := (Finset.mem_filter.mp hw₂).2.1
        have hb₁ : 2 ≤ (w₁ + 1).factorization U := (Finset.mem_filter.mp hw₁).2.2
        have hb₂ : 2 ≤ (w₂ + 1).factorization U := (Finset.mem_filter.mp hw₂).2.2
        have hodd₁ := hodd_k_of_c0 w₁ hw₁big hc₁
        have hodd₂ := hodd_k_of_c0 w₂ hw₂big hc₂
        have hw₁L : w₁ ∈ L := (Finset.mem_filter.mp hw₁big).1
        have hw₂L : w₂ ∈ L := (Finset.mem_filter.mp hw₂big).1
        have hf1 := (st.leaf_factorization (hLP hw₁L) (hLleaf w₁ hw₁L)).2.2.2.2.2
        have hf2 := (st.leaf_factorization (hLP hw₂L) (hLleaf w₂ hw₂L)).2.2.2.2.2
        simp only [φ, Prod.mk.injEq] at heq
        obtain ⟨hd, hj, hb⟩ := heq
        obtain ⟨j₁, hj₁⟩ := hodd₁
        obtain ⟨j₂, hj₂⟩ := hodd₂
        have hk_eq : (w₁ + 1).factorization 2 = (w₂ + 1).factorization 2 := by omega
        have hb_eq : (w₁ + 1).factorization U = (w₂ + 1).factorization U := by omega
        dsimp [dOf] at hd
        have hsum : w₁ + 1 = w₂ + 1 := by rw [hf1, hf2, hd, hk_eq, hb_eq, hc₁, hc₂]
        omega
      · intro w hw
        have hwbig : w ∈ Lbig := (Finset.mem_filter.mp hw).1
        have hc0 : (w + 1).factorization Q = 0 := (Finset.mem_filter.mp hw).2.1
        have hb2 : 2 ≤ (w + 1).factorization U := (Finset.mem_filter.mp hw).2.2
        have hodd := hodd_k_of_c0 w hwbig hc0
        have hwL : w ∈ L := (Finset.mem_filter.mp hwbig).1
        have hfac := st.leaf_factorization (hLP hwL) (hLleaf w hwL)
        have hfeq := hfac.2.2.2.2.2
        rw [hc0, pow_zero, mul_one] at hfeq
        obtain ⟨j, hj⟩ := hodd
        have hjd : (w + 1).factorization 2 / 2 = j := by omega
        have h2pow : 2 ^ ((w + 1).factorization 2) = 2 * 4 ^ j := by
          rw [hj, pow_add, pow_one, pow_mul]; norm_num; ring
        have hUpow : U ^ ((w + 1).factorization U) = U ^ 2 * U ^ ((w + 1).factorization U - 2) := by
          rw [← pow_add, Nat.add_sub_cancel' hb2]
        rw [h2pow, hUpow] at hfeq
        have hcast : ((w : ℚ) + 1) =
            2 * (4 : ℚ) ^ j * (dOf w : ℚ) * ((U : ℚ) ^ 2 * (U : ℚ) ^ ((w + 1).factorization U - 2)) := by
          exact_mod_cast hfeq
        dsimp [g, φ]
        rw [hjd, hcast]
        have hd_pos : (0 : ℚ) < (dOf w : ℚ) := by
          exact_mod_cast allSubsets_pos avail hav_pos (dOf w) hfac.1
        have hU_pos : (0 : ℚ) < (U : ℚ) := by exact_mod_cast (by omega : 0 < U)
        simp only [one_div, inv_pow]
        field_simp [hd_pos.ne', hU_pos.ne']
      · exact mul_nonneg (rat_one_div_nat_nonneg t.1)
          (mul_nonneg (pow_nonneg (by norm_num) _)
            (mul_nonneg (div_nonneg zero_le_one (sq_nonneg _))
              (pow_nonneg (rat_one_div_nat_nonneg U) _)))
    have hprod_box : ∑ t ∈ Box, g t =
        (∑ d ∈ (allSubsets avail).toFinset, (1 : ℚ) / (d : ℚ)) *
        ((∑ j ∈ Finset.range N, (1 / 4 : ℚ) ^ j) *
         ((1 / ((U : ℚ) ^ 2)) * ∑ b ∈ Finset.range N, (1 / (U : ℚ)) ^ b)) := by
      simp only [Box, g, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    have hj_le : ∑ j ∈ Finset.range N, (1 / 4 : ℚ) ^ j ≤ 4 / 3 := by
      have h := geom_sum_pos_le (r := (1 / 4 : ℚ)) (by norm_num) (by norm_num) N
      linarith
    have hb_le : ∑ b ∈ Finset.range N, (1 / (U : ℚ)) ^ b ≤ (U : ℚ) / ((U : ℚ) - 1) := by
      have hU1 : (1 : ℚ) < (U : ℚ) := by exact_mod_cast hU_gt1
      have h1 : (1 / (U : ℚ)) < 1 := by rw [div_lt_one (by linarith)]; exact hU1
      have h := geom_sum_pos_le (r := 1 / (U : ℚ)) (by positivity) h1 N
      have hrew : 1 / (1 - 1 / (U : ℚ)) = (U : ℚ) / ((U : ℚ) - 1) := by
        field_simp [show (U : ℚ) ≠ 0 by linarith, show (U : ℚ) - 1 ≠ 0 by linarith]
      linarith
    have hUposQ : (0 : ℚ) < (U : ℚ) := by exact_mod_cast (by omega : 0 < U)
    have hU1Q : (0 : ℚ) < (U : ℚ) - 1 := by
      have : (1 : ℚ) < (U : ℚ) := by exact_mod_cast hU_gt1
      linarith
    have hceil := div_le_ceilDiv (a := 4 * prodOnePlusInvHi avail)
      (b := 3 * U * (U - 1)) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
    have hcast_den : ((3 * U * (U - 1) : ℕ) : ℚ) = 3 * (U : ℚ) * ((U : ℚ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp
    calc ∑ w ∈ Lb2, (2 : ℚ) / ((w : ℚ) + 1)
        ≤ ∑ t ∈ Box, g t := hbox_le
      _ = (∑ d ∈ (allSubsets avail).toFinset, (1 : ℚ) / (d : ℚ)) *
          ((∑ j ∈ Finset.range N, (1 / 4 : ℚ) ^ j) *
           ((1 / ((U : ℚ) ^ 2)) * ∑ b ∈ Finset.range N, (1 / (U : ℚ)) ^ b)) := hprod_box
      _ ≤ ((prodOnePlusInvHi avail : ℚ) / (D : ℚ)) *
          ((4 / 3) * ((1 / ((U : ℚ) ^ 2)) * ((U : ℚ) / ((U : ℚ) - 1)))) := by
            have h1 := hP_fin_le.trans hP_rat_le
            have hnn1 : 0 ≤ ∑ d ∈ (allSubsets avail).toFinset, (1 : ℚ) / (d : ℚ) :=
              Finset.sum_nonneg fun d _ => rat_one_div_nat_nonneg d
            have hnn2 : 0 ≤ ∑ j ∈ Finset.range N, (1 / 4 : ℚ) ^ j :=
              Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _
            have hnn3 : 0 ≤ ∑ b ∈ Finset.range N, (1 / (U : ℚ)) ^ b :=
              Finset.sum_nonneg fun _ _ => pow_nonneg (rat_one_div_nat_nonneg U) _
            gcongr
      _ = (((4 * prodOnePlusInvHi avail : ℕ) : ℚ) / ((3 * U * (U - 1) : ℕ) : ℚ)) / (D : ℚ) := by
            rw [hcast_den]
            push_cast
            field_simp [hDpos.ne', hUposQ.ne', hU1Q.ne']
      _ ≤ (ceilDiv (4 * prodOnePlusInvHi avail) (3 * U * (U - 1)) : ℚ) / (D : ℚ) :=
            div_le_div_of_nonneg_right hceil hDpos.le
  -- Helper for Parts 3 and 4 (b = 0 with mult = 1, lim = M; b = 1 with mult = U, lim = M / U)
  have hFixedMult : ∀ (mult lim : ℕ) (Ssub : Finset ℕ),
      0 < mult → 1 ≤ lim →
      (∀ d, d ≤ lim ↔ d * mult ≤ M) →
      (∀ w ∈ Ssub, w ∈ Lbig ∧ (w + 1).factorization Q = 0 ∧
        w + 1 = 2 ^ ((w + 1).factorization 2) * (dOf w * mult)) →
      ∑ w ∈ Ssub, (2 : ℚ) / ((w : ℚ) + 1) ≤
      ((ceilDiv (4 * (prodOnePlusInvHi avail - ((smallSubsets avail lim).map (fun d => D / d)).sum))
          (3 * mult) : ℚ) / (D : ℚ)) +
      ((((smallSubsets avail lim).map
          (fun d => ceilDiv (8 * D) (3 * oddK0Pow (d * mult) M * d * mult))).sum : ℚ) / (D : ℚ)) := by
    intro mult lim Ssub hmult hlim1 hlim_iff hSprop
    have hmultQ : (0 : ℚ) < (mult : ℚ) := by exact_mod_cast hmult
    have hex_t : ∀ w ∈ Ssub, ∃ t < N,
        2 ^ ((w + 1).factorization 2) = oddK0Pow (dOf w * mult) M * 4 ^ t := by
      intro w hw
      obtain ⟨hwbig, hc0, hfeq⟩ := hSprop w hw
      have hgtM : M < w + 1 := (Finset.mem_filter.mp hwbig).2
      obtain ⟨j, hj⟩ := hodd_k_of_c0 w hwbig hc0
      have h2pow : 2 ^ ((w + 1).factorization 2) = 2 * 4 ^ j := by
        rw [hj, pow_add, pow_one, pow_mul]; norm_num; ring
      have hgt' : M < 2 * 4 ^ j * (dOf w * mult) := by rw [← h2pow, ← hfeq]; exact hgtM
      obtain ⟨t, ht⟩ := oddK0PowAux_factor 30 (dOf w * mult) M 0 j (Nat.zero_le j) (by simpa using hgt')
      have hpos_k0 : 1 ≤ oddK0Pow (dOf w * mult) M :=
        oddK0PowAux_pos 30 (dOf w * mult) M 2 (by decide)
      have hkN := hN_lt w hwbig 2 Nat.prime_two
      have ht_lt : t < N := by
        have h4t : 4 ^ t ≤ 2 * 4 ^ j := by
          have h1 : 1 * 4 ^ t ≤ oddK0Pow (dOf w * mult) M * 4 ^ t :=
            Nat.mul_le_mul_right (4 ^ t) hpos_k0
          dsimp [oddK0Pow] at h1 ht ⊢
          omega
        have h4j : t ≤ j := by
          by_contra h
          have h1 : 4 ^ (j + 1) ≤ 4 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
          have h3 : 0 < 4 ^ j := Nat.pow_pos (by decide)
          omega
        omega
      exact ⟨t, ht_lt, by rw [h2pow]; exact ht⟩
    let tOf : ℕ → ℕ := fun w => if h : w ∈ Ssub then Classical.choose (hex_t w h) else 0
    let Box := (allSubsets avail).toFinset ×ˢ Finset.range N
    let φ : ℕ → ℕ × ℕ := fun w => (dOf w, tOf w)
    let g : ℕ × ℕ → ℚ := fun p =>
      ((2 : ℚ) / ((oddK0Pow (p.1 * mult) M : ℚ) * (p.1 : ℚ) * (mult : ℚ))) * ((1 / 4 : ℚ) ^ p.2)
    have hbox_le : ∑ w ∈ Ssub, (2 : ℚ) / ((w : ℚ) + 1) ≤ ∑ p ∈ Box, g p := by
      refine sum_box_le Ssub Box φ (fun w => (2 : ℚ) / ((w : ℚ) + 1)) g ?_ ?_ ?_ (fun p _ => ?_)
      · intro w hw
        have hwbig := (hSprop w hw).1
        have hwL : w ∈ L := (Finset.mem_filter.mp hwbig).1
        have hfac := st.leaf_factorization (hLP hwL) (hLleaf w hwL)
        have htspec := Classical.choose_spec (hex_t w hw)
        simp only [Box, Finset.mem_product, List.mem_toFinset, Finset.mem_range, φ, tOf, dif_pos hw]
        exact ⟨hfac.1, htspec.1⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [φ, Prod.mk.injEq] at heq
        obtain ⟨hd, ht⟩ := heq
        have ht1 := (Classical.choose_spec (hex_t w₁ hw₁)).2
        have ht2 := (Classical.choose_spec (hex_t w₂ hw₂)).2
        have hfeq1 := (hSprop w₁ hw₁).2.2
        have hfeq2 := (hSprop w₂ hw₂).2.2
        simp only [tOf, dif_pos hw₁, dif_pos hw₂] at ht
        have hsum : w₁ + 1 = w₂ + 1 := by rw [hfeq1, hfeq2, ht1, ht2, ht, hd]
        omega
      · intro w hw
        have hwbig := (hSprop w hw).1
        have hwL : w ∈ L := (Finset.mem_filter.mp hwbig).1
        have hfac := st.leaf_factorization (hLP hwL) (hLleaf w hwL)
        have htspec := (Classical.choose_spec (hex_t w hw)).2
        have hfeq := (hSprop w hw).2.2
        rw [htspec] at hfeq
        have hcast : ((w : ℚ) + 1) =
            (oddK0Pow (dOf w * mult) M : ℚ) * (4 : ℚ) ^ (tOf w) * ((dOf w : ℚ) * (mult : ℚ)) := by
          simp only [tOf, dif_pos hw]
          exact_mod_cast hfeq
        dsimp [g, φ]
        rw [hcast]
        have hd_pos : (0 : ℚ) < (dOf w : ℚ) := by
          exact_mod_cast allSubsets_pos avail hav_pos (dOf w) hfac.1
        have hk0_pos : (0 : ℚ) < (oddK0Pow (dOf w * mult) M : ℚ) := by
          exact_mod_cast oddK0PowAux_pos 30 (dOf w * mult) M 2 (by decide)
        simp only [one_div, inv_pow]
        field_simp [hd_pos.ne', hk0_pos.ne', hmultQ.ne']
      · exact mul_nonneg (div_nonneg (by norm_num)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
          (pow_nonneg (by norm_num) _)
    have hsum_d : ∑ p ∈ Box, g p ≤
        ((allSubsets avail).map (fun d : ℕ =>
          (8 : ℚ) / ((3 * oddK0Pow (d * mult) M * d * mult : ℕ) : ℚ))).sum := by
      rw [show ∑ p ∈ Box, g p = ∑ d ∈ (allSubsets avail).toFinset,
          (((2 : ℚ) / ((oddK0Pow (d * mult) M : ℚ) * (d : ℚ) * (mult : ℚ))) *
            ∑ t ∈ Finset.range N, (1 / 4 : ℚ) ^ t) by
        simp only [Box, g, Finset.sum_product, ← Finset.mul_sum]]
      have hgeom : ∑ t ∈ Finset.range N, (1 / 4 : ℚ) ^ t ≤ 4 / 3 := by
        have h := geom_sum_pos_le (r := (1 / 4 : ℚ)) (by norm_num) (by norm_num) N
        linarith
      calc ∑ d ∈ (allSubsets avail).toFinset,
            (((2 : ℚ) / ((oddK0Pow (d * mult) M : ℚ) * (d : ℚ) * (mult : ℚ))) *
              ∑ t ∈ Finset.range N, (1 / 4 : ℚ) ^ t)
          ≤ ∑ d ∈ (allSubsets avail).toFinset,
            (8 : ℚ) / ((3 * oddK0Pow (d * mult) M * d * mult : ℕ) : ℚ) := by
              refine Finset.sum_le_sum fun d _ => ?_
              have hnn_d : (0 : ℚ) ≤
                  (2 : ℚ) / ((oddK0Pow (d * mult) M : ℚ) * (d : ℚ) * (mult : ℚ)) :=
                div_nonneg (by norm_num)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
              have h1 := mul_le_mul_of_nonneg_left hgeom hnn_d
              have hrew : (2 : ℚ) / ((oddK0Pow (d * mult) M : ℚ) * (d : ℚ) * (mult : ℚ)) * (4 / 3) =
                  (8 : ℚ) / ((3 * oddK0Pow (d * mult) M * d * mult : ℕ) : ℚ) := by
                push_cast; ring
              linarith
        _ ≤ ((allSubsets avail).map (fun d : ℕ =>
              (8 : ℚ) / ((3 * oddK0Pow (d * mult) M * d * mult : ℕ) : ℚ))).sum :=
            sum_toFinset_le _ _ fun d _ => rat_div_nat_nonneg 8 _
    let fterm : ℕ → ℚ := fun d => (8 : ℚ) / ((3 * oddK0Pow (d * mult) M * d * mult : ℕ) : ℚ)
    have hsplit_list := list_sum_filter_add (allSubsets avail) (fun d => decide (d ≤ lim)) fterm
    have hsmall_eq : (allSubsets avail).filter (fun d => decide (d ≤ lim)) = smallSubsets avail lim :=
      (smallSubsets_eq_filter avail lim hlim1 hav_pos).symm
    have hsmall_pos : ∀ d ∈ smallSubsets avail lim, 1 ≤ d := by
      intro d hd
      rw [← hsmall_eq, List.mem_filter] at hd
      exact allSubsets_pos avail hav_pos d hd.1
    have hsmall_le : ((smallSubsets avail lim).map fterm).sum ≤
        (((smallSubsets avail lim).map
          (fun d => ceilDiv (8 * D) (3 * oddK0Pow (d * mult) M * d * mult))).sum : ℚ) / (D : ℚ) := by
      exact list_sum_ceilDiv_le (smallSubsets avail lim) (fun _ => 8)
        (fun d => 3 * oddK0Pow (d * mult) M * d * mult) fun d hd => by
          have hd1 := hsmall_pos d hd
          have hk0 := oddK0PowAux_pos 30 (d * mult) M 2 (by decide)
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hk0) hd1) hmult
    have hbig_le : (((allSubsets avail).filter (fun d => !decide (d ≤ lim))).map fterm).sum ≤
        (ceilDiv (4 * (prodOnePlusInvHi avail - ((smallSubsets avail lim).map (fun d => D / d)).sum))
          (3 * mult) : ℚ) / (D : ℚ) := by
      have hterm_eq : (((allSubsets avail).filter (fun d => !decide (d ≤ lim))).map fterm).sum =
          ((4 : ℚ) / (3 * (mult : ℚ))) *
          (((allSubsets avail).filter (fun d => !decide (d ≤ lim))).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum := by
        rw [← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun d hd => ?_
        rw [List.mem_filter] at hd
        have hnotle : ¬ d ≤ lim := by simpa using hd.2
        have hgtM : M < d * mult := by
          have := (hlim_iff d).not.mp hnotle
          omega
        have hk02 : oddK0Pow (d * mult) M = 2 := hoddK0_gt (d * mult) hgtM
        dsimp [fterm]
        rw [hk02]
        push_cast
        ring
      have hinv_split := list_sum_filter_add (allSubsets avail) (fun d => decide (d ≤ lim))
        (fun d : ℕ => (1 : ℚ) / (d : ℚ))
      rw [hsmall_eq, hP_rat_eq] at hinv_split
      have hsum_div_le := list_sum_nat_div_le (smallSubsets avail lim) hsmall_pos
      have hrem_le : (((allSubsets avail).filter (fun d => !decide (d ≤ lim))).map
          (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum ≤
          (((prodOnePlusInvHi avail - ((smallSubsets avail lim).map (fun d => D / d)).sum : ℕ) : ℚ)) / (D : ℚ) := by
        have h1 : (((allSubsets avail).filter (fun d => !decide (d ≤ lim))).map
            (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
            P_rat - ((smallSubsets avail lim).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum := by linarith
        have h2 : P_rat - ((smallSubsets avail lim).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum ≤
            ((prodOnePlusInvHi avail : ℚ) -
              (((smallSubsets avail lim).map (fun d => D / d)).sum : ℚ)) / (D : ℚ) := by
          rw [sub_div]
          linarith
        have h3 := hnat_sub_le (prodOnePlusInvHi avail) (((smallSubsets avail lim).map (fun d => D / d)).sum)
        exact h1.le.trans (h2.trans (div_le_div_of_nonneg_right h3 hDpos.le))
      have hceil := div_le_ceilDiv
        (a := 4 * (prodOnePlusInvHi avail - ((smallSubsets avail lim).map (fun d => D / d)).sum))
        (b := 3 * mult) (Nat.mul_pos (by decide) hmult)
      rw [hterm_eq]
      calc ((4 : ℚ) / (3 * (mult : ℚ))) *
            (((allSubsets avail).filter (fun d => !decide (d ≤ lim))).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum
          ≤ ((4 : ℚ) / (3 * (mult : ℚ))) *
            ((((prodOnePlusInvHi avail - ((smallSubsets avail lim).map (fun d => D / d)).sum : ℕ) : ℚ)) / (D : ℚ)) :=
              mul_le_mul_of_nonneg_left hrem_le
                (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg mult)))
        _ = (((4 * (prodOnePlusInvHi avail - ((smallSubsets avail lim).map (fun d => D / d)).sum) : ℕ) : ℚ) /
              ((3 * mult : ℕ) : ℚ)) / (D : ℚ) := by
              push_cast; ring
        _ ≤ (ceilDiv (4 * (prodOnePlusInvHi avail - ((smallSubsets avail lim).map (fun d => D / d)).sum))
              (3 * mult) : ℚ) / (D : ℚ) :=
              div_le_div_of_nonneg_right hceil hDpos.le
    calc ∑ w ∈ Ssub, (2 : ℚ) / ((w : ℚ) + 1)
        ≤ ∑ p ∈ Box, g p := hbox_le
      _ ≤ ((allSubsets avail).map fterm).sum := hsum_d
      _ = ((smallSubsets avail lim).map fterm).sum +
          (((allSubsets avail).filter (fun d => !decide (d ≤ lim))).map fterm).sum := by
            rw [← hsmall_eq]; exact hsplit_list.symm
      _ ≤ _ := by linarith
  have hLb0_le := hFixedMult 1 M Lb0 (by decide) hM1 (fun d => by simp) fun w hw => by
    have hwbig : w ∈ Lbig := (Finset.mem_filter.mp hw).1
    have hc0 : (w + 1).factorization Q = 0 := (Finset.mem_filter.mp hw).2.1
    have hb0 : (w + 1).factorization U = 0 := (Finset.mem_filter.mp hw).2.2
    have hwL : w ∈ L := (Finset.mem_filter.mp hwbig).1
    have hfeq := (st.leaf_factorization (hLP hwL) (hLleaf w hwL)).2.2.2.2.2
    rw [hc0, hb0, pow_zero, pow_zero, mul_one, mul_one] at hfeq
    exact ⟨hwbig, hc0, by simpa using hfeq⟩
  have hLb1_le := hFixedMult U (M / U) Lb1 (by omega)
    ((Nat.le_div_iff_mul_le (show 0 < U by omega)).mpr (by rw [one_mul]; exact hUleM))
    (fun d => Nat.le_div_iff_mul_le (show 0 < U by omega)) fun w hw => by
    have hwbig : w ∈ Lbig := (Finset.mem_filter.mp hw).1
    have hc0 : (w + 1).factorization Q = 0 := (Finset.mem_filter.mp hw).2.1
    have hb1 : (w + 1).factorization U = 1 := (Finset.mem_filter.mp hw).2.2
    have hwL : w ∈ L := (Finset.mem_filter.mp hwbig).1
    have hfeq := (st.leaf_factorization (hLP hwL) (hLleaf w hwL)).2.2.2.2.2
    rw [hc0, hb1, pow_zero, pow_one, mul_one, mul_assoc] at hfeq
    exact ⟨hwbig, hc0, hfeq⟩
  dsimp [tailBoundFP]
  simp only [Nat.cast_add, add_div, mul_one] at hLb0_le ⊢
  linarith

set_option maxHeartbeats 800000 in
private theorem tree_unsat {n U : ℕ} (ctx : Context n U) :
    ∀ t : ProofTree, ∀ L_prod U_prod : ℕ, ∀ chosen avail excl : List ℕ,
      StateOK ctx L_prod U_prod chosen avail excl →
      checkTree U L_prod U_prod chosen avail excl t = true → False := by
  classical
  intro t
  induction t with
  | close M vleaves =>
    intro L_prod U_prod chosen avail excl st hchk
    dsimp [checkTree] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hUleM, hM1⟩, hMpow⟩, hMU2⟩, hMQ⟩, hcands⟩, hs_lt, hUeps_lt⟩ := hchk
    let P : Finset ℕ := P0 n \ chosen.toFinset
    let L : Finset ℕ := P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p + 1)
    let parent : ℕ → ℕ := fun p =>
      if h : ∃ q ∈ P, q ∣ p + 1 then Classical.choose h else 0
    have hP_ge2 : ∀ p ∈ P, 2 ≤ p := fun p hp =>
      (ctx.hP0_prop p (Finset.mem_sdiff.mp hp).1).1.two_le
    have hpar_spec : ∀ p ∈ P \ L, parent p ∈ P ∧ parent p ∣ p + 1 := by
      intro p hp
      obtain ⟨hpP, hpL⟩ := Finset.mem_sdiff.mp hp
      have hex : ∃ q ∈ P, q ∣ p + 1 := by
        by_contra hno
        push Not at hno
        exact hpL (Finset.mem_filter.mpr ⟨hpP, hno⟩)
      dsimp [parent]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    have hpar_bound : ∀ p ∈ P \ L, parent p ∈ P ∧ 2 * parent p ≤ p + 1 := by
      intro p hp
      obtain ⟨hqP, hqdvd⟩ := hpar_spec p hp
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
      have hpp := (ctx.hP0_prop p (Finset.mem_sdiff.mp hpP).1).1
      have hp2 := (ctx.hP0_prop p (Finset.mem_sdiff.mp hpP).1).2.1
      have hqp := (ctx.hP0_prop (parent p) (Finset.mem_sdiff.mp hqP).1).1
      have hq2 := (ctx.hP0_prop (parent p) (Finset.mem_sdiff.mp hqP).1).2.1
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
      have hq_odd : parent p % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
      obtain ⟨k, hk⟩ := hqdvd
      have hk_even : k % 2 = 0 := by
        have h2 : (p + 1) % 2 = 0 := by omega
        rw [hk, Nat.mul_mod, hq_odd] at h2
        omega
      have hk2 : 2 ≤ k := by
        have : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
        omega
      exact ⟨hqP, by nlinarith⟩
    have hpar_inj : ∀ p₁ ∈ P \ L, ∀ p₂ ∈ P \ L, parent p₁ = parent p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hne
      obtain ⟨hqP, hd₁⟩ := hpar_spec p₁ hp₁
      have hd₂ : parent p₁ ∣ p₂ + 1 := heq ▸ (hpar_spec p₂ hp₂).2
      have hqP0 : parent p₁ ∈ P0 n := (Finset.mem_sdiff.mp hqP).1
      have hqf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hqP0).1
      have hqPF : parent p₁ ∈ n.primeFactors := (Finset.mem_erase.mp hqf.1).2
      have hq2 : parent p₁ ≠ 2 := (Finset.mem_erase.mp hqf.1).1
      have hq1 : n.factorization (parent p₁) = 1 := hqf.2
      have hp₁P0 : p₁ ∈ P0 n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp₁).1).1
      have hp₂P0 : p₂ ∈ P0 n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp₂).1).1
      have hp₁f := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₁P0).1
      have hp₂f := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₂P0).1
      have hd₁' : parent p₁ ∣ 1 + p₁ ^ n.factorization p₁ := by
        rw [hp₁f.2, pow_one, add_comm]; exact hd₁
      have hd₂' : parent p₁ ∣ 1 + p₂ ^ n.factorization p₂ := by
        rw [hp₂f.2, pow_one, add_comm]; exact hd₂
      exact simple_div_unique ctx.hn hqPF hq2 hq1
        (Finset.mem_erase.mp hp₁f.1).2 (Finset.mem_erase.mp hp₂f.1).2 hne hd₁' hd₂'
    have hchain := chain_prod_bound P L (Finset.filter_subset _ _) hP_ge2 parent hpar_bound hpar_inj
    -- Split L into w + 1 <= M and M < w + 1
    let Lsmall := L.filter (fun w => w + 1 ≤ M)
    let Lbig := L.filter (fun w => M < w + 1)
    have hLsmall_sub : Lsmall ⊆ vleaves.toFinset := by
      intro w hw
      rw [List.mem_toFinset]
      have hwL : w ∈ L := (Finset.mem_filter.mp hw).1
      have hwM : w + 1 ≤ M := (Finset.mem_filter.mp hw).2
      have hwP : w ∈ P := (Finset.mem_filter.mp hwL).1
      have hwP0 : w ∈ P0 n := (Finset.mem_sdiff.mp hwP).1
      have hw_not_ch : w ∉ chosen := fun h => (Finset.mem_sdiff.mp hwP).2 (List.mem_toFinset.mpr h)
      have hw_not_ex : w ∉ excl := fun h => st.hexcl w h hwP
      have hwp := (ctx.hP0_prop w hwP0).1
      have hw49 : 49468 ≤ w := (ctx.hP0_prop w hwP0).2.2.1
      have hw3 : w % 3 = 1 := (ctx.hP0_prop w hwP0).2.2.2
      have hfac := st.leaf_factorization hwP (Finset.mem_filter.mp hwL).2
      have hfeq := hfac.2.2.2.2.2
      have hc0 : (w + 1).factorization Q = 0 := by
        by_contra h
        have hge1 : 1 ≤ (w + 1).factorization Q := by omega
        have hQd : Q ∣ w + 1 := (ctx.hQ_prime.pow_dvd_iff_le_factorization (by omega)).mpr hge1 |>.trans (by simp)
        have hle := Nat.le_of_dvd (by omega) hQd
        omega
      have hb_le1 : (w + 1).factorization U ≤ 1 := by
        by_contra h
        have hge2 : 2 ≤ (w + 1).factorization U := by omega
        have hU2d : U ^ 2 ∣ w + 1 := (ctx.hU_prime.pow_dvd_iff_le_factorization (by omega)).mpr hge2
        have hle := Nat.le_of_dvd (by omega) hU2d
        have hsq : U ^ 2 = U * U := sq U
        omega
      rw [hc0, pow_zero, mul_one] at hfeq
      have hpowU : U ^ ((w + 1).factorization U) % 3 = 1 := by
        rw [Nat.pow_mod, ctx.hU_mod3, one_pow]; decide
      have hk_odd : Odd ((w + 1).factorization 2) := by
        have hmod : 2 ^ ((w + 1).factorization 2) % 3 = 2 := by
          have h1 : (w + 1) % 3 = 2 := by omega
          rw [hfeq, Nat.mul_mod, Nat.mul_mod (2 ^ _), hfac.2.2.2.1, hpowU] at h1
          omega
        exact odd_of_two_pow_mod3 hmod
      obtain ⟨j, hj⟩ := hk_odd
      have h2pow : 2 ^ ((w + 1).factorization 2) = 2 * 4 ^ j := by
        rw [hj, pow_add, pow_one, pow_mul]; norm_num; ring
      rw [h2pow] at hfeq
      set d := ∏ r ∈ avail.toFinset.filter (fun r => r ∣ w + 1), r
      have hd_pos : 1 ≤ d :=
        allSubsets_pos avail hfac.2.1 d hfac.1
      have hw_cand : w ∈ genCands U M avail := by
        dsimp [genCands]
        rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
        have hUpos : 0 < U := by have := ctx.hU_ge; omega
        by_cases hb0 : (w + 1).factorization U = 0
        · left
          rw [hb0, pow_zero, mul_one] at hfeq
          have hd_leM : d ≤ M := by
            have h1 : 1 ≤ 2 * 4 ^ j := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
            have h2 : d ≤ 2 * 4 ^ j * d := Nat.le_mul_of_pos_left d h1
            omega
          have hd_small : d ∈ smallSubsets avail M := by
            rw [smallSubsets_eq_filter avail M hM1 hfac.2.1, List.mem_filter]
            exact ⟨hfac.1, decide_eq_true hd_leM⟩
          have hj25 : j < 25 := by
            by_contra h
            have h1 : 4 ^ 25 ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 * 4 ^ 25 ≤ 2 * 4 ^ j * d := by
              have : 2 * 4 ^ 25 ≤ 2 * 4 ^ j := Nat.mul_le_mul_left 2 h1
              exact this.trans (Nat.le_mul_of_pos_right _ hd_pos)
            omega
          refine ⟨d, hd_small, ?_⟩
          have hmem := mem_genPowersAux 25 d M 0 j (Nat.zero_le j) (by omega)
            (by omega) (by omega)
          have hw_eq : 2 * 4 ^ j * d - 1 = w := by omega
          simpa [hw_eq] using hmem
        · right
          have hb1 : (w + 1).factorization U = 1 := by omega
          rw [hb1, pow_one, mul_assoc] at hfeq
          have hdU_leM : d * U ≤ M := by
            have h1 : 1 ≤ 2 * 4 ^ j := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
            have h2 : d * U ≤ 2 * 4 ^ j * (d * U) := Nat.le_mul_of_pos_left (d * U) h1
            omega
          have hd_le : d ≤ M / U := (Nat.le_div_iff_mul_le hUpos).mpr hdU_leM
          have hd_small : d ∈ smallSubsets avail (M / U) := by
            rw [smallSubsets_eq_filter avail (M / U) ((Nat.le_div_iff_mul_le hUpos).mpr (by omega)) hfac.2.1,
              List.mem_filter]
            exact ⟨hfac.1, decide_eq_true hd_le⟩
          have hj25 : j < 25 := by
            by_contra h
            have h1 : 4 ^ 25 ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 * 4 ^ 25 ≤ 2 * 4 ^ j * (d * U) := by
              have : 2 * 4 ^ 25 ≤ 2 * 4 ^ j := Nat.mul_le_mul_left 2 h1
              exact this.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hd_pos hUpos))
            omega
          refine ⟨d, hd_small, ?_⟩
          have hmem := mem_genPowersAux 25 (d * U) M 0 j (Nat.zero_le j) (by omega)
            (by omega) (by omega)
          have hw_eq : 2 * 4 ^ j * (d * U) - 1 = w := by omega
          simpa [hw_eq] using hmem
      have hcc := hcands w hw_cand
      dsimp [checkCand] at hcc
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcc
      rcases hcc with (((hvl | hex) | hch) | htoo) | hcomp
      · exact hvl
      · exact False.elim (hw_not_ex hex)
      · exact False.elim (hw_not_ch hch)
      · exfalso
        have hdecomp := ctx.decomp
        have hch_sub : chosen.toFinset ⊆ P0 n := fun x hx => st.hch_sub x (List.mem_toFinset.mp hx)
        have hP0_eq : P0 n = chosen.toFinset ∪ P := (Finset.union_sdiff_of_subset hch_sub).symm
        have hP0_disj : Disjoint chosen.toFinset P := disjoint_sdiff_self_right
        have hKC_disj : Disjoint KList.toFinset chosen.toFinset :=
          Finset.disjoint_of_subset_right hch_sub disjoint_sdiff_self_right
        have hP_ge1 : 1 ≤ ∏ p ∈ P.erase w, (((p : ℚ) + 1) / (p : ℚ)) :=
          Finset.one_le_prod fun p hp => by
            have hp0 : (0 : ℚ) < (p : ℚ) := by
              exact_mod_cast (by have := hP_ge2 p (Finset.mem_of_mem_erase hp); omega : 0 < p)
            rw [one_le_div hp0]; linarith
        have hKC_pos : 0 < ∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ)) :=
          Finset.prod_pos fun q hq => by
            have hq1 : 0 < q := by
              rcases Finset.mem_union.mp hq with hK | hC
              · exact (Nat.prime_of_mem_primeFactors (ctx.hK_simple q (List.mem_toFinset.mp hK)).1).pos
              · exact (ctx.hP0_prop q (st.hch_sub q (List.mem_toFinset.mp hC))).1.pos
            exact rat_add_one_div_pos hq1
        have hw_pos : (0 : ℚ) < (w : ℚ) := Nat.cast_pos.mpr hwp.pos
        have hw_fac_pos : (0 : ℚ) < ((w : ℚ) + 1) / (w : ℚ) := rat_add_one_div_pos hwp.pos
        have hprod_lt2 : (∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
            (((w : ℚ) + 1) / (w : ℚ)) < 2 := by
          rw [hdecomp, hP0_eq, Finset.prod_union hP0_disj, ← Finset.mul_prod_erase P _ hwP,
            Finset.prod_union hKC_disj]
          have h1 := ctx.hBase_gt_one
          have h2 : 0 < (∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
              (∏ q ∈ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
              (((w : ℚ) + 1) / (w : ℚ)) := by
            rw [← Finset.prod_union hKC_disj]
            exact mul_pos hKC_pos hw_fac_pos
          have h3 : (∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
              (∏ q ∈ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
              (((w : ℚ) + 1) / (w : ℚ)) ≤
              (∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
              (∏ q ∈ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
              (((w : ℚ) + 1) / (w : ℚ)) *
              (∏ p ∈ P.erase w, (((p : ℚ) + 1) / (p : ℚ))) :=
            le_mul_of_one_le_right h2.le hP_ge1
          have h4 := mul_lt_mul_of_pos_right h1 (lt_of_lt_of_le h2 h3)
          rw [one_mul] at h4
          have h5 : ((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
              (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
                ((((Q ^ n.factorization Q : ℕ) : ℚ) + 1) / ((Q ^ n.factorization Q : ℕ) : ℚ))) *
              ((∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
                (∏ q ∈ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
                (((w : ℚ) + 1) / (w : ℚ)) *
                (∏ p ∈ P.erase w, (((p : ℚ) + 1) / (p : ℚ)))) =
              ((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
              (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
                ((((Q ^ n.factorization Q : ℕ) : ℚ) + 1) / ((Q ^ n.factorization Q : ℕ) : ℚ))) *
              (∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
              ((∏ q ∈ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
                ((((w : ℚ) + 1) / (w : ℚ)) * (∏ p ∈ P.erase w, (((p : ℚ) + 1) / (p : ℚ))))) := by ring
          linarith
        have hDpos : (0 : ℚ) < (D : ℚ) := by dsimp [D]; norm_num
        have h2le : (2 : ℚ) ≤ ((L_prod : ℚ) / (D : ℚ)) * (((w : ℚ) + 1) / (w : ℚ)) := by
          have hQ : (2 : ℚ) * (D : ℚ) * (w : ℚ) ≤ (L_prod : ℚ) * ((w : ℚ) + 1) := by
            exact_mod_cast htoo
          rw [div_mul_div_comm, le_div_iff₀ (mul_pos hDpos hw_pos)]
          linarith
        have hle_prod : ((L_prod : ℚ) / (D : ℚ)) * (((w : ℚ) + 1) / (w : ℚ)) ≤
            (∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
              (((w : ℚ) + 1) / (w : ℚ)) :=
          mul_le_mul_of_nonneg_right st.hL_le hw_fac_pos.le
        linarith
      · exact False.elim (isSmallComposite_not_prime hcomp hwp)
    have hLsmall_le : ∑ w ∈ Lsmall, (2 : ℚ) / ((w : ℚ) + 1) ≤
        ((vleaves.map (fun w => ceilDiv (2 * D) (w + 1))).sum : ℚ) / (D : ℚ) := by
      calc ∑ w ∈ Lsmall, (2 : ℚ) / ((w : ℚ) + 1)
          ≤ ∑ w ∈ vleaves.toFinset, (2 : ℚ) / ((w : ℚ) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hLsmall_sub fun w _ _ => rat_two_div_add_one_nonneg w
        _ ≤ (vleaves.map (fun w : ℕ => (2 : ℚ) / ((w : ℚ) + 1))).sum :=
            sum_toFinset_le vleaves _ fun w _ => rat_two_div_add_one_nonneg w
        _ ≤ ((vleaves.map (fun w => ceilDiv (2 * D) (w + 1))).sum : ℚ) / (D : ℚ) := by
            have h := list_sum_ceilDiv_le vleaves (fun _ => 2) (fun w => w + 1) (fun _ _ => by omega)
            simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h
    have hLbig_le : ∑ w ∈ Lbig, (2 : ℚ) / ((w : ℚ) + 1) ≤
        (tailBoundFP U M avail : ℚ) / (D : ℚ) :=
      tailBoundFP_spec st L (Finset.filter_subset _ _) (fun w hw => (Finset.mem_filter.mp hw).2) hM1 hUleM
    have hL_split : ∑ w ∈ L, (2 : ℚ) / ((w : ℚ) + 1) =
        (∑ w ∈ Lsmall, (2 : ℚ) / ((w : ℚ) + 1)) + ∑ w ∈ Lbig, (2 : ℚ) / ((w : ℚ) + 1) := by
      have h := Finset.sum_filter_add_sum_filter_not L (fun w => w + 1 ≤ M)
        (fun w => (2 : ℚ) / ((w : ℚ) + 1))
      rw [← h]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp [Lbig]
    let s_fp := (vleaves.map (fun w => ceilDiv (2 * D) (w + 1))).sum + tailBoundFP U M avail
    have hDpos : (0 : ℚ) < (D : ℚ) := by dsimp [D]; positivity
    have hL_sum_le : ∑ w ∈ L, (2 : ℚ) / ((w : ℚ) + 1) ≤ (s_fp : ℚ) / (D : ℚ) := by
      rw [hL_split]
      dsimp [s_fp]
      rw [Nat.cast_add, add_div]
      linarith
    have hweier : 1 - ∑ w ∈ L, (2 : ℚ) / ((w : ℚ) + 1) ≤
        ∏ w ∈ L, (1 - (2 : ℚ) / ((w : ℚ) + 1)) := by
      refine weierstrass_prod_one_sub L (fun w => (2 : ℚ) / ((w : ℚ) + 1)) fun w hw => ?_
      have hw2 : 2 ≤ w := hP_ge2 w (Finset.filter_subset _ _ hw)
      have hwQ : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw2
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith)]
      linarith
    have hinv_prod : (∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1))) *
        (∏ w ∈ L, (1 - (2 : ℚ) / ((w : ℚ) + 1))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun w hw => ?_
      have hw2 : 2 ≤ w := hP_ge2 w (Finset.filter_subset _ _ hw)
      have hwQ : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw2
      field_simp [show (w : ℚ) + 1 ≠ 0 by linarith, show (w : ℚ) - 1 ≠ 0 by linarith]
      ring
    have h1ms_pos : (0 : ℚ) < 1 - (s_fp : ℚ) / (D : ℚ) := by
      have hsQ : (s_fp : ℚ) < (D : ℚ) := by exact_mod_cast hs_lt
      rw [sub_pos, div_lt_one hDpos]
      exact hsQ
    have hP_mul_le : (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) * (1 - (s_fp : ℚ) / (D : ℚ)) ≤ 1 := by
      have hL_nn : 0 ≤ ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) :=
        Finset.prod_nonneg fun w hw => by
          have hwQ : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hP_ge2 w (Finset.filter_subset _ _ hw)
          have : (0 : ℚ) < (w : ℚ) - 1 := by linarith
          positivity
      have h1 : 1 - (s_fp : ℚ) / (D : ℚ) ≤ ∏ w ∈ L, (1 - (2 : ℚ) / ((w : ℚ) + 1)) := by linarith
      calc (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) * (1 - (s_fp : ℚ) / (D : ℚ))
          ≤ (∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1))) * (1 - (s_fp : ℚ) / (D : ℚ)) :=
            mul_le_mul_of_nonneg_right hchain h1ms_pos.le
        _ ≤ (∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1))) *
              (∏ w ∈ L, (1 - (2 : ℚ) / ((w : ℚ) + 1))) :=
            mul_le_mul_of_nonneg_left h1 hL_nn
        _ = 1 := hinv_prod
    have hdecomp := ctx.decomp
    have hch_sub : chosen.toFinset ⊆ P0 n := fun x hx => st.hch_sub x (List.mem_toFinset.mp hx)
    have hP0_eq : P0 n = chosen.toFinset ∪ P := (Finset.union_sdiff_of_subset hch_sub).symm
    have hP0_disj : Disjoint chosen.toFinset P := disjoint_sdiff_self_right
    have hKC_disj : Disjoint KList.toFinset chosen.toFinset :=
      Finset.disjoint_of_subset_right hch_sub disjoint_sdiff_self_right
    rw [hP0_eq, Finset.prod_union hP0_disj, ← mul_assoc,
      mul_assoc _ (∏ q ∈ KList.toFinset, _) (∏ q ∈ chosen.toFinset, _),
      ← Finset.prod_union hKC_disj] at hdecomp
    have hBase_nn : 0 ≤ ((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
        (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
         ((((Q ^ n.factorization Q : ℕ) : ℚ) + 1) / ((Q ^ n.factorization Q : ℕ) : ℚ))) := by
      have := ctx.hBase_gt_one; linarith
    have hKC_nn : 0 ≤ ∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ)) :=
      Finset.prod_nonneg fun q _ => rat_add_one_div_nonneg q
    have hP_nn : 0 ≤ ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) :=
      Finset.prod_nonneg fun p _ => rat_add_one_div_nonneg p
    have hUeps_spec : (((D : ℚ) + 1) / (D : ℚ)) * ((U_prod : ℚ) / (D : ℚ)) ≤
        (ceilDiv (U_prod * (D + 1)) D : ℚ) / (D : ℚ) := by
      have h := div_le_ceilDiv (a := U_prod * (D + 1)) (b := D) (by dsimp [D]; decide)
      calc (((D : ℚ) + 1) / (D : ℚ)) * ((U_prod : ℚ) / (D : ℚ))
          = (((U_prod * (D + 1) : ℕ) : ℚ) / (D : ℚ)) / (D : ℚ) := by push_cast; ring
        _ ≤ (ceilDiv (U_prod * (D + 1)) D : ℚ) / (D : ℚ) :=
            div_le_div_of_nonneg_right h hDpos.le
    have h2_le : (2 : ℚ) * (1 - (s_fp : ℚ) / (D : ℚ)) ≤
        (ceilDiv (U_prod * (D + 1)) D : ℚ) / (D : ℚ) := by
      have hD1_nn : 0 ≤ ((D : ℚ) + 1) / (D : ℚ) := rat_add_one_div_nonneg D
      have hU_nn : 0 ≤ (U_prod : ℚ) / (D : ℚ) := rat_div_nat_nonneg U_prod D
      calc (2 : ℚ) * (1 - (s_fp : ℚ) / (D : ℚ))
          = (((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
             (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
              ((((Q ^ n.factorization Q : ℕ) : ℚ) + 1) / ((Q ^ n.factorization Q : ℕ) : ℚ)))) *
            (∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
            ((∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) * (1 - (s_fp : ℚ) / (D : ℚ))) := by
              rw [hdecomp]; ring
        _ ≤ ((((D : ℚ) + 1) / (D : ℚ)) * ((U_prod : ℚ) / (D : ℚ))) * 1 := by
              have hprod_le : (((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
                  (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
                   ((((Q ^ n.factorization Q : ℕ) : ℚ) + 1) / ((Q ^ n.factorization Q : ℕ) : ℚ)))) *
                  (∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) ≤
                  (((D : ℚ) + 1) / (D : ℚ)) * ((U_prod : ℚ) / (D : ℚ)) :=
                mul_le_mul ctx.hBase_le st.hU_ge hKC_nn hD1_nn
              have hnn_rhs : 0 ≤ (((D : ℚ) + 1) / (D : ℚ)) * ((U_prod : ℚ) / (D : ℚ)) :=
                mul_nonneg hD1_nn hU_nn
              exact mul_le_mul hprod_le hP_mul_le (mul_nonneg hP_nn h1ms_pos.le) hnn_rhs
        _ = (((D : ℚ) + 1) / (D : ℚ)) * ((U_prod : ℚ) / (D : ℚ)) := mul_one _
        _ ≤ (ceilDiv (U_prod * (D + 1)) D : ℚ) / (D : ℚ) := hUeps_spec
    have hcontra : (ceilDiv (U_prod * (D + 1)) D : ℚ) < (2 : ℚ) * ((D : ℚ) - (s_fp : ℚ)) := by
      have h1 : (ceilDiv (U_prod * (D + 1)) D : ℚ) < (2 * (D - s_fp) : ℕ) := by
        exact_mod_cast hUeps_lt
      rw [Nat.cast_mul, Nat.cast_sub hs_lt.le] at h1
      simpa only [Nat.cast_ofNat] using h1
    have h2_le' : (2 : ℚ) * ((D : ℚ) - (s_fp : ℚ)) ≤ (ceilDiv (U_prod * (D + 1)) D : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_right h2_le hDpos.le
      have hL : (2 : ℚ) * (1 - (s_fp : ℚ) / (D : ℚ)) * (D : ℚ) = (2 : ℚ) * ((D : ℚ) - (s_fp : ℚ)) := by
        field_simp [hDpos.ne']
      have hR : (ceilDiv (U_prod * (D + 1)) D : ℚ) / (D : ℚ) * (D : ℚ) = (ceilDiv (U_prod * (D + 1)) D : ℚ) := by
        field_simp [hDpos.ne']
      linarith
    linarith
  | branch w consumed noW yesW ihNo ihYes =>
    intro L_prod U_prod chosen avail excl st hchk
    dsimp [checkTree] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hw1, hw3⟩, hw_nch⟩, hw_nav⟩, hcons_dvd⟩, hno⟩, hyes⟩ := hchk
    have hw_not_chosen : w ∉ chosen := by
      intro h; simp [List.contains_eq_mem, h] at hw_nch
    have hw_not_avail : w ∉ avail := by
      intro h; simp [List.contains_eq_mem, h] at hw_nav
    by_cases hwP : w ∈ P0 n \ chosen.toFinset
    · have hwP0 : w ∈ P0 n := (Finset.mem_sdiff.mp hwP).1
      have hw_not_KC : w ∉ KList.toFinset ∪ chosen.toFinset := by
        simp only [Finset.mem_union]
        rintro (hK | hC)
        · exact (Finset.mem_sdiff.mp hwP0).2 hK
        · exact hw_not_chosen (List.mem_toFinset.mp hC)
      have hKC_ins : KList.toFinset ∪ (w :: chosen).toFinset =
          insert w (KList.toFinset ∪ chosen.toFinset) := by
        ext x; simp [Finset.mem_insert]
      have hprod_eq : ∏ q ∈ KList.toFinset ∪ (w :: chosen).toFinset, (((q : ℚ) + 1) / (q : ℚ)) =
          (∏ q ∈ KList.toFinset ∪ chosen.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
            (((w : ℚ) + 1) / (w : ℚ)) := by
        rw [hKC_ins, Finset.prod_insert hw_not_KC, mul_comm]
      have st' : StateOK ctx ((L_prod * (w + 1)) / w) (ceilDiv (U_prod * (w + 1)) w)
          (w :: chosen) (avail.filter (fun r => !consumed.contains r) ++ [w]) excl := by
        refine ⟨List.nodup_cons.mpr ⟨hw_not_chosen, st.hch_nodup⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hwP0
          · exact st.hch_sub p hp'
        · rw [List.nodup_append]
          refine ⟨st.hav_nodup.filter _, List.nodup_singleton w, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb
          rw [List.mem_filter] at ha
          exact hw_not_avail (hab ▸ ha.1)
        · intro r hr
          rw [List.mem_append, List.mem_filter, List.mem_singleton] at hr
          rcases hr with ⟨hrav, _⟩ | hrw
          · have hp := st.hav_prop r hrav
            refine ⟨?_, hp.2⟩
            rw [hKC_ins]
            exact Finset.mem_insert_of_mem hp.1
          · rw [hrw]
            have hp0 := ctx.hP0_prop w hwP0
            have hw1f : n.factorization w = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwP0).1).2
            refine ⟨?_, hp0.1, hp0.2.1, hw1f, hw3⟩
            rw [hKC_ins]
            exact Finset.mem_insert_self w _
        · intro r hr hr_not
          rw [hKC_ins, Finset.mem_insert] at hr
          rcases hr with rfl | hrKC
          · exfalso
            exact hr_not (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
          · by_cases hrav : r ∈ avail
            · have hr_in_cons : r ∈ consumed := by
                by_contra hnc
                apply hr_not
                refine List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hrav, ?_⟩))
                simp [hnc]
              refine ⟨w, ?_, Nat.dvd_of_mod_eq_zero (hcons_dvd r hr_in_cons)⟩
              rw [hKC_ins]
              exact Finset.mem_insert_self w _
            · obtain ⟨c, hcKC, hrc⟩ := st.hcons r hrKC hrav
              refine ⟨c, ?_, hrc⟩
              rw [hKC_ins]
              exact Finset.mem_insert_of_mem hcKC
        · intro e he hmem
          apply st.hexcl e he
          simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert] at hmem ⊢
          exact ⟨hmem.1, fun h => hmem.2 (Or.inr h)⟩
        · rw [hprod_eq]
          exact stepLo_spec (by omega) st.hL_le
        · rw [hprod_eq]
          exact stepHi_spec (by omega) st.hU_ge
      exact ihYes ((L_prod * (w + 1)) / w) (ceilDiv (U_prod * (w + 1)) w)
        (w :: chosen) (avail.filter (fun r => !consumed.contains r) ++ [w]) excl st' hyes
    · have st' : StateOK ctx L_prod U_prod chosen avail (w :: excl) := by
        refine ⟨st.hch_nodup, st.hch_sub, st.hav_nodup, st.hav_prop, st.hcons, ?_, st.hL_le, st.hU_ge⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hwP
        · exact st.hexcl e he'
      exact ihNo L_prod U_prod chosen avail (w :: excl) st' hno

private theorem KList_nodup : KList.Nodup := by decide
private theorem KList_pos : ∀ p ∈ KList, 0 < p := by decide

private theorem KList_prod_bounds :
    (L_K : ℚ) / (D : ℚ) ≤ ∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ)) ∧
    ∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ)) ≤ (U_K : ℚ) / (D : ℚ) := by
  have hD : (D : ℚ) ≠ 0 := by dsimp [D]; positivity
  have hprod_eq : ∏ q ∈ KList.toFinset, (((q : ℚ) + 1) / (q : ℚ)) =
      (KList.map (fun p : ℕ => ((p : ℚ) + 1) / (p : ℚ))).prod := by
    rw [List.prod_toFinset _ KList_nodup]
  rw [hprod_eq]
  constructor
  · simpa [L_K] using foldl_stepLo_spec KList KList_pos D 1 (by simp [div_self hD])
  · simpa [U_K] using foldl_stepHi_spec KList KList_pos D 1 (by simp [div_self hD])

private theorem base_factor_bound {a eU eQ U : ℕ} (ha : 64 ≤ a) (heU : 8 ≤ eU) (heQ : 8 ≤ eQ)
    (hU : 137089 ≤ U) :
    ((((2 ^ a : ℕ) : ℚ) + 1) / ((2 ^ a : ℕ) : ℚ)) *
    (((((U ^ eU : ℕ) : ℚ) + 1) / ((U ^ eU : ℕ) : ℚ)) *
     ((((Q ^ eQ : ℕ) : ℚ) + 1) / ((Q ^ eQ : ℕ) : ℚ))) ≤
    ((D : ℚ) + 1) / (D : ℚ) := by
  have h2pow : (2 : ℚ) ^ 64 ≤ ((2 ^ a : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hUpow : (137089 : ℚ) ^ 8 ≤ ((U ^ eU : ℕ) : ℚ) := by
    have h1 : 137089 ^ 8 ≤ U ^ 8 := Nat.pow_le_pow_left hU 8
    have h2 : U ^ 8 ≤ U ^ eU := Nat.pow_le_pow_right (by omega) heU
    exact_mod_cast h1.trans h2
  have hQpos : 0 < Q := by dsimp [Q]; decide
  have hQpow : (Q : ℚ) ^ 8 ≤ ((Q ^ eQ : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right hQpos heQ
  have h1 : (((2 ^ a : ℕ) : ℚ) + 1) / ((2 ^ a : ℕ) : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    have hpos : (0 : ℚ) < ((2 ^ a : ℕ) : ℚ) := by positivity
    rw [add_div, div_self hpos.ne']
    gcongr
  have h2 : (((U ^ eU : ℕ) : ℚ) + 1) / ((U ^ eU : ℕ) : ℚ) ≤ 1 + 1 / (137089 : ℚ) ^ 8 := by
    have hpos : (0 : ℚ) < ((U ^ eU : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_pos (n := eU) (by omega : 0 < U)
    rw [add_div, div_self hpos.ne']
    gcongr
  have h3 : (((Q ^ eQ : ℕ) : ℚ) + 1) / ((Q ^ eQ : ℕ) : ℚ) ≤ 1 + 1 / (Q : ℚ) ^ 8 := by
    have hpos : (0 : ℚ) < ((Q ^ eQ : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_pos (n := eQ) hQpos
    have hQ8pos : (0 : ℚ) < (Q : ℚ) ^ 8 := by
      exact_mod_cast Nat.pow_pos (n := 8) hQpos
    rw [add_div, div_self hpos.ne']
    gcongr
  have hprod : ((((2 ^ a : ℕ) : ℚ) + 1) / ((2 ^ a : ℕ) : ℚ)) *
      (((((U ^ eU : ℕ) : ℚ) + 1) / ((U ^ eU : ℕ) : ℚ)) *
       ((((Q ^ eQ : ℕ) : ℚ) + 1) / ((Q ^ eQ : ℕ) : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * ((1 + 1 / (137089 : ℚ) ^ 8) * (1 + 1 / (Q : ℚ) ^ 8)) := by
    have hnn1 : 0 ≤ (((2 ^ a : ℕ) : ℚ) + 1) / ((2 ^ a : ℕ) : ℚ) := by positivity
    have hnn2 : 0 ≤ (((U ^ eU : ℕ) : ℚ) + 1) / ((U ^ eU : ℕ) : ℚ) := by positivity
    have hnn3 : 0 ≤ (((Q ^ eQ : ℕ) : ℚ) + 1) / ((Q ^ eQ : ℕ) : ℚ) := by positivity
    gcongr
  have hnum : (1 + 1 / (2 : ℚ) ^ 64) * ((1 + 1 / (137089 : ℚ) ^ 8) * (1 + 1 / (Q : ℚ) ^ 8)) ≤
      ((D : ℚ) + 1) / (D : ℚ) := by
    dsimp [D, Q]
    norm_num
  exact hprod.trans hnum

private theorem two_dvd_of_padic_pos {n : ℕ} (hn0 : n ≠ 0) (ha : 0 < padicValNat 2 n) :
    2 ∈ n.primeFactors ∧ n.factorization 2 = padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩, hfeq⟩

private theorem dvd_274177_of_mod128 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2mem : 2 ∈ n.primeFactors) (hmod : n.factorization 2 % 128 = 64) :
    274177 ∣ n := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n.factorization 2 = 64 * (2 * k + 1) :=
    ⟨n.factorization 2 / 128, by omega⟩
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hpow : 2 ^ 64 + 1 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [hk, pow_mul]
    have h := hodd.add_dvd_pow_add_pow ((2 ^ 64 : ℕ) : ℤ) (1 : ℤ)
    simp only [one_pow] at h
    exact_mod_cast h
  have h274 : 274177 ∣ 2 ^ 64 + 1 := by decide
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h2a_dvd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hprod, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hcop : Nat.Coprime 274177 2 := by decide
  exact hcop.dvd_of_dvd_mul_left ((h274.trans hpow).trans h2a_dvd)

end OMA.Proof_H1_F6Pair

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn _ S hS _ _ _ h3 h5 h7 h19 _ _ _ h31 h223 h607 h3967 _ _ hge _ h7933 h19423
    hgap hmod128 hQ8 hU8_or _ _ hScard _ _
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha64 : 64 ≤ padicValNat 2 n := by clear * - hmod128; omega
  obtain ⟨h2mem, h2eq⟩ := OMA.Proof_H1_F6Pair.two_dvd_of_padic_pos hn0 (by clear * - ha64; omega)
  have hQprime : Nat.Prime OMA.Proof_H1_F6Pair.Q :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.prime_67280421310721
  have hQ2 : OMA.Proof_H1_F6Pair.Q ^ 2 ∣ n :=
    (Nat.pow_dvd_pow _ (by decide : 2 ≤ 8)).trans hQ8
  have hQS : OMA.Proof_H1_F6Pair.Q ∈ S :=
    (hS _).mpr ⟨hQprime, by dsimp [OMA.Proof_H1_F6Pair.Q]; decide, hQ2⟩
  have hQmem : OMA.Proof_H1_F6Pair.Q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hQprime, (dvd_pow_self _ (by decide : 8 ≠ 0)).trans hQ8, hn0⟩
  have hQe : 8 ≤ n.factorization OMA.Proof_H1_F6Pair.Q :=
    (hQprime.pow_dvd_iff_le_factorization hn0).mp hQ8
  have hK_simple : ∀ q ∈ OMA.Proof_H1_F6Pair.KList, q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1 := by
    intro q hq
    have hq_prime : q.Prime := OMA.Proof_H1_F6Pair.KList_prime q hq
    have hq_prop : q ≠ 2 ∧ q < 25000 ∧ q ∣ n := by
      simp only [OMA.Proof_H1_F6Pair.KList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide, h3⟩
      · exact ⟨by decide, by decide, h5⟩
      · exact ⟨by decide, by decide, h7⟩
      · exact ⟨by decide, by decide, h19⟩
      · exact ⟨by decide, by decide, h31⟩
      · exact ⟨by decide, by decide, h223⟩
      · exact ⟨by decide, by decide, h607⟩
      · exact ⟨by decide, by decide, h3967⟩
      · exact ⟨by decide, by decide, h7933⟩
      · exact ⟨by decide, by decide, h19423⟩
    have hqPF : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_prop.2.2, hn0⟩
    have hq_notS : q ∉ S := fun hqS => by have h1 := hge q hqS; clear * - h1 hq_prop; omega
    have hq_nsq : ¬ q ^ 2 ∣ n := fun hsq => hq_notS ((hS q).mpr ⟨hq_prime, hq_prop.1, hsq⟩)
    have hpos : 1 ≤ n.factorization q := hq_prime.factorization_pos_of_dvd hn0 hq_prop.2.2
    have hle1 : n.factorization q ≤ 1 := by
      by_contra hgt
      exact hq_nsq ((hq_prime.pow_dvd_iff_le_factorization hn0).mpr (by clear * - hgt; omega))
    exact ⟨hqPF, hq_prop.1, by clear * - hpos hle1; omega⟩
  have hP0_prop : ∀ p ∈ OMA.Proof_H1_F6Pair.P0 n, p.Prime ∧ p ≠ 2 ∧ 49468 ≤ p ∧ p % 3 = 1 := by
    intro p hp
    obtain ⟨hpf, hpK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hper, hp1⟩ := Finset.mem_filter.mp hpf
    obtain ⟨hp2, hpPF⟩ := Finset.mem_erase.mp hper
    obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpPF
    have hp_nsq : ¬ p ^ 2 ∣ n := by
      intro hsq
      have hge2 := (hpp.pow_dvd_iff_le_factorization hn0).mp hsq
      clear * - hp1 hge2; omega
    have hp49 : 49468 ≤ p := by
      by_contra hlt
      have hcases := hgap p hpp hpdvd hp_nsq (by clear * - hlt; omega)
      simp only [List.mem_toFinset, OMA.Proof_H1_F6Pair.KList, List.mem_cons,
        List.not_mem_nil, or_false] at hpK
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp2 rfl
      · exact hpK (Or.inl rfl)
      · exact hpK (Or.inr (Or.inl rfl))
      · exact hpK (Or.inr (Or.inr (Or.inl rfl)))
      · exact hpK (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hpK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact hpK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact hpK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact hpK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact hpK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact hpK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
    have h3s := hK_simple 3 (by decide)
    have h5s := hK_simple 5 (by decide)
    have hp_ne5 : p ≠ 5 := by clear * - hp49; omega
    have h3_not_p1 : ¬ 3 ∣ 1 + p ^ n.factorization p :=
      OMA.Proof_H1_F6Pair.simple_div_unique hn h3s.1 h3s.2.1 h3s.2.2 h5s.1 hpPF hp_ne5.symm
        (by rw [h5s.2.2]; decide)
    rw [hp1, pow_one] at h3_not_p1
    have hp_not3 : ¬ 3 ∣ p := fun h => by
      rcases hpp.eq_one_or_self_of_dvd 3 h with h1 | h2
      · clear * - h1; omega
      · clear * - h2 hp49; omega
    have hp3 : p % 3 = 1 := by
      have h1 : (1 + p) % 3 ≠ 0 := fun h => h3_not_p1 (Nat.dvd_of_mod_eq_zero h)
      have h2 : p % 3 ≠ 0 := fun h => hp_not3 (Nat.dvd_of_mod_eq_zero h)
      clear * - h1 h2; omega
    exact ⟨hpp, hp2, hp49, hp3⟩
  have hK_cons : ∀ r ∈ OMA.Proof_H1_F6Pair.KList.toFinset, r ∉ ([223, 7933, 19423] : List ℕ) →
      ∃ c ∈ OMA.Proof_H1_F6Pair.KList.toFinset, r ∣ c + 1 := by
    intro r hr hnot
    simp only [List.mem_toFinset, OMA.Proof_H1_F6Pair.KList, List.mem_cons,
      List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨19, by decide, by decide⟩
    · exact ⟨223, by decide, by decide⟩
    · exact ⟨607, by decide, by decide⟩
    · exact ⟨3967, by decide, by decide⟩
    · exfalso; exact hnot (by decide)
    · exact ⟨19423, by decide, by decide⟩
    · exact ⟨7933, by decide, by decide⟩
    · exfalso; exact hnot (by decide)
    · exfalso; exact hnot (by decide)
  have build_ctx : ∀ U : ℕ, U.Prime → 137089 ≤ U → U % 3 = 1 → U ≠ OMA.Proof_H1_F6Pair.Q →
      U ^ 8 ∣ n → OMA.Proof_H1_F6Pair.Context n U := by
    intro U hUp hUge hU3 hUQ hU8
    have hU2 : U ^ 2 ∣ n := (Nat.pow_dvd_pow _ (by decide : 2 ≤ 8)).trans hU8
    have hUS : U ∈ S := (hS U).mpr ⟨hUp, by clear * - hUge; omega, hU2⟩
    have hUmem : U ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hUp, (dvd_pow_self U (by decide : 8 ≠ 0)).trans hU8, hn0⟩
    have hUe : 8 ≤ n.factorization U := (hUp.pow_dvd_iff_le_factorization hn0).mp hU8
    have hS_pair : S = {U, OMA.Proof_H1_F6Pair.Q} := by
      have hsub : ({U, OMA.Proof_H1_F6Pair.Q} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hUS
        · exact hQS
      have hc2 : ({U, OMA.Proof_H1_F6Pair.Q} : Finset ℕ).card = 2 := Finset.card_pair hUQ
      exact (Finset.eq_of_subset_of_card_le hsub (by clear * - hScard hc2; omega)).symm
    have hS_eq : ∀ p, p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
        p = U ∨ p = OMA.Proof_H1_F6Pair.Q := by
      intro p hpPF hp2 hpne1
      obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpPF
      have hpos : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn0 hpdvd
      have hpS : p ∈ S := (hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr (by clear * - hpos hpne1; omega)⟩
      rw [hS_pair] at hpS
      simpa using hpS
    have hBase_le := OMA.Proof_H1_F6Pair.base_factor_bound (a := n.factorization 2)
      (eU := n.factorization U) (eQ := n.factorization OMA.Proof_H1_F6Pair.Q) (U := U)
      (by clear * - h2eq ha64; omega) hUe hQe hUge
    have hBase_gt1 : 1 <
        ((((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
        (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
         ((((OMA.Proof_H1_F6Pair.Q ^ n.factorization OMA.Proof_H1_F6Pair.Q : ℕ) : ℚ) + 1) /
          ((OMA.Proof_H1_F6Pair.Q ^ n.factorization OMA.Proof_H1_F6Pair.Q : ℕ) : ℚ))) := by
      have h1 : 1 < (((2 ^ n.factorization 2 : ℕ) : ℚ) + 1) / ((2 ^ n.factorization 2 : ℕ) : ℚ) := by
        have hpos : (0 : ℚ) < ((2 ^ n.factorization 2 : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (Nat.pow_pos (by decide))
        rw [one_lt_div hpos]; linarith
      have h2 : 1 ≤ (((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ) := by
        have hpos : (0 : ℚ) < ((U ^ n.factorization U : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (Nat.pow_pos hUp.pos)
        rw [one_le_div hpos]; linarith
      have h3 : 1 ≤ (((OMA.Proof_H1_F6Pair.Q ^ n.factorization OMA.Proof_H1_F6Pair.Q : ℕ) : ℚ) + 1) /
          ((OMA.Proof_H1_F6Pair.Q ^ n.factorization OMA.Proof_H1_F6Pair.Q : ℕ) : ℚ) := by
        have hpos : (0 : ℚ) < ((OMA.Proof_H1_F6Pair.Q ^ n.factorization OMA.Proof_H1_F6Pair.Q : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (Nat.pow_pos hQprime.pos)
        rw [one_le_div hpos]; linarith
      have h23 : 1 ≤ (((((U ^ n.factorization U : ℕ) : ℚ) + 1) / ((U ^ n.factorization U : ℕ) : ℚ)) *
          ((((OMA.Proof_H1_F6Pair.Q ^ n.factorization OMA.Proof_H1_F6Pair.Q : ℕ) : ℚ) + 1) /
            ((OMA.Proof_H1_F6Pair.Q ^ n.factorization OMA.Proof_H1_F6Pair.Q : ℕ) : ℚ))) :=
        one_le_mul_of_one_le_of_one_le h2 h3
      exact lt_of_lt_of_le h1 (le_mul_of_one_le_right (by linarith) h23)
    exact ⟨hn, hUp, hUge, hU3, hUQ, hQprime, h2mem, hS_eq, hUmem, hQmem, hUe, hQe,
      hK_simple, hP0_prop, hBase_le, hBase_gt1⟩
  rcases hU8_or with h274_8 | h137_8
  · let ctx := build_ctx 274177 OMA.Proof_H1_F6Pair.prime_274177 (by decide) (by decide)
      (by dsimp [OMA.Proof_H1_F6Pair.Q]; decide) h274_8
    have st : OMA.Proof_H1_F6Pair.StateOK ctx OMA.Proof_H1_F6Pair.L_K OMA.Proof_H1_F6Pair.U_K
        [] [223, 7933, 19423] [] := by
      refine ⟨by decide, by simp, by decide, ?_, ?_, by simp, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · have hs := hK_simple 223 (by decide)
          exact ⟨by simp [OMA.Proof_H1_F6Pair.KList], OMA.Proof_H1_F6Pair.KList_prime 223 (by decide), hs.2.1, hs.2.2, by decide⟩
        · have hs := hK_simple 7933 (by decide)
          exact ⟨by simp [OMA.Proof_H1_F6Pair.KList], OMA.Proof_H1_F6Pair.KList_prime 7933 (by decide), hs.2.1, hs.2.2, by decide⟩
        · have hs := hK_simple 19423 (by decide)
          exact ⟨by simp [OMA.Proof_H1_F6Pair.KList], OMA.Proof_H1_F6Pair.KList_prime 19423 (by decide), hs.2.1, hs.2.2, by decide⟩
      · intro r hr hnot
        simp only [List.toFinset_nil, Finset.union_empty] at hr ⊢
        exact hK_cons r hr hnot
      · simpa using OMA.Proof_H1_F6Pair.KList_prod_bounds.1
      · simpa using OMA.Proof_H1_F6Pair.KList_prod_bounds.2
    exact OMA.Proof_H1_F6Pair.tree_unsat ctx OMA.Proof_H1_F6Pair.tree274177 _ _ _ _ _ st
      OMA.Proof_H1_F6Pair.check_274177
  · let ctx := build_ctx 137089 OMA.Proof_H1_F6Pair.prime_137089 (by decide) (by decide)
      (by dsimp [OMA.Proof_H1_F6Pair.Q]; decide) h137_8
    have h274_dvd : 274177 ∣ n :=
      OMA.Proof_H1_F6Pair.dvd_274177_of_mod128 hn h2mem (by clear * - h2eq hmod128; omega)
    have h274_PF : 274177 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨OMA.Proof_H1_F6Pair.prime_274177, h274_dvd, hn0⟩
    have h274_1 : n.factorization 274177 = 1 := by
      by_contra hne1
      rcases ctx.hS_eq 274177 h274_PF (by decide) hne1 with h1 | h2
      · clear * - h1; omega
      · dsimp [OMA.Proof_H1_F6Pair.Q] at h2; clear * - h2; omega
    have h274_P0 : 274177 ∈ OMA.Proof_H1_F6Pair.P0 n := by
      simp only [OMA.Proof_H1_F6Pair.P0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase,
        List.mem_toFinset, OMA.Proof_H1_F6Pair.KList, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨⟨⟨by decide, h274_PF⟩, h274_1⟩, by decide⟩
    have h274_notK : 274177 ∉ OMA.Proof_H1_F6Pair.KList.toFinset := by decide
    have hprod_274 : ∏ q ∈ OMA.Proof_H1_F6Pair.KList.toFinset ∪ ([274177] : List ℕ).toFinset,
        (((q : ℚ) + 1) / (q : ℚ)) =
        (∏ q ∈ OMA.Proof_H1_F6Pair.KList.toFinset, (((q : ℚ) + 1) / (q : ℚ))) *
        (((274177 : ℚ) + 1) / (274177 : ℚ)) := by
      have hu : OMA.Proof_H1_F6Pair.KList.toFinset ∪ ([274177] : List ℕ).toFinset =
          insert 274177 OMA.Proof_H1_F6Pair.KList.toFinset := by
        ext x; simp [Finset.mem_insert]
      rw [hu, Finset.prod_insert h274_notK, mul_comm]
      norm_num
    have st : OMA.Proof_H1_F6Pair.StateOK ctx
        (OMA.Proof_H1_F6Pair.stepLo OMA.Proof_H1_F6Pair.L_K 274177)
        (OMA.Proof_H1_F6Pair.stepHi OMA.Proof_H1_F6Pair.U_K 274177)
        [274177] [223, 7933, 19423, 274177] [] := by
      refine ⟨by decide, ?_, by decide, ?_, ?_, by simp, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        exact hp ▸ h274_P0
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · have hs := hK_simple 223 (by decide)
          exact ⟨by simp [OMA.Proof_H1_F6Pair.KList], OMA.Proof_H1_F6Pair.KList_prime 223 (by decide), hs.2.1, hs.2.2, by decide⟩
        · have hs := hK_simple 7933 (by decide)
          exact ⟨by simp [OMA.Proof_H1_F6Pair.KList], OMA.Proof_H1_F6Pair.KList_prime 7933 (by decide), hs.2.1, hs.2.2, by decide⟩
        · have hs := hK_simple 19423 (by decide)
          exact ⟨by simp [OMA.Proof_H1_F6Pair.KList], OMA.Proof_H1_F6Pair.KList_prime 19423 (by decide), hs.2.1, hs.2.2, by decide⟩
        · exact ⟨by simp, OMA.Proof_H1_F6Pair.prime_274177, by decide, h274_1, by decide⟩
      · intro r hr hnot
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_singleton] at hr
        rcases hr with hK | rfl
        · obtain ⟨c, hcK, hrc⟩ := hK_cons r (List.mem_toFinset.mpr hK) (fun h => hnot (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))))
          exact ⟨c, Finset.mem_union_left _ hcK, hrc⟩
        · exfalso; exact hnot (by decide)
      · rw [hprod_274]
        exact OMA.Proof_H1_F6Pair.stepLo_spec (by decide) OMA.Proof_H1_F6Pair.KList_prod_bounds.1
      · rw [hprod_274]
        exact OMA.Proof_H1_F6Pair.stepHi_spec (by decide) OMA.Proof_H1_F6Pair.KList_prod_bounds.2
    exact OMA.Proof_H1_F6Pair.tree_unsat ctx OMA.Proof_H1_F6Pair.tree137089 _ _ _ _ _ st
      OMA.Proof_H1_F6Pair.check_137089
