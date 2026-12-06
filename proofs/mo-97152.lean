import OMAStatements.S_mo_97152
import Mathlib.Tactic

/-!
# Proof for MathOverflow 97152: Undecidability of positivity testing on `[0, 1]`

Proves `OMA.S_mo_97152.main` by diagonalizing against `Nat.Partrec.Code.evaln`:
assuming a `tester : Code` decides `∀ x ∈ [0, 1], 0 < f x` for every `Code` representing a
continuous function `f`, we build a computable family `progCode.curry e` representing the
constant function `1 / (t₀ + 2)` if `(ofNat Code e)` halts on `e` at least step `t₀` and `0`
otherwise, and refute `tester` on the diagonal code returning `0` iff `tester` returns `0`.
-/

namespace OMA.P_mo_97152

open Nat.Partrec (Code)
open OMA.S_mo_97152

lemma rationalValue_zero : rationalValue (Nat.pair (Encodable.encode (0 : ℤ)) 0) = 0 := by
  unfold rationalValue
  rw [Nat.unpair_pair, Denumerable.ofNat_encode]
  norm_num

lemma rationalValue_unit (t : ℕ) :
    rationalValue (Nat.pair (Encodable.encode (1 : ℤ)) (t + 1)) = 1 / ((t : ℝ) + 2) := by
  unfold rationalValue
  rw [Nat.unpair_pair, Denumerable.ofNat_encode]
  norm_num
  ring

def firstStepCode (e : ℕ) (k : ℕ) : ℕ :=
  Nat.rec (if (Code.evaln 0 (Denumerable.ofNat Code e) e).isSome then 1 else 0)
    (fun m ih =>
      if ih ≠ 0 then ih
      else if (Code.evaln (m + 1) (Denumerable.ofNat Code e) e).isSome then m + 2 else 0)
    k

lemma firstStepCode_zero (e : ℕ) :
    firstStepCode e 0 = if (Code.evaln 0 (Denumerable.ofNat Code e) e).isSome then 1 else 0 := rfl

lemma firstStepCode_succ (e k : ℕ) :
    firstStepCode e (k + 1) =
      if firstStepCode e k ≠ 0 then firstStepCode e k
      else if (Code.evaln (k + 1) (Denumerable.ofNat Code e) e).isSome then k + 2 else 0 := rfl

lemma firstStepCode_eq_zero_iff (e : ℕ) :
    ∀ k : ℕ, firstStepCode e k = 0 ↔
      ∀ t ≤ k, ¬ (Code.evaln t (Denumerable.ofNat Code e) e).isSome
  | 0 => by
      rw [firstStepCode_zero]
      simp only [Nat.le_zero, forall_eq]
      split_ifs with h <;> simp [h]
  | k + 1 => by
      rw [firstStepCode_succ]
      by_cases h0 : firstStepCode e k = 0
      · rw [if_neg (by simp [h0])]
        have ih := (firstStepCode_eq_zero_iff e k).mp h0
        split_ifs with hk
        · simp only [false_iff, not_forall, not_not]
          exact ⟨k + 1, le_rfl, hk⟩
        · simp only [true_iff]
          intro t ht
          rcases Nat.le_succ_iff.mp ht with htk | rfl
          · exact ih t htk
          · exact hk
      · rw [if_pos h0]
        simp only [h0, false_iff, not_forall, not_not]
        have : ¬ ∀ t ≤ k, ¬ (Code.evaln t (Denumerable.ofNat Code e) e).isSome := by
          intro hall
          exact h0 ((firstStepCode_eq_zero_iff e k).mpr hall)
        push Not at this
        obtain ⟨t, htk, ht⟩ := this
        exact ⟨t, Nat.le_succ_of_le htk, ht⟩

lemma firstStepCode_eq_succ (e : ℕ) :
    ∀ k t : ℕ, firstStepCode e k = t + 1 →
      t ≤ k ∧ (Code.evaln t (Denumerable.ofNat Code e) e).isSome ∧
        ∀ s < t, ¬ (Code.evaln s (Denumerable.ofNat Code e) e).isSome
  | 0, t, h => by
      rw [firstStepCode_zero] at h
      split_ifs at h with h0
      have ht : t = 0 := by omega
      subst ht
      exact ⟨le_rfl, h0, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | k + 1, t, h => by
      rw [firstStepCode_succ] at h
      by_cases h0 : firstStepCode e k = 0
      · rw [if_neg (by simp [h0])] at h
        split_ifs at h with hk
        have ht : t = k + 1 := by omega
        subst ht
        have ih := (firstStepCode_eq_zero_iff e k).mp h0
        exact ⟨le_rfl, hk, fun s hs => ih s (Nat.lt_succ_iff.mp hs)⟩
      · rw [if_pos h0] at h
        obtain ⟨htk, ht1, ht2⟩ := firstStepCode_eq_succ e k t h
        exact ⟨Nat.le_succ_of_le htk, ht1, ht2⟩

lemma firstStepCode_of_lt {e : ℕ} (h : ∃ t, (Code.evaln t (Denumerable.ofNat Code e) e).isSome)
    {k : ℕ} (hk : k < Nat.find h) : firstStepCode e k = 0 := by
  rw [firstStepCode_eq_zero_iff]
  intro t htk
  exact Nat.find_min h (lt_of_le_of_lt htk hk)

lemma firstStepCode_of_le {e : ℕ} (h : ∃ t, (Code.evaln t (Denumerable.ofNat Code e) e).isSome)
    {k : ℕ} (hk : Nat.find h ≤ k) : firstStepCode e k = Nat.find h + 1 := by
  have hne : firstStepCode e k ≠ 0 := by
    intro hz
    have := (firstStepCode_eq_zero_iff e k).mp hz (Nat.find h) hk
    exact this (Nat.find_spec h)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hne
  obtain ⟨_, ht1, ht2⟩ := firstStepCode_eq_succ e k t ht
  have hle1 : Nat.find h ≤ t := Nat.find_min' h ht1
  have hle2 : t ≤ Nat.find h := by
    by_contra hlt
    exact ht2 (Nat.find h) (lt_of_not_ge hlt) (Nat.find_spec h)
  have heq : t = Nat.find h := le_antisymm hle2 hle1
  rw [ht, heq]

def progFn (n : ℕ) : ℕ :=
  let e := n.unpair.1
  let k := n.unpair.2.unpair.2
  let s := firstStepCode e k
  if s = 0 then Nat.pair (Encodable.encode (0 : ℤ)) 0 else Nat.pair (Encodable.encode (1 : ℤ)) s

lemma primrec_ofNat_code : Primrec (Denumerable.ofNat Code) :=
  Primrec.nat_iff.mpr (by
    change Nat.Primrec fun n => Encodable.encode (Denumerable.ofNat Code n)
    simp only [Denumerable.encode_ofNat]
    exact Nat.Primrec.id)

lemma primrec₂_firstStepCode : Primrec₂ firstStepCode := by
  have heval : Primrec (fun p : ℕ × ℕ =>
      (Code.evaln p.2 (Denumerable.ofNat Code p.1) p.1).isSome) := by
    have h1 : Primrec (fun p : ℕ × ℕ =>
        Code.evaln p.2 (Denumerable.ofNat Code p.1) p.1) :=
      Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.snd (primrec_ofNat_code.comp Primrec.fst)) Primrec.fst)
    exact Primrec.option_isSome.comp h1
  have hbase : Primrec (fun e : ℕ =>
      if (Code.evaln 0 (Denumerable.ofNat Code e) e).isSome then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp (heval.comp (Primrec.pair Primrec.id (Primrec.const 0)))
        (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  have hstep : Primrec₂ (fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
      if p.2 ≠ 0 then p.2
      else if (Code.evaln (p.1 + 1) (Denumerable.ofNat Code a.1) a.1).isSome
        then p.1 + 2 else 0) := by
    have hneq : PrimrecPred (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2 ≠ 0) :=
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)).not
    have his : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        (Code.evaln (q.2.1 + 1) (Denumerable.ofNat Code q.1.1) q.1.1).isSome) :=
      heval.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
    exact Primrec.ite hneq
      (Primrec.snd.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp his (Primrec.const true))
        (Primrec.succ.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const 0))
  exact Primrec.nat_rec' Primrec.snd (hbase.comp Primrec.fst) hstep

lemma primrec_progFn : Primrec progFn := by
  have hs : Primrec (fun n : ℕ =>
      firstStepCode n.unpair.1 n.unpair.2.unpair.2) :=
    primrec₂_firstStepCode.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  exact Primrec.ite (Primrec.eq.comp hs (Primrec.const 0))
    (Primrec.const (Nat.pair (Encodable.encode (0 : ℤ)) 0))
    (Primrec.encode.comp (Primrec.pair (Primrec.const (Encodable.encode (1 : ℤ))) hs))

open Classical in
noncomputable def targetFn (e : ℕ) : ℝ → ℝ :=
  if h : ∃ t, (Code.evaln t (Denumerable.ofNat Code e) e).isSome then
    fun _ => 1 / ((Nat.find h : ℝ) + 2)
  else fun _ => 0

lemma targetFn_continuousOn (e : ℕ) : ContinuousOn (targetFn e) (Set.Icc 0 1) := by
  unfold targetFn
  split_ifs <;> exact continuousOn_const

lemma represents_prog (progCode : Code) (hprog : progCode.eval = fun n => Part.some (progFn n))
    (e : ℕ) : Represents (progCode.curry e) (targetFn e) := by
  intro x k _
  rw [Code.eval_curry, hprog]
  refine ⟨progFn (Nat.pair e (Nat.pair (Encodable.encode x) k)), Part.mem_some _, ?_⟩
  simp only [progFn, Nat.unpair_pair]
  by_cases h : ∃ t, (Code.evaln t (Denumerable.ofNat Code e) e).isSome
  · have hfn : targetFn e x = 1 / ((Nat.find h : ℝ) + 2) := by
      unfold targetFn
      rw [dif_pos h]
    rw [hfn]
    by_cases hk : Nat.find h ≤ k
    · rw [firstStepCode_of_le h hk]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [rationalValue_unit (Nat.find h), sub_self, abs_zero]
      positivity
    · have hk' : k < Nat.find h := lt_of_not_ge hk
      rw [firstStepCode_of_lt h hk']
      simp only [↓reduceIte, rationalValue_zero, zero_sub, abs_neg]
      have hpos : (0 : ℝ) < (Nat.find h : ℝ) + 2 := by positivity
      rw [abs_of_pos (one_div_pos.mpr hpos)]
      have hle : (k : ℝ) + 1 ≤ (Nat.find h : ℝ) + 2 := by
        have : (k : ℝ) + 1 ≤ (Nat.find h : ℝ) := by exact_mod_cast hk'
        linarith
      exact one_div_le_one_div_of_le (by positivity) hle
  · have hfn : targetFn e x = 0 := by
      unfold targetFn
      rw [dif_neg h]
    have hzero : firstStepCode e k = 0 := by
      rw [firstStepCode_eq_zero_iff]
      intro t _ ht
      exact h ⟨t, ht⟩
    rw [hfn, hzero]
    simp only [↓reduceIte, rationalValue_zero, sub_zero, abs_zero]
    positivity

end OMA.P_mo_97152

/-- Refutes the existence of a computable positivity tester on `[0, 1]` (`OMA.S_mo_97152.main`). -/
theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  rintro ⟨tester, htester⟩
  obtain ⟨progCode, hprog0⟩ := Nat.Partrec.Code.exists_code.mp
    (OMA.P_mo_97152.primrec_progFn.to_comp.partrec)
  have hprog : progCode.eval = fun n => Part.some (OMA.P_mo_97152.progFn n) := by
    funext n
    rw [hprog0]
    simp
  let diagFn : ℕ →. ℕ := fun e =>
    (tester.eval (Encodable.encode (progCode.curry e))).bind fun r =>
      if r = 0 then Part.some 0 else Part.none
  have hdiag_partrec : Nat.Partrec diagFn := by
    have h1 : Computable (fun e : ℕ => Encodable.encode (progCode.curry e)) := by
      have : Primrec (fun e : ℕ => Encodable.encode (progCode.curry e)) :=
        Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const progCode) Primrec.id)
      exact this.to_comp
    have h2 : Partrec (fun e : ℕ => tester.eval (Encodable.encode (progCode.curry e))) :=
      Nat.Partrec.Code.eval_part.comp (Computable.const tester) h1
    have h3 : Partrec₂ (fun (_ : ℕ) (r : ℕ) => if r = 0 then Part.some 0 else Part.none) := by
      have hcond : Computable (fun q : ℕ × ℕ => decide (q.2 = 0)) :=
        (PrimrecPred.decide (Primrec.eq.comp Primrec.snd (Primrec.const 0))).to_comp
      have hnone : Partrec (fun _ : ℕ => (Part.none : Part ℕ)) :=
        Partrec.nat_iff.mpr (by simpa using Nat.Partrec.none)
      exact (Partrec.cond hcond (Computable.const (0 : ℕ)).partrec
        (hnone.comp Computable.fst)).of_eq (fun q => by simp [Bool.cond_decide])
    have hdiag : Partrec diagFn := h2.bind h3
    rw [← Partrec.nat_iff]
    exact hdiag
  obtain ⟨d, hd⟩ := Nat.Partrec.Code.exists_code.mp hdiag_partrec
  let e := Encodable.encode d
  have hde : Denumerable.ofNat Nat.Partrec.Code e = d := Denumerable.ofNat_encode d
  have hcase := htester (progCode.curry e) (OMA.P_mo_97152.targetFn e)
    (OMA.P_mo_97152.targetFn_continuousOn e) (OMA.P_mo_97152.represents_prog progCode hprog e)
  rcases hcase with ⟨h1, hpos⟩ | ⟨h0, hnpos⟩
  · have h0_in : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hpos0 := hpos 0 h0_in
    have hex : ∃ t, (Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code e) e).isSome := by
      by_contra hnone
      have h0eq : OMA.P_mo_97152.targetFn e 0 = 0 := by
        unfold OMA.P_mo_97152.targetFn
        rw [dif_neg hnone]
      linarith
    obtain ⟨t, ht⟩ := hex
    obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp ht
    have hmem_d : val ∈ d.eval e := by
      rw [← hde]
      exact Nat.Partrec.Code.evaln_sound hval
    rw [hd] at hmem_d
    obtain ⟨r, hr1, hr2⟩ := Part.mem_bind_iff.mp hmem_d
    have hr_eq : r = 1 := Part.mem_unique hr1 h1
    subst hr_eq
    simp at hr2
  · have h_in : (0 : ℕ) ∈ diagFn e := by
      rw [Part.mem_bind_iff]
      exact ⟨0, h0, by simp⟩
    have hmem_d : (0 : ℕ) ∈ d.eval e := by
      rw [hd]
      exact h_in
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hmem_d
    have hex : ∃ k, (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code e) e).isSome :=
      ⟨t, by rw [hde]; exact Option.isSome_iff_exists.mpr ⟨0, ht⟩⟩
    apply hnpos
    intro x _
    unfold OMA.P_mo_97152.targetFn
    rw [dif_pos hex]
    positivity
