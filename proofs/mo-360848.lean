import OMAStatements.S_mo_360848
import Mathlib

open OMA.S_mo_360848 Equiv Finset

namespace H360848

section bip
variable {n r m : ℕ} (v : Fin m → Fin n) (w : Fin m → Fin r)

def goodB (p : Perm (Fin m)) : Prop :=
  ∀ i j : Fin m, i ≠ j → ¬ (v i = v j ∧ w (p i) = w (p j))

theorem goodB_iff (p : Perm (Fin m)) :
    goodB v w p ↔ ∀ i j, v i = v j → w (p i) = w (p j) → i = j := by
  unfold goodB
  constructor
  · intro h i j h1 h2
    by_contra hne
    exact h i j hne ⟨h1, h2⟩
  · rintro h i j hne ⟨h1, h2⟩
    exact hne (h i j h1 h2)

noncomputable def adjB (p : Perm (Fin m)) : Fin n → Fin r → Bool := by
  classical
  exact fun a b => decide (∃ s, v s = a ∧ w (p s) = b)

theorem adjB_true (p : Perm (Fin m)) (a : Fin n) (b : Fin r) :
    adjB v w p a b = true ↔ ∃ s, v s = a ∧ w (p s) = b := by
  unfold adjB; simp

theorem inv_stab {k : ℕ} {u : Fin m → Fin k} {σ : Perm (Fin m)} (h : u ∘ σ = u) :
    u ∘ (σ⁻¹ : Perm (Fin m)) = u := by
  funext x
  have := congrFun h (σ⁻¹ x)
  simp only [Function.comp_apply] at this ⊢
  rw [← this]
  simp

theorem mul_stab {k : ℕ} {u : Fin m → Fin k} {σ τ : Perm (Fin m)} (h1 : u ∘ σ = u)
    (h2 : u ∘ τ = u) : u ∘ (σ * τ : Perm (Fin m)) = u := by
  funext x
  have a1 := congrFun h1 (τ x)
  have a2 := congrFun h2 x
  simp only [Function.comp_apply, Perm.mul_apply] at a1 a2 ⊢
  rw [a1, a2]

theorem freeB (p0 : Perm (Fin m)) (hg : goodB v w p0) (ρ κ : Perm (Fin m))
    (hρ : v ∘ ρ = v) (hκ : w ∘ κ = w) (h : κ * p0 = p0 * ρ) : ρ = 1 ∧ κ = 1 := by
  rw [goodB_iff] at hg
  have hρ1 : ρ = 1 := by
    ext s
    have e1 : v (ρ s) = v s := congrFun hρ s
    have e2 : κ (p0 s) = p0 (ρ s) := by
      have := congrArg (fun π : Perm (Fin m) => π s) h
      simpa using this
    have e3 : w (p0 (ρ s)) = w (p0 s) := by
      rw [← e2]; exact congrFun hκ (p0 s)
    simp [hg _ _ e1 e3]
  refine ⟨hρ1, ?_⟩
  rw [hρ1, mul_one] at h
  exact mul_eq_right.1 h

abbrev Hs {k : ℕ} (u : Fin m → Fin k) := {σ : Perm (Fin m) // u ∘ σ = u}

def gB (p0 : Perm (Fin m)) (x : Hs v × Hs w) : Perm (Fin m) := x.2.1 * p0 * x.1.1⁻¹

theorem gB_inj (p0 : Perm (Fin m)) (hg : goodB v w p0) : Function.Injective (gB v w p0) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩ ⟨⟨σ', hσ'⟩, ⟨τ', hτ'⟩⟩ h
  simp only [gB] at h
  have h' : (τ'⁻¹ * τ) * p0 = p0 * (σ'⁻¹ * σ) := by
    have := congrArg (fun π => τ'⁻¹ * π * σ) h
    calc (τ'⁻¹ * τ) * p0 = τ'⁻¹ * (τ * p0 * σ⁻¹) * σ := by group
      _ = τ'⁻¹ * (τ' * p0 * σ'⁻¹) * σ := this
      _ = p0 * (σ'⁻¹ * σ) := by group
  obtain ⟨h1, h2⟩ := freeB v w p0 hg _ _ (mul_stab (inv_stab hσ') hσ) (mul_stab (inv_stab hτ') hτ) h'
  have e1 : σ = σ' := by
    have := congrArg (fun π => σ' * π) h1
    simpa using this
  have e2 : τ = τ' := by
    have := congrArg (fun π => τ' * π) h2
    simpa using this
  subst e1; subst e2; rfl

theorem gB_good (p0 : Perm (Fin m)) (hg : goodB v w p0) (x : Hs v × Hs w) :
    goodB v w (gB v w p0 x) := by
  obtain ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩ := x
  rw [goodB_iff] at hg ⊢
  intro i j h1 h2
  simp only [gB, Perm.mul_apply] at h2
  have a1 : w (τ (p0 (σ⁻¹ i))) = w (p0 (σ⁻¹ i)) := congrFun hτ _
  have a2 : w (τ (p0 (σ⁻¹ j))) = w (p0 (σ⁻¹ j)) := congrFun hτ _
  have b1 : v (σ⁻¹ i) = v i := congrFun (inv_stab hσ) i
  have b2 : v (σ⁻¹ j) = v j := congrFun (inv_stab hσ) j
  have := hg (σ⁻¹ i) (σ⁻¹ j) (by rw [b1, b2, h1]) (by rw [← a1, ← a2, h2])
  simpa using this

theorem gB_adj (p0 : Perm (Fin m)) (x : Hs v × Hs w) :
    adjB v w (gB v w p0 x) = adjB v w p0 := by
  obtain ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩ := x
  funext a b
  apply Bool.eq_iff_iff.2
  rw [adjB_true, adjB_true]
  simp only [gB, Perm.mul_apply]
  constructor
  · rintro ⟨s, h1, h2⟩
    refine ⟨σ⁻¹ s, ?_, ?_⟩
    · rw [← h1]; exact congrFun (inv_stab hσ) s
    · rw [← h2]; exact (congrFun hτ _).symm
  · rintro ⟨s, h1, h2⟩
    refine ⟨σ s, ?_, ?_⟩
    · rw [← h1]; exact congrFun hσ s
    · rw [← h2, show σ⁻¹ (σ s) = s by simp]; exact congrFun hτ _

theorem gB_surj (p0 p : Perm (Fin m)) (hg0 : goodB v w p0) (hg : goodB v w p)
    (hadj : adjB v w p = adjB v w p0) : ∃ x, gB v w p0 x = p := by
  classical
  rw [goodB_iff] at hg0 hg
  have hex : ∀ s, ∃ s', v s' = v s ∧ w (p0 s') = w (p s) := by
    intro s
    have : adjB v w p (v s) (w (p s)) = true := (adjB_true v w p _ _).2 ⟨s, rfl, rfl⟩
    rw [hadj, adjB_true] at this
    exact this
  choose μ hμ1 hμ2 using hex
  have hμinj : Function.Injective μ := by
    intro s t h
    apply hg s t
    · rw [← hμ1 s, ← hμ1 t, h]
    · rw [← hμ2 s, ← hμ2 t, h]
  let μe : Perm (Fin m) := Equiv.ofBijective μ (Finite.injective_iff_bijective.1 hμinj)
  have hμe : ∀ s, μe s = μ s := fun s => rfl
  have hσ : v ∘ (μe⁻¹ : Perm (Fin m)) = v := by
    apply inv_stab
    funext s; simp only [Function.comp_apply, hμe]; exact hμ1 s
  have hτ : w ∘ (p * μe⁻¹ * p0⁻¹ : Perm (Fin m)) = w := by
    funext t
    simp only [Function.comp_apply, Perm.mul_apply]
    set s := μe⁻¹ (p0⁻¹ t) with hs
    have : μe s = p0⁻¹ t := by simp [hs]
    have h2 := hμ2 s
    rw [← hμe, this, show p0 (p0⁻¹ t) = t by simp] at h2
    exact h2.symm
  refine ⟨(⟨μe⁻¹, hσ⟩, ⟨p * μe⁻¹ * p0⁻¹, hτ⟩), ?_⟩
  simp only [gB, inv_inv]
  group

theorem adjB_mem (d : Fin n → ℕ) (e : Fin r → ℕ)
    (hd : ∀ i, (univ.filter (fun s : Fin m => v s = i)).card = d i)
    (he : ∀ j, (univ.filter (fun s : Fin m => w s = j)).card = e j)
    (p : Perm (Fin m)) (hg : goodB v w p) :
    (∀ i, (univ.filter (fun j : Fin r => adjB v w p i j = true)).card = d i) ∧
    (∀ j, (univ.filter (fun i : Fin n => adjB v w p i j = true)).card = e j) := by
  classical
  rw [goodB_iff] at hg
  constructor
  · intro a
    rw [← hd a]
    have : univ.filter (fun j : Fin r => adjB v w p a j = true) =
        (univ.filter (fun s : Fin m => v s = a)).image (fun s => w (p s)) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_image, adjB_true]
    rw [this, card_image_of_injOn]
    intro s hs t ht h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
    exact hg s t (hs.trans ht.symm) h
  · intro b
    rw [← he b]
    have : univ.filter (fun i : Fin n => adjB v w p i b = true) =
        (univ.filter (fun t : Fin m => w t = b)).image (fun t => v (p⁻¹ t)) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image, adjB_true]
      constructor
      · rintro ⟨s, h1, h2⟩
        exact ⟨p s, h2, by simp [h1]⟩
      · rintro ⟨t, h1, h2⟩
        exact ⟨p⁻¹ t, h2, by simp [h1]⟩
    rw [this, card_image_of_injOn]
    intro s hs t ht h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
    have := hg (p⁻¹ s) (p⁻¹ t) h (by simp [hs, ht])
    simpa using this

theorem card_row (A : Fin n → Fin r → Bool) (c : Fin n) :
    Fintype.card {x : {x : Fin n × Fin r // A x.1 x.2 = true} // x.1.1 = c} =
      (univ.filter (fun j => A c j = true)).card := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact { toFun := fun x => ⟨x.1.1.2, by have h := x.1.2; rw [x.2] at h; exact h⟩,
          invFun := fun j => ⟨⟨(c, j.1), j.2⟩, rfl⟩,
          left_inv := by rintro ⟨⟨⟨a, b⟩, h⟩, rfl⟩; rfl,
          right_inv := by intro j; rfl }

theorem card_col (A : Fin n → Fin r → Bool) (c : Fin r) :
    Fintype.card {x : {x : Fin n × Fin r // A x.1 x.2 = true} // x.1.2 = c} =
      (univ.filter (fun i => A i c = true)).card := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact { toFun := fun x => ⟨x.1.1.1, by have h := x.1.2; rw [x.2] at h; exact h⟩,
          invFun := fun i => ⟨⟨(i.1, c), i.2⟩, rfl⟩,
          left_inv := by rintro ⟨⟨⟨a, b⟩, h⟩, rfl⟩; rfl,
          right_inv := by intro j; rfl }

theorem existB (d : Fin n → ℕ) (e : Fin r → ℕ)
    (hd : ∀ i, (univ.filter (fun s : Fin m => v s = i)).card = d i)
    (he : ∀ j, (univ.filter (fun s : Fin m => w s = j)).card = e j)
    (A : Fin n → Fin r → Bool)
    (hrow : ∀ i, (univ.filter (fun j : Fin r => A i j = true)).card = d i)
    (hcol : ∀ j, (univ.filter (fun i : Fin n => A i j = true)).card = e j) :
    ∃ p, goodB v w p ∧ adjB v w p = A := by
  classical
  have eα : ∀ c, {s // v s = c} ≃ {x : {x : Fin n × Fin r // A x.1 x.2 = true} // x.1.1 = c} :=
    fun c => Fintype.equivOfCardEq (by rw [card_row, Fintype.card_subtype, hd c, hrow c])
  have eβ : ∀ c, {s // w s = c} ≃ {x : {x : Fin n × Fin r // A x.1 x.2 = true} // x.1.2 = c} :=
    fun c => Fintype.equivOfCardEq (by rw [card_col, Fintype.card_subtype, he c, hcol c])
  set α := Equiv.ofFiberEquiv eα
  set β := Equiv.ofFiberEquiv eβ
  have hα : ∀ s, (α s).1.1 = v s := Equiv.ofFiberEquiv_map eα
  have hβ : ∀ t, (β t).1.2 = w t := Equiv.ofFiberEquiv_map eβ
  set p : Perm (Fin m) := α.trans β.symm with hpdef
  have hp : ∀ s, w (p s) = (α s).1.2 := by
    intro s; rw [← hβ]; simp [hpdef]
  refine ⟨p, ?_, ?_⟩
  · rw [goodB_iff]
    intro i j h1 h2
    apply α.injective
    apply Subtype.ext
    apply Prod.ext
    · rw [hα, hα, h1]
    · rw [← hp, ← hp, h2]
  · funext a b
    apply Bool.eq_iff_iff.2
    rw [adjB_true]
    constructor
    · rintro ⟨s, h1, h2⟩
      have := (α s).2
      rw [hα s, ← hp s, h1, h2] at this
      exact this
    · intro hab
      refine ⟨α.symm ⟨(a, b), hab⟩, ?_, ?_⟩
      · rw [← hα]; simp
      · rw [hp]; simp

theorem card_Hs {k : ℕ} (u : Fin m → Fin k) (d : Fin k → ℕ)
    (hd : ∀ i, (univ.filter (fun s => u s = i)).card = d i) :
    Fintype.card (Hs u) = ∏ i, (d i).factorial := by
  classical
  rw [DomMulAct.stabilizer_card]
  congr 1
  funext i
  rw [Fintype.card_subtype, hd]

theorem bip_main (d : Fin n → ℕ) (e : Fin r → ℕ)
    (hd : ∀ i, (univ.filter (fun s : Fin m => v s = i)).card = d i)
    (he : ∀ j, (univ.filter (fun s : Fin m => w s = j)).card = e j) :
    bipGood n r m v w = bipCount n r d e *
        (univ.prod (fun i : Fin n => (d i).factorial)) *
        (univ.prod (fun j : Fin r => (e j).factorial)) := by
  classical
  set G := univ.filter (goodB v w) with hGdef
  set T := univ.filter (fun A : Fin n → Fin r → Bool =>
    (∀ i, (univ.filter (fun j : Fin r => A i j = true)).card = d i) ∧
    (∀ j, (univ.filter (fun i : Fin n => A i j = true)).card = e j)) with hTdef
  have hG : bipGood n r m v w = G.card := by
    unfold bipGood; rw [hGdef]; congr 1; ext p; simp [goodB]
  have hT : bipCount n r d e = T.card := by
    unfold bipCount; simp only [hTdef]
  have hmaps : (G : Set (Perm (Fin m))).MapsTo (adjB v w) T := by
    intro p hp
    simp only [hGdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [hTdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact adjB_mem v w d e hd he p hp
  rw [hG, hT, card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ A ∈ T, (G.filter (fun p => adjB v w p = A)).card =
      Fintype.card (Hs v) * Fintype.card (Hs w) := by
    intro A hA
    simp only [hTdef, mem_filter, mem_univ, true_and] at hA
    obtain ⟨p0, hg0, hadj0⟩ := existB v w d e hd he A hA.1 hA.2
    have : G.filter (fun p => adjB v w p = A) = (univ : Finset (Hs v × Hs w)).image (gB v w p0) := by
      ext p
      simp only [hGdef, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hg, hadj⟩
        exact gB_surj v w p0 p hg0 hg (hadj.trans hadj0.symm)
      · rintro ⟨x, rfl⟩
        exact ⟨gB_good v w p0 hg0 x, (gB_adj v w p0 x).trans hadj0⟩
    rw [this, card_image_of_injective _ (gB_inj v w p0 hg0), card_univ, Fintype.card_prod]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_Hs v d hd, card_Hs w e he]
  ring

end bip

section ord
variable {n m : ℕ} (v : Stub m → Fin n)

def fl (x : Stub m) : Stub m := (x.1, !x.2)

theorem inv_stab' {α β : Type*} {u : α → β} {σ : Perm α} (h : u ∘ σ = u) :
    u ∘ (σ⁻¹ : Perm α) = u := by
  funext x
  have := congrFun h (σ⁻¹ x)
  simp only [Function.comp_apply] at this ⊢
  rw [← this]
  simp

theorem mul_stab' {α β : Type*} {u : α → β} {σ τ : Perm α} (h1 : u ∘ σ = u)
    (h2 : u ∘ τ = u) : u ∘ (σ * τ : Perm α) = u := by
  funext x
  have a1 := congrFun h1 (τ x)
  have a2 := congrFun h2 x
  simp only [Function.comp_apply, Perm.mul_apply] at a1 a2 ⊢
  rw [a1, a2]

theorem fl_fl (x : Stub m) : fl (fl x) = x := by simp [fl]

theorem fl_ne (x : Stub m) : fl x ≠ x := by
  intro h
  have := congrArg Prod.snd h
  simp [fl] at this

def Psi (p : Perm (Stub m)) (x : Stub m) : Fin n × Fin n := (v (p x), v (p (fl x)))

theorem simple_iff (p : Perm (Stub m)) :
    ordinarySimple n m v p ↔ Function.Injective (Psi v p) := by
  unfold ordinarySimple
  constructor
  · rintro ⟨h1, h2⟩ ⟨i, c⟩ ⟨j, c'⟩ h
    simp only [Psi, fl, Prod.mk.injEq] at h
    obtain ⟨ha, hb⟩ := h
    by_cases hij : i = j
    · subst hij
      cases c <;> cases c'
      · rfl
      · exact absurd ha (h1 i)
      · exact absurd ha.symm (h1 i)
      · rfl
    · exfalso
      apply h2 i j hij
      cases c <;> cases c' <;> simp_all
  · intro hinj
    constructor
    · intro i h
      have := @hinj (i, false) (i, true) (by simp [Psi, fl, h])
      simp at this
    · intro i j hij h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := @hinj (i, false) (j, false) (by simp [Psi, fl, ha, hb])
        simp at this; exact hij this
      · have := @hinj (i, false) (j, true) (by simp [Psi, fl, ha, hb])
        simp at this

noncomputable def adjO (p : Perm (Stub m)) : Fin n → Fin n → Bool := by
  classical
  exact fun a b => decide (∃ x, Psi v p x = (a, b))

theorem adjO_true (p : Perm (Stub m)) (a b : Fin n) :
    adjO v p a b = true ↔ ∃ x, Psi v p x = (a, b) := by
  unfold adjO; simp

theorem Psi_fl (p : Perm (Stub m)) (x : Stub m) : Psi v p (fl x) = (Psi v p x).swap := by
  simp [Psi, fl_fl]

theorem adjO_mem (d : Fin n → ℕ)
    (hd : ∀ i, (univ.filter (fun s : Stub m => v s = i)).card = d i)
    (p : Perm (Stub m)) (hg : Function.Injective (Psi v p)) :
    (∀ i, adjO v p i i = false) ∧ (∀ i j, adjO v p i j = adjO v p j i) ∧
    (∀ i, (univ.filter (fun j : Fin n => adjO v p i j = true)).card = d i) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [Bool.eq_false_iff]
    intro h
    rw [adjO_true] at h
    obtain ⟨x, hx⟩ := h
    have : Psi v p (fl x) = Psi v p x := by rw [Psi_fl, hx]; rfl
    exact fl_ne x (hg this)
  · intro a b
    apply Bool.eq_iff_iff.2
    rw [adjO_true, adjO_true]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨fl x, by rw [Psi_fl, hx]; rfl⟩
    · rintro ⟨x, hx⟩; exact ⟨fl x, by rw [Psi_fl, hx]; rfl⟩
  · intro a
    rw [← hd a]
    have e1 : (univ.filter (fun s : Stub m => v s = a)).card =
        (univ.filter (fun x : Stub m => v (p x) = a)).card := by
      apply card_bij (fun x _ => p.symm x)
      · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; simpa using hx
      · intro x _ y _ h; simpa using h
      · intro y hy
        refine ⟨p y, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy
    rw [e1]
    have : univ.filter (fun j : Fin n => adjO v p a j = true) =
        (univ.filter (fun x : Stub m => v (p x) = a)).image (fun x => v (p (fl x))) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_image, adjO_true, Psi, Prod.mk.injEq]
    rw [this, card_image_of_injOn]
    intro x hx y hy h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    apply hg
    simp only [Psi, Prod.mk.injEq]
    exact ⟨hx.trans hy.symm, h⟩

def bq (π : Perm (Fin m)) (ε : Fin m → Bool) : Perm (Stub m) where
  toFun x := (π x.1, xor x.2 (ε x.1))
  invFun y := (π⁻¹ y.1, xor y.2 (ε (π⁻¹ y.1)))
  left_inv x := by simp
  right_inv y := by simp

theorem bq_fl (π : Perm (Fin m)) (ε : Fin m → Bool) (x : Stub m) :
    bq π ε (fl x) = fl (bq π ε x) := by
  simp [bq, fl]

theorem bq_inj : Function.Injective (fun q : Perm (Fin m) × (Fin m → Bool) => bq q.1 q.2) := by
  rintro ⟨π, ε⟩ ⟨π', ε'⟩ h
  simp only at h
  have h1 : ∀ i, (π i, ε i) = (π' i, ε' i) := by
    intro i
    have := congrArg (fun β : Perm (Stub m) => β (i, false)) h
    simpa [bq] using this
  have e1 : π = π' := by ext i; exact congrArg (fun z => (z.1 : ℕ)) (congrArg Prod.fst (h1 i))
  have e2 : ε = ε' := by funext i; exact congrArg Prod.snd (h1 i)
  rw [e1, e2]

theorem bq_of_comm (μ : Perm (Stub m)) (hμ : ∀ x, μ (fl x) = fl (μ x)) :
    ∃ q : Perm (Fin m) × (Fin m → Bool), bq q.1 q.2 = μ := by
  have hπinj : Function.Injective (fun i => (μ (i, false)).1) := by
    intro i j h
    simp only at h
    by_cases h2 : (μ (i, false)).2 = (μ (j, false)).2
    · have := μ.injective (Prod.ext h h2)
      simpa using this
    · exfalso
      have e : μ (i, false) = μ (j, true) := by
        have := hμ (j, false)
        simp only [fl, Bool.not_false] at this
        rw [this]
        apply Prod.ext
        · simpa using h
        · simp only
          cases hh : (μ (i, false)).2 <;> cases hh' : (μ (j, false)).2 <;> simp_all
      have := μ.injective e
      simp at this
  refine ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hπinj),
    fun i => (μ (i, false)).2), ?_⟩
  ext ⟨i, c⟩ : 1
  cases c
  · simp [bq]
  · have := hμ (i, false)
    simp only [fl, Bool.not_false] at this
    rw [this]
    simp [bq, fl]

abbrev HO := {σ : Perm (Stub m) // v ∘ σ = v}

def gO (p0 : Perm (Stub m)) (x : HO v × (Perm (Fin m) × (Fin m → Bool))) : Perm (Stub m) :=
  x.1.1 * p0 * bq x.2.1 x.2.2

theorem freeO (p0 : Perm (Stub m)) (hg : Function.Injective (Psi v p0)) (σ β : Perm (Stub m))
    (hσ : v ∘ σ = v) (hβ : ∀ x, β (fl x) = fl (β x)) (h : σ * p0 * β = p0) : β = 1 ∧ σ = 1 := by
  have key : ∀ y, v (p0 (β y)) = v (p0 y) := by
    intro y
    have := congrArg (fun π : Perm (Stub m) => π y) h
    simp only [Perm.mul_apply] at this
    rw [← this]
    exact (congrFun hσ _).symm
  have hβ1 : β = 1 := by
    ext y : 1
    apply hg
    simp only [Psi, Perm.one_apply]
    rw [← hβ, key, key]
  refine ⟨hβ1, ?_⟩
  rw [hβ1, mul_one] at h
  exact mul_eq_right.1 h

theorem gO_inj (p0 : Perm (Stub m)) (hg : Function.Injective (Psi v p0)) :
    Function.Injective (gO v p0) := by
  rintro ⟨⟨σ, hσ⟩, q⟩ ⟨⟨σ', hσ'⟩, q'⟩ h
  simp only [gO] at h
  have hc : ∀ x, (bq q.1 q.2 * (bq q'.1 q'.2)⁻¹) (fl x) = fl ((bq q.1 q.2 * (bq q'.1 q'.2)⁻¹) x) := by
    intro x
    simp only [Perm.mul_apply]
    have : (bq q'.1 q'.2)⁻¹ (fl x) = fl ((bq q'.1 q'.2)⁻¹ x) := by
      apply (bq q'.1 q'.2).injective
      rw [bq_fl]; simp
    rw [this, bq_fl]
  have h' : (σ'⁻¹ * σ) * p0 * (bq q.1 q.2 * (bq q'.1 q'.2)⁻¹) = p0 := by
    calc (σ'⁻¹ * σ) * p0 * (bq q.1 q.2 * (bq q'.1 q'.2)⁻¹)
        = σ'⁻¹ * (σ * p0 * bq q.1 q.2) * (bq q'.1 q'.2)⁻¹ := by group
      _ = σ'⁻¹ * (σ' * p0 * bq q'.1 q'.2) * (bq q'.1 q'.2)⁻¹ := by rw [h]
      _ = p0 := by group
  obtain ⟨h1, h2⟩ := freeO v p0 hg _ _ (mul_stab' (inv_stab' hσ') hσ) hc h'
  have e1 : σ = σ' := by
    have := congrArg (fun π => σ' * π) h2
    simpa using this
  have e2 : q = q' := by
    apply bq_inj
    have := congrArg (fun π => π * bq q'.1 q'.2) h1
    simpa using this
  subst e1; subst e2; rfl

theorem gO_good (p0 : Perm (Stub m)) (hg : Function.Injective (Psi v p0))
    (x : HO v × (Perm (Fin m) × (Fin m → Bool))) : Function.Injective (Psi v (gO v p0 x)) := by
  obtain ⟨⟨σ, hσ⟩, q⟩ := x
  have hP : ∀ y, Psi v (gO v p0 (⟨σ, hσ⟩, q)) y = Psi v p0 (bq q.1 q.2 y) := by
    intro y
    have e := congrFun hσ
    simp only [Function.comp_apply] at e
    simp only [Psi, gO, Perm.mul_apply, bq_fl, e]
  intro y z h
  rw [hP, hP] at h
  exact (bq q.1 q.2).injective (hg h)

theorem gO_adj (p0 : Perm (Stub m)) (x : HO v × (Perm (Fin m) × (Fin m → Bool))) :
    adjO v (gO v p0 x) = adjO v p0 := by
  obtain ⟨⟨σ, hσ⟩, q⟩ := x
  have hP : ∀ y, Psi v (gO v p0 (⟨σ, hσ⟩, q)) y = Psi v p0 (bq q.1 q.2 y) := by
    intro y
    have e := congrFun hσ
    simp only [Function.comp_apply] at e
    simp only [Psi, gO, Perm.mul_apply, bq_fl, e]
  funext a b
  apply Bool.eq_iff_iff.2
  rw [adjO_true, adjO_true]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨_, (hP y).symm.trans hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨(bq q.1 q.2)⁻¹ y, ?_⟩
    rw [hP]; simpa using hy

theorem gO_surj (p0 p : Perm (Stub m)) (hg0 : Function.Injective (Psi v p0))
    (hg : Function.Injective (Psi v p)) (hadj : adjO v p = adjO v p0) : ∃ x, gO v p0 x = p := by
  classical
  have hex : ∀ y, ∃ z, Psi v p0 z = Psi v p y := by
    intro y
    have : adjO v p (Psi v p y).1 (Psi v p y).2 = true := (adjO_true v p _ _).2 ⟨y, rfl⟩
    rw [hadj, adjO_true] at this
    exact this
  choose μ hμ using hex
  have hμinj : Function.Injective μ := by
    intro y z h
    apply hg
    rw [← hμ, ← hμ, h]
  let μe : Perm (Stub m) := Equiv.ofBijective μ (Finite.injective_iff_bijective.1 hμinj)
  have hμe : ∀ y, μe y = μ y := fun y => rfl
  have hcomm : ∀ y, μe (fl y) = fl (μe y) := by
    intro y
    apply hg0
    rw [hμe, hμe, hμ, Psi_fl, Psi_fl, hμ]
  obtain ⟨q, hq⟩ := bq_of_comm μe hcomm
  have hσ : v ∘ (p * μe⁻¹ * p0⁻¹ : Perm (Stub m)) = v := by
    funext x
    simp only [Function.comp_apply, Perm.mul_apply]
    set y := μe⁻¹ (p0⁻¹ x) with hy
    have h1 : μe y = p0⁻¹ x := by simp [hy]
    have h2 := congrArg Prod.fst (hμ y)
    simp only [Psi] at h2
    rw [← hμe, h1, show p0 (p0⁻¹ x) = x by simp] at h2
    exact h2.symm
  refine ⟨(⟨p * μe⁻¹ * p0⁻¹, hσ⟩, q), ?_⟩
  simp only [gO, hq]
  group

theorem card_E_bool (A : Fin n → Fin n → Bool) (hirr : ∀ i, A i i = false)
    (hsym : ∀ i j, A i j = A j i) :
    ∃ e : {x : Fin n × Fin n // A x.1 x.2 = true ∧ x.1 < x.2} × Bool ≃
      {x : Fin n × Fin n // A x.1 x.2 = true},
      ∀ z, (e z).1 = if z.2 then z.1.1.swap else z.1.1 := by
  let F : {x : Fin n × Fin n // A x.1 x.2 = true ∧ x.1 < x.2} × Bool →
      {x : Fin n × Fin n // A x.1 x.2 = true} := fun z =>
    if z.2 then ⟨z.1.1.swap, by simp [Prod.swap, hsym z.1.1.2 z.1.1.1, z.1.2.1]⟩ else ⟨z.1.1, z.1.2.1⟩
  have hinj : Function.Injective F := by
    rintro ⟨⟨x, hx⟩, c⟩ ⟨⟨y, hy⟩, c'⟩ h
    cases c <;> cases c' <;> simp only [F, Bool.false_eq_true, if_false, if_true, Subtype.mk.injEq] at h
    · subst h; rfl
    · exfalso; subst h; simp [Prod.swap] at hx; exact absurd hy.2 (not_lt.2 hx.2.le)
    · exfalso; rw [← h] at hy; simp [Prod.swap] at hy; exact absurd hx.2 (not_lt.2 hy.2.le)
    · have : x = y := by
        have := congrArg Prod.swap h; simpa using this
      subst this; rfl
  have hsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · exact ⟨(⟨x, hx, h⟩, false), rfl⟩
    · exfalso; have := hirr x.1; rw [← h] at hx; rw [hx] at this; exact absurd this (by simp)
    · refine ⟨(⟨x.swap, by simp [Prod.swap, hsym x.2 x.1, hx], h⟩, true), ?_⟩
      simp [F]
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, ?_⟩
  rintro ⟨z, c⟩
  cases c <;> rfl

theorem existO (d : Fin n → ℕ)
    (hd : ∀ i, (univ.filter (fun s : Stub m => v s = i)).card = d i)
    (A : Fin n → Fin n → Bool) (hirr : ∀ i, A i i = false) (hsym : ∀ i j, A i j = A j i)
    (hrow : ∀ i, (univ.filter (fun j : Fin n => A i j = true)).card = d i) :
    ∃ p, Function.Injective (Psi v p) ∧ adjO v p = A := by
  classical
  have eα : ∀ c, {s // v s = c} ≃ {x : {x : Fin n × Fin n // A x.1 x.2 = true} // x.1.1 = c} :=
    fun c => Fintype.equivOfCardEq (by rw [card_row, Fintype.card_subtype, hd c, hrow c])
  set α := Equiv.ofFiberEquiv eα
  have hα : ∀ s, (α s).1.1 = v s := Equiv.ofFiberEquiv_map eα
  obtain ⟨eE, heE⟩ := card_E_bool A hirr hsym
  have hcE : Fintype.card {x : Fin n × Fin n // A x.1 x.2 = true ∧ x.1 < x.2} = m := by
    have h1 := Fintype.card_congr (α.trans eE.symm)
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h1
    omega
  obtain ⟨ι⟩ : Nonempty (Fin m ≃ {x : Fin n × Fin n // A x.1 x.2 = true ∧ x.1 < x.2}) :=
    ⟨Fintype.equivOfCardEq (by rw [hcE, Fintype.card_fin])⟩
  set κ : Stub m ≃ {x : Fin n × Fin n // A x.1 x.2 = true} :=
    (Equiv.prodCongr ι (Equiv.refl Bool)).trans eE
  -- κ (i, c) is the oriented edge
  have hκ : ∀ x : Stub m, (κ (fl x)).1 = (κ x).1.swap := by
    rintro ⟨i, c⟩
    have e : ∀ c : Bool, (κ (i, c)).1 = if c then (ι i).1.swap else (ι i).1 := by
      intro c
      exact heE (ι i, c)
    rw [show fl (i, c) = (i, !c) from rfl, e, e]
    cases c <;> simp
  set p : Perm (Stub m) := κ.trans α.symm with hpdef
  have hP : ∀ x, Psi v p x = (κ x).1 := by
    intro x
    have h1 : ∀ y, v (p y) = (κ y).1.1 := by
      intro y; rw [← hα]; simp [hpdef]
    simp only [Psi, h1, hκ]
    rfl
  refine ⟨p, ?_, ?_⟩
  · intro x y h
    rw [hP, hP] at h
    exact κ.injective (Subtype.ext h)
  · funext a b
    apply Bool.eq_iff_iff.2
    rw [adjO_true]
    constructor
    · rintro ⟨x, hx⟩
      rw [hP] at hx
      have := (κ x).2
      rw [hx] at this
      exact this
    · intro hab
      refine ⟨κ.symm ⟨(a, b), hab⟩, ?_⟩
      rw [hP]; simp

theorem ord_main (d : Fin n → ℕ)
    (hd : ∀ i, (univ.filter (fun s : Stub m => v s = i)).card = d i) :
    ordinaryGood n m v = ordinaryCount n d * (univ.prod (fun i : Fin n => (d i).factorial)) *
      2 ^ m * m.factorial := by
  classical
  set G := univ.filter (ordinarySimple n m v) with hGdef
  set T := univ.filter (fun A : Fin n → Fin n → Bool =>
    (∀ i, A i i = false) ∧ (∀ i j, A i j = A j i) ∧
    (∀ i, (univ.filter (fun j : Fin n => A i j = true)).card = d i)) with hTdef
  have hG : ordinaryGood n m v = G.card := by
    unfold ordinaryGood; rw [hGdef]
  have hT : ordinaryCount n d = T.card := by
    unfold ordinaryCount; simp only [hTdef]
  have hmaps : (G : Set (Perm (Stub m))).MapsTo (adjO v) T := by
    intro p hp
    simp only [hGdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [hTdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact adjO_mem v d hd p ((simple_iff v p).1 hp)
  rw [hG, hT, card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ A ∈ T, (G.filter (fun p => adjO v p = A)).card =
      Fintype.card (HO v) * Fintype.card (Perm (Fin m) × (Fin m → Bool)) := by
    intro A hA
    simp only [hTdef, mem_filter, mem_univ, true_and] at hA
    obtain ⟨p0, hg0, hadj0⟩ := existO v d hd A hA.1 hA.2.1 hA.2.2
    have : G.filter (fun p => adjO v p = A) =
        (univ : Finset (HO v × (Perm (Fin m) × (Fin m → Bool)))).image (gO v p0) := by
      ext p
      simp only [hGdef, mem_filter, mem_univ, true_and, mem_image, simple_iff]
      constructor
      · rintro ⟨hg, hadj⟩
        exact gO_surj v p0 p hg0 hg (hadj.trans hadj0.symm)
      · rintro ⟨x, rfl⟩
        exact ⟨gO_good v p0 hg0 x, (gO_adj v p0 x).trans hadj0⟩
    rw [this, card_image_of_injective _ (gO_inj v p0 hg0), card_univ, Fintype.card_prod]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  have hH : Fintype.card (HO v) = ∏ i, (d i).factorial := by
    rw [DomMulAct.stabilizer_card]
    congr 1
    funext i
    rw [Fintype.card_subtype, hd]
  rw [hH, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  ring

end ord

end H360848

open H360848 in
theorem OMA.solution : type_of% @OMA.S_mo_360848.main := by
  refine ⟨?_, ?_⟩
  · intro n m d v hd
    exact ord_main v d hd
  · intro n r m d e v w hd he
    exact bip_main v w d e hd he
