import OMAStatements.S_mo_325977
import Mathlib

namespace OMA.P_mo_325977

open OMA.S_mo_325977

/-- Oriented edges: `p` is a spoke vertex `(a, b)` with `a, b ≠ 0`; `q` is the hub `(0, 0)`
or the branch vertex `(a, 0)`. -/
def R (m : ℕ) (p q : Fin m × Fin m) : Prop :=
  (p.1 : ℕ) ≠ 0 ∧ (p.2 : ℕ) ≠ 0 ∧
    (((q.1 : ℕ) = 0 ∧ (q.2 : ℕ) = 0) ∨ (q.1 = p.1 ∧ (q.2 : ℕ) = 0))

def G' (m : ℕ) : SimpleGraph (Fin m × Fin m) := SimpleGraph.fromRel (R m)

/-- Straight-line placement on four horizontal levels. -/
noncomputable def pos (m : ℕ) (p : Fin m × Fin m) : ℝ × ℝ :=
  if (p.1 : ℕ) = 0 then (if (p.2 : ℕ) = 0 then (0, 0) else (((p.2 : ℕ) : ℝ), -1))
  else if (p.2 : ℕ) = 0 then (((m * (p.1 : ℕ) : ℕ) : ℝ), 2)
  else ((((p.2 : ℕ) + m * (p.1 : ℕ) : ℕ) : ℝ), 1)

lemma pos_v {m : ℕ} {p : Fin m × Fin m} (h1 : (p.1 : ℕ) = 0) (h2 : (p.2 : ℕ) = 0) :
    pos m p = (0, 0) := by
  unfold pos; rw [if_pos h1, if_pos h2]

lemma pos_i {m : ℕ} {p : Fin m × Fin m} (h1 : (p.1 : ℕ) = 0) (h2 : (p.2 : ℕ) ≠ 0) :
    pos m p = (((p.2 : ℕ) : ℝ), -1) := by
  unfold pos; rw [if_pos h1, if_neg h2]

lemma pos_w {m : ℕ} {p : Fin m × Fin m} (h1 : (p.1 : ℕ) ≠ 0) (h2 : (p.2 : ℕ) = 0) :
    pos m p = (((m * (p.1 : ℕ) : ℕ) : ℝ), 2) := by
  unfold pos; rw [if_neg h1, if_pos h2]

lemma pos_y {m : ℕ} {p : Fin m × Fin m} (h1 : (p.1 : ℕ) ≠ 0) (h2 : (p.2 : ℕ) ≠ 0) :
    pos m p = ((((p.2 : ℕ) + m * (p.1 : ℕ) : ℕ) : ℝ), 1) := by
  unfold pos; rw [if_neg h1, if_neg h2]

lemma pos_ht {m : ℕ} (p : Fin m × Fin m) :
    (pos m p).2 = -1 ∨ (pos m p).2 = 0 ∨ (pos m p).2 = 1 ∨ (pos m p).2 = 2 := by
  by_cases h1 : (p.1 : ℕ) = 0 <;> by_cases h2 : (p.2 : ℕ) = 0
  · rw [pos_v h1 h2]; norm_num
  · rw [pos_i h1 h2]; norm_num
  · rw [pos_w h1 h2]; norm_num
  · rw [pos_y h1 h2]; norm_num

lemma nat_inj {m a b a' b' : ℕ} (hb : b < m) (hb' : b' < m) (h : b + m * a = b' + m * a') :
    a = a' ∧ b = b' := by
  have hm : 0 < m := by omega
  have h1 : b = b' := by
    have := congrArg (· % m) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at this
    exact this
  subst h1
  exact ⟨Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h), rfl⟩

lemma nat_lt {m a b a' : ℕ} (hb : b < m) (ha : a < a') : b + m * a < m * a' := by
  have h1 : m * (a + 1) ≤ m * a' := Nat.mul_le_mul_left m ha
  have h2 : m * (a + 1) = m * a + m := by ring
  omega

lemma pos_inj (m : ℕ) : Function.Injective (pos m) := by
  intro p q h
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  have hm : 0 < m := by omega
  by_cases a1 : (p.1 : ℕ) = 0 <;> by_cases a2 : (p.2 : ℕ) = 0 <;>
    by_cases b1 : (q.1 : ℕ) = 0 <;> by_cases b2 : (q.2 : ℕ) = 0
  all_goals first
    | rw [pos_v a1 a2] at h
    | rw [pos_i a1 a2] at h
    | rw [pos_w a1 a2] at h
    | rw [pos_y a1 a2] at h
  all_goals first
    | rw [pos_v b1 b2] at h
    | rw [pos_i b1 b2] at h
    | rw [pos_w b1 b2] at h
    | rw [pos_y b1 b2] at h
  all_goals simp only [Prod.mk.injEq] at h
  all_goals first
    | (exfalso; linarith [h.2])
    | skip
  all_goals first
    | exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    | (have h' : (p.2 : ℕ) = q.2 := by exact_mod_cast h.1
       exact Prod.ext (Fin.ext (by omega)) (Fin.ext h'))
    | (have h' : m * (p.1 : ℕ) = m * q.1 := by exact_mod_cast h.1
       exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hm h')) (Fin.ext (by omega)))
    | (have h' : (p.2 : ℕ) + m * p.1 = q.2 + m * q.1 := by exact_mod_cast h.1
       have := nat_inj hp2 hq2 h'
       exact Prod.ext (Fin.ext this.1) (Fin.ext this.2))

lemma mem_seg {P Q z : ℝ × ℝ} (h : z ∈ openSegment ℝ P Q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ z.1 = (1 - θ) * P.1 + θ * Q.1 ∧
      z.2 = (1 - θ) * P.2 + θ * Q.2 := by
  rw [openSegment_eq_image] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨θ, h0, h1, by simp, by simp⟩

lemma noV {m : ℕ} {Y T : Fin m × Fin m} (h : R m Y T) (W : Fin m × Fin m) :
    pos m W ∉ openSegment ℝ (pos m Y) (pos m T) := by
  intro hW
  obtain ⟨θ, h0, h1, -, h2⟩ := mem_seg hW
  obtain ⟨hY1, hY2, hT⟩ := h
  have eY : (pos m Y).2 = 1 := by rw [pos_y hY1 hY2]
  rw [eY] at h2
  rcases hT with ⟨c1, d1⟩ | ⟨c1, d1⟩
  · have eT : (pos m T).2 = 0 := by rw [pos_v c1 d1]
    rw [eT] at h2
    rcases pos_ht W with h3 | h3 | h3 | h3 <;> rw [h3] at h2 <;> linarith
  · have c1' : (T.1 : ℕ) ≠ 0 := by rw [c1]; exact hY1
    have eT : (pos m T).2 = 2 := by rw [pos_w c1' d1]
    rw [eT] at h2
    rcases pos_ht W with h3 | h3 | h3 | h3 <;> rw [h3] at h2 <;> linarith

lemma disj {m : ℕ} {Y1 T1 Y2 T2 : Fin m × Fin m} (h1 : R m Y1 T1) (h2 : R m Y2 T2)
    (hne : ¬ (Y1 = Y2 ∧ T1 = T2)) :
    Disjoint (openSegment ℝ (pos m Y1) (pos m T1)) (openSegment ℝ (pos m Y2) (pos m T2)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨θ1, a0, a1, x1, y1⟩ := mem_seg hz1
  obtain ⟨θ2, b0, b1, x2, y2⟩ := mem_seg hz2
  obtain ⟨hY1a, hY1b, hT1⟩ := h1
  obtain ⟨hY2a, hY2b, hT2⟩ := h2
  rw [pos_y hY1a hY1b] at x1 y1
  rw [pos_y hY2a hY2b] at x2 y2
  have hb1 := Y1.2.isLt
  have hb2 := Y2.2.isLt
  have hm : 0 < m := by omega
  rcases hT1 with ⟨c1, d1⟩ | ⟨c1, d1⟩ <;> rcases hT2 with ⟨c2, d2⟩ | ⟨c2, d2⟩
  · rw [pos_v c1 d1] at x1 y1
    rw [pos_v c2 d2] at x2 y2
    dsimp only at x1 y1 x2 y2
    have hθ : θ1 = θ2 := by linarith
    subst hθ
    have hmul : (1 - θ1) * ((((Y1.2 : ℕ) + m * (Y1.1 : ℕ) : ℕ) : ℝ) -
        (((Y2.2 : ℕ) + m * (Y2.1 : ℕ) : ℕ) : ℝ)) = 0 := by linear_combination x2 - x1
    rcases mul_eq_zero.1 hmul with h | h
    · linarith
    · have hX : (((Y1.2 : ℕ) + m * (Y1.1 : ℕ) : ℕ) : ℝ) =
          (((Y2.2 : ℕ) + m * (Y2.1 : ℕ) : ℕ) : ℝ) := by linarith
      have hX' := nat_inj hb1 hb2 (by exact_mod_cast hX)
      exact hne ⟨Prod.ext (Fin.ext hX'.1) (Fin.ext hX'.2),
        Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  · rw [pos_v c1 d1] at y1
    have c2' : (T2.1 : ℕ) ≠ 0 := by rw [c2]; exact hY2a
    rw [pos_w c2' d2] at y2
    dsimp only at y1 y2
    linarith
  · rw [pos_v c2 d2] at y2
    have c1' : (T1.1 : ℕ) ≠ 0 := by rw [c1]; exact hY1a
    rw [pos_w c1' d1] at y1
    dsimp only at y1 y2
    linarith
  · have c1' : (T1.1 : ℕ) ≠ 0 := by rw [c1]; exact hY1a
    have c2' : (T2.1 : ℕ) ≠ 0 := by rw [c2]; exact hY2a
    rw [pos_w c1' d1, c1] at x1 y1
    rw [pos_w c2' d2, c2] at x2 y2
    dsimp only at x1 y1 x2 y2
    have hθ : θ1 = θ2 := by linarith
    subst hθ
    have s0 : 0 < 1 - θ1 := by linarith
    rcases lt_trichotomy (Y1.1 : ℕ) (Y2.1 : ℕ) with hlt | heq | hgt
    · have hX : (Y1.2 : ℕ) + m * (Y1.1 : ℕ) < (Y2.2 : ℕ) + m * (Y2.1 : ℕ) := by
        have := nat_lt (a' := (Y2.1 : ℕ)) hb1 hlt
        omega
      have hQ : m * (Y1.1 : ℕ) < m * (Y2.1 : ℕ) := Nat.mul_lt_mul_of_pos_left hlt hm
      have hX' : (((Y1.2 : ℕ) + m * (Y1.1 : ℕ) : ℕ) : ℝ) <
          (((Y2.2 : ℕ) + m * (Y2.1 : ℕ) : ℕ) : ℝ) := by exact_mod_cast hX
      have hQ' : ((m * (Y1.1 : ℕ) : ℕ) : ℝ) < ((m * (Y2.1 : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast hQ
      nlinarith [mul_lt_mul_of_pos_left hX' s0, mul_lt_mul_of_pos_left hQ' a0]
    · have hQ : ((m * (Y1.1 : ℕ) : ℕ) : ℝ) = ((m * (Y2.1 : ℕ) : ℕ) : ℝ) := by rw [heq]
      have hmul : (1 - θ1) * ((((Y1.2 : ℕ) + m * (Y1.1 : ℕ) : ℕ) : ℝ) -
          (((Y2.2 : ℕ) + m * (Y2.1 : ℕ) : ℕ) : ℝ)) = 0 := by
        rw [hQ] at x1
        linear_combination x2 - x1
      rcases mul_eq_zero.1 hmul with h | h
      · linarith
      · have hX : (((Y1.2 : ℕ) + m * (Y1.1 : ℕ) : ℕ) : ℝ) =
            (((Y2.2 : ℕ) + m * (Y2.1 : ℕ) : ℕ) : ℝ) := by linarith
        have hX' := nat_inj hb1 hb2 (by exact_mod_cast hX)
        have hY : Y1 = Y2 := Prod.ext (Fin.ext hX'.1) (Fin.ext hX'.2)
        refine hne ⟨hY, Prod.ext ?_ (Fin.ext (by omega))⟩
        rw [c1, c2, hY]
    · have hX : (Y2.2 : ℕ) + m * (Y2.1 : ℕ) < (Y1.2 : ℕ) + m * (Y1.1 : ℕ) := by
        have := nat_lt (a' := (Y1.1 : ℕ)) hb2 hgt
        omega
      have hQ : m * (Y2.1 : ℕ) < m * (Y1.1 : ℕ) := Nat.mul_lt_mul_of_pos_left hgt hm
      have hX' : (((Y2.2 : ℕ) + m * (Y2.1 : ℕ) : ℕ) : ℝ) <
          (((Y1.2 : ℕ) + m * (Y1.1 : ℕ) : ℕ) : ℝ) := by exact_mod_cast hX
      have hQ' : ((m * (Y2.1 : ℕ) : ℕ) : ℝ) < ((m * (Y1.1 : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast hQ
      nlinarith [mul_lt_mul_of_pos_left hX' s0, mul_lt_mul_of_pos_left hQ' a0]

lemma orient {m : ℕ} {U V : Fin m × Fin m} (h : (G' m).Adj U V) :
    ∃ Y T, R m Y T ∧ s(U, V) = s(Y, T) ∧
      openSegment ℝ (pos m U) (pos m V) = openSegment ℝ (pos m Y) (pos m T) := by
  rw [G', SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact ⟨U, V, h, rfl, rfl⟩
  · exact ⟨V, U, h, Sym2.eq_swap, openSegment_symm _ _ _⟩

/-- The graph transported to `Fin (m * m)`. -/
def Gn (m : ℕ) : SimpleGraph (Fin (m * m)) := (G' m).comap finProdFinEquiv.symm

lemma planar (m : ℕ) : IsPlanar (Gn m) := by
  refine ⟨fun x => pos m (finProdFinEquiv.symm x),
    (pos_inj m).comp finProdFinEquiv.symm.injective, ?_, ?_⟩
  · intro u v w huv
    have huv' : (G' m).Adj (finProdFinEquiv.symm u) (finProdFinEquiv.symm v) := huv
    obtain ⟨Y, T, hR, -, hseg⟩ := orient huv'
    show pos m (finProdFinEquiv.symm w) ∉
      openSegment ℝ (pos m (finProdFinEquiv.symm u)) (pos m (finProdFinEquiv.symm v))
    rw [hseg]
    exact noV hR _
  · intro u v a b huv hab hne
    have huv' : (G' m).Adj (finProdFinEquiv.symm u) (finProdFinEquiv.symm v) := huv
    have hab' : (G' m).Adj (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := hab
    obtain ⟨Y1, T1, hR1, hs1, hseg1⟩ := orient huv'
    obtain ⟨Y2, T2, hR2, hs2, hseg2⟩ := orient hab'
    show Disjoint
      (openSegment ℝ (pos m (finProdFinEquiv.symm u)) (pos m (finProdFinEquiv.symm v)))
      (openSegment ℝ (pos m (finProdFinEquiv.symm a)) (pos m (finProdFinEquiv.symm b)))
    rw [hseg1, hseg2]
    apply disj hR1 hR2
    rintro ⟨rfl, rfl⟩
    apply hne
    have h3 : s(finProdFinEquiv.symm u, finProdFinEquiv.symm v) =
        s(finProdFinEquiv.symm a, finProdFinEquiv.symm b) := hs1.trans hs2.symm
    rw [Sym2.eq_iff] at h3 ⊢
    have hi : Function.Injective (finProdFinEquiv.symm : Fin (m * m) ≃ Fin m × Fin m) :=
      Equiv.injective _
    rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
    · exact Or.inl ⟨hi h3a, hi h3b⟩
    · exact Or.inr ⟨hi h3a, hi h3b⟩

/-- The six-vertex path `y(a1,b') - w(a1) - y(a1,b) - v - y(a2,c) - w(a2)`. -/
def Pth (t : ℕ) (ι : Fin t × Fin t × Fin t × Fin t × Fin t) :
    Fin 6 → Fin (2 * t + 1) × Fin (2 * t + 1) :=
  ![(⟨(ι.1 : ℕ) + 1, by have := ι.1.isLt; omega⟩,
      ⟨t + 1 + (ι.2.2.2.1 : ℕ), by have := ι.2.2.2.1.isLt; omega⟩),
    (⟨(ι.1 : ℕ) + 1, by have := ι.1.isLt; omega⟩, ⟨0, by omega⟩),
    (⟨(ι.1 : ℕ) + 1, by have := ι.1.isLt; omega⟩,
      ⟨(ι.2.2.1 : ℕ) + 1, by have := ι.2.2.1.isLt; omega⟩),
    (⟨0, by omega⟩, ⟨0, by omega⟩),
    (⟨t + 1 + (ι.2.1 : ℕ), by have := ι.2.1.isLt; omega⟩,
      ⟨(ι.2.2.2.2 : ℕ) + 1, by have := ι.2.2.2.2.isLt; omega⟩),
    (⟨t + 1 + (ι.2.1 : ℕ), by have := ι.2.1.isLt; omega⟩, ⟨0, by omega⟩)]

lemma Pth_inj (t : ℕ) (ι : Fin t × Fin t × Fin t × Fin t × Fin t) :
    Function.Injective (Pth t ι) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := ι
  have := i1.isLt
  have := i2.isLt
  have := i3.isLt
  have := i4.isLt
  have := i5.isLt
  intro k l hkl
  fin_cases k <;> fin_cases l <;> simp [Pth, Prod.ext_iff, Fin.ext_iff] at hkl ⊢ <;> omega

lemma isPath (t : ℕ) (ι : Fin t × Fin t × Fin t × Fin t × Fin t) :
    IsVertexPath (Gn (2 * t + 1)) (fun k => finProdFinEquiv (Pth t ι k)) := by
  refine ⟨finProdFinEquiv.injective.comp (Pth_inj t ι), ?_⟩
  intro i hi
  show (G' (2 * t + 1)).Adj (finProdFinEquiv.symm (finProdFinEquiv _))
    (finProdFinEquiv.symm (finProdFinEquiv _))
  simp only [Equiv.symm_apply_apply]
  obtain ⟨i1, i2, i3, i4, i5⟩ := ι
  have := i1.isLt
  have := i2.isLt
  have := i3.isLt
  have := i4.isLt
  have := i5.isLt
  rw [G', SimpleGraph.fromRel_adj]
  have hi' : i < 5 := by omega
  interval_cases i <;> simp [R, Pth, Prod.ext_iff, Fin.ext_iff]

/-- Position pairs of the path that pin down three of its five parameters. -/
def goods : Finset (Fin 6 × Fin 6) := {(2, 0), (2, 4), (0, 4), (2, 5), (0, 5), (1, 4)}

lemma comb : ∀ S : Finset (Fin 6), 4 ≤ S.card → ∃ g ∈ goods, g.1 ∈ S ∧ g.2 ∈ S := by
  decide

/-- The two parameters a good pair leaves open. -/
def rr {t : ℕ} (g : Fin 6 × Fin 6) (ι : Fin t × Fin t × Fin t × Fin t × Fin t) : Fin t × Fin t :=
  if g = (2, 0) then (ι.2.1, ι.2.2.2.2)
  else if g = (2, 4) then (ι.2.2.2.1, ι.2.2.2.1)
  else if g = (0, 4) then (ι.2.2.1, ι.2.2.1)
  else if g = (2, 5) then (ι.2.2.2.1, ι.2.2.2.2)
  else if g = (0, 5) then (ι.2.2.1, ι.2.2.2.2)
  else (ι.2.2.1, ι.2.2.2.1)

end OMA.P_mo_325977

open OMA.P_mo_325977 OMA.S_mo_325977 in
theorem OMA.solution : type_of% @OMA.S_mo_325977.main := by
  intro H
  obtain ⟨C, N, hCN⟩ := H 4 (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = 864 * C + N + 1 := ⟨_, rfl⟩
  have hN : N ≤ (2 * t + 1) * (2 * t + 1) := by nlinarith
  obtain ⟨F, hFcard, hF4, hFhit⟩ := hCN _ hN (Gn (2 * t + 1)) (planar _)
  have hFhit' : ∀ p : Fin 6 → Fin ((2 * t + 1) * (2 * t + 1)), IsVertexPath (Gn (2 * t + 1)) p →
      ∃ Q ∈ F, Q ⊆ Finset.univ.image p := hFhit
  have hit : ∀ ι : Fin t × Fin t × Fin t × Fin t × Fin t,
      ∃ Q ∈ F, Q ⊆ Finset.univ.image (fun k => finProdFinEquiv (Pth t ι k)) :=
    fun ι => hFhit' _ (isPath t ι)
  choose Q hQF hQsub using hit
  have hg : ∀ ι, ∃ g ∈ goods, finProdFinEquiv (Pth t ι g.1) ∈ Q ι ∧
      finProdFinEquiv (Pth t ι g.2) ∈ Q ι := by
    intro ι
    have hcard : 4 ≤ (Finset.univ.filter
        (fun k => finProdFinEquiv (Pth t ι k) ∈ Q ι)).card := by
      rw [← hF4 _ (hQF ι)]
      calc (Q ι).card ≤ ((Finset.univ.filter
            (fun k => finProdFinEquiv (Pth t ι k) ∈ Q ι)).image
              (fun k => finProdFinEquiv (Pth t ι k))).card := by
            apply Finset.card_le_card
            intro x hx
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hQsub ι hx)
            exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
        _ ≤ _ := Finset.card_image_le
    obtain ⟨g, hg, h1, h2⟩ := comb _ hcard
    exact ⟨g, hg, (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
  choose g hgood hg1 hg2 using hg
  let Φ := fun ι : Fin t × Fin t × Fin t × Fin t × Fin t =>
    (((finProdFinEquiv (Pth t ι (g ι).1), finProdFinEquiv (Pth t ι (g ι).2)), g ι), rr (g ι) ι)
  have hΦinj : Function.Injective Φ := by
    rintro ⟨i1, i2, i3, i4, i5⟩ ⟨j1, j2, j3, j4, j5⟩ hΦ
    simp only [Φ, Prod.mk.injEq] at hΦ
    obtain ⟨⟨⟨e1, e2⟩, eg⟩, er⟩ := hΦ
    rw [← eg] at e1 e2 er
    have hm := hgood (i1, i2, i3, i4, i5)
    simp only [goods, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm | hm | hm | hm <;> rw [hm] at e1 e2 er <;>
      simp [Pth, rr, Prod.ext_iff, Fin.ext_iff] at e1 e2 er <;>
      simp only [Prod.mk.injEq, Fin.ext_iff] <;> omega
  have hΦmem : ∀ ι, Φ ι ∈ ((F.biUnion (fun Q => Q ×ˢ Q)) ×ˢ goods) ×ˢ
      (Finset.univ : Finset (Fin t × Fin t)) := by
    intro ι
    simp only [Φ, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, and_true]
    exact ⟨⟨Q ι, hQF ι, hg1 ι, hg2 ι⟩, hgood ι⟩
  have hsub : Finset.univ.image Φ ⊆ ((F.biUnion (fun Q => Q ×ˢ Q)) ×ˢ goods) ×ˢ
      (Finset.univ : Finset (Fin t × Fin t)) := by
    intro x hx
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hx
    exact hΦmem ι
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hΦinj, Finset.card_univ, Finset.card_product,
    Finset.card_product, Finset.card_univ] at hc1
  have hgoods : goods.card = 6 := by decide
  have hA : (F.biUnion (fun Q => Q ×ˢ Q)).card ≤ 16 * F.card := by
    calc (F.biUnion (fun Q => Q ×ˢ Q)).card ≤ ∑ Q ∈ F, (Q ×ˢ Q).card := Finset.card_biUnion_le
      _ = ∑ Q ∈ F, 16 := Finset.sum_congr rfl (fun Q hQ => by
          rw [Finset.card_product, hF4 Q hQ])
      _ = 16 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  simp only [Fintype.card_prod, Fintype.card_fin, hgoods] at hc1
  have key : t * (t * (t * (t * t))) ≤ 96 * C * ((2 * t + 1) * (2 * t + 1)) * (t * t) := by
    calc t * (t * (t * (t * t))) ≤ (F.biUnion (fun Q => Q ×ˢ Q)).card * 6 * (t * t) := hc1
      _ ≤ 16 * F.card * 6 * (t * t) := by gcongr
      _ ≤ 16 * (C * ((2 * t + 1) * (2 * t + 1))) * 6 * (t * t) := by gcongr
      _ = 96 * C * ((2 * t + 1) * (2 * t + 1)) * (t * t) := by ring
  have hC : 864 * C < t := by omega
  have h1 : 1 ≤ t := by omega
  have h9 : (2 * t + 1) * (2 * t + 1) ≤ 9 * (t * t) := by nlinarith
  have h2 : 96 * C * ((2 * t + 1) * (2 * t + 1)) * (t * t) ≤ 864 * C * (t * t * (t * t)) := by
    calc 96 * C * ((2 * t + 1) * (2 * t + 1)) * (t * t) ≤ 96 * C * (9 * (t * t)) * (t * t) := by
          gcongr
      _ = 864 * C * (t * t * (t * t)) := by ring
  have h3 : 864 * C * (t * t * (t * t)) < t * (t * t * (t * t)) :=
    Nat.mul_lt_mul_of_pos_right hC (by positivity)
  have h4 : t * (t * (t * (t * t))) = t * (t * t * (t * t)) := by ring
  omega
