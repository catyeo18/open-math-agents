import OMAReductions.R_oeis_a003313_R1

-- Step oeis-a003313.R1.H1
-- Credit: @KOTATOYADA

open OMA.S_oeis_a003313

-- A search state lists the previously obtained values, newest first.
private def sums (l : List ℕ) : List ℕ :=
  (l.flatMap fun x => l.map fun y => x + y).eraseDups

private theorem mem_sums {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) :
    x + y ∈ sums l := by
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)

private def states : ℕ → List (List ℕ)
  | 0 => [[1]]
  | k + 1 => (states k).flatMap fun l => (sums l).map fun x => x :: l

private theorem chain_prefix {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c)
    (k : ℕ) (hk : k ≤ r) :
    ∃ l ∈ states k, l.headD 0 = c k ∧ ∀ j ≤ k, c j ∈ l := by
  induction k with
  | zero =>
    refine ⟨[1], by decide, ?_, ?_⟩
    · simpa using h.1.symm
    · intro j hj
      have : j = 0 := by omega
      subst j
      simp [h.1]
  | succ k ih =>
    obtain ⟨l, hl, _, hall⟩ := ih (by omega)
    obtain ⟨a, ha, b, hb, hab⟩ := h.2.2 (k + 1) (by omega) hk
    have hs : c (k + 1) ∈ sums l := hab ▸ mem_sums (hall a (by omega)) (hall b (by omega))
    refine ⟨c (k + 1) :: l, ?_, rfl, ?_⟩
    · exact List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨_, hs, rfl⟩⟩
    · intro j hj
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact List.mem_cons_of_mem _ (hall j (by omega))
      · have : j = k + 1 := by omega
        subst j
        exact List.mem_cons_self

-- For a chain of length d the table lists every prohibited endpoint in 0..31.
private def forbidden (d : ℕ) : List ℕ := (#[[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31], [31]] : Array (List ℕ))[d]!

private def verify (d : ℕ) : ℕ → List ℕ → Bool
  | 0, l => !(forbidden d).contains (l.headD 0)
  | f + 1, l => !(forbidden d).contains (l.headD 0) &&
      (sums l).all (fun x => verify (d + 1) f (x :: l))

private theorem follow {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c)
    (steps : ℕ) (d f : ℕ) (l : List ℕ) (hd : d + steps ≤ r) (hf : steps ≤ f)
    (hhead : l.headD 0 = c d) (hall : ∀ j ≤ d, c j ∈ l) (hv : verify d f l = true) :
    c (d + steps) ∉ forbidden (d + steps) := by
  induction steps generalizing d f l with
  | zero =>
    have hn : (!(forbidden d).contains (l.headD 0)) = true := by
      cases f with
      | zero => exact hv
      | succ f => exact (Bool.and_eq_true_iff.mp hv).1
    rw [hhead] at hn
    simpa using hn
  | succ steps ih =>
    obtain ⟨a, ha, b, hb, he⟩ := h.2.2 (d + 1) (by omega) (by omega)
    have hx : c (d + 1) ∈ sums l := he ▸ mem_sums (hall a (by omega)) (hall b (by omega))
    cases f with
    | zero => omega
    | succ f =>
      have hchild : verify (d + 1) f (c (d + 1) :: l) = true :=
        List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).2 _ hx
      have hmem (j : ℕ) (hj : j ≤ d + 1) : c j ∈ c (d + 1) :: l := by
        by_cases heq : j = d + 1
        · subst j
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hall j (by omega))
      rw [show d + (steps + 1) = (d + 1) + steps by omega]
      exact ih (d + 1) f (c (d + 1) :: l) (by omega) (by omega) rfl hmem hchild

private theorem checkedShort : verify 0 2 [1] = true := by decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked0 : verify 3 3 [2, 2, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked1 : verify 3 3 [3, 2, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked2 : verify 3 3 [4, 2, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked3 : verify 3 3 [2, 3, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked4 : verify 3 3 [3, 3, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked5 : verify 3 3 [4, 3, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked6 : verify 3 3 [5, 3, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked7 : verify 3 3 [6, 3, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked8 : verify 3 3 [2, 4, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked9 : verify 3 3 [3, 4, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked10 : verify 3 3 [4, 4, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked11 : verify 3 3 [5, 4, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked12 : verify 3 3 [6, 4, 2, 1] = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem checked13 : verify 3 3 [8, 4, 2, 1] = true := by
  decide +kernel

private def explicit : List (List Nat) := [[2, 2, 2, 1], [3, 2, 2, 1], [4, 2, 2, 1], [2, 3, 2, 1], [3, 3, 2, 1], [4, 3, 2, 1], [5, 3, 2, 1], [6, 3, 2, 1], [2, 4, 2, 1], [3, 4, 2, 1], [4, 4, 2, 1], [5, 4, 2, 1], [6, 4, 2, 1], [8, 4, 2, 1]]

private theorem checkedLong (l : List Nat) (hl : l ∈ states 3) : verify 3 3 l = true := by
  have hs : (states 3).all (fun x => explicit.contains x) = true := by decide +kernel
  have hex : l ∈ explicit := List.contains_iff_mem.mp (List.all_eq_true.mp hs l hl)
  have hall : ∀ s ∈ explicit, verify 3 3 s = true := by
    unfold explicit
    simp only [List.forall_mem_cons]
    exact ⟨checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, List.forall_mem_nil _⟩
  exact hall l hex

private theorem bound_table :
    ∀ (d : Fin 7) (n : Fin 32), n.val ∉ forbidden d.val →
      Nat.log 2 n.val + Nat.clog 2 (binaryWeight n.val) ≤ d.val := by
  decide +kernel

private theorem bound_max :
    ∀ n : Fin 32, Nat.log 2 n.val + Nat.clog 2 (binaryWeight n.val) ≤ 7 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a003313_R1.H1 := by
  intro n _ hn r c h
  let x : Fin 32 := ⟨n, by omega⟩
  by_cases hr : r ≤ 6
  · have good : c r ∉ forbidden r := by
      by_cases hs : r ≤ 2
      · simpa using follow h r 0 2 [1] (by omega) hs h.1.symm
          (fun j hj => by
            have : j = 0 := by omega
            subst j
            simp [h.1]) checkedShort
      · obtain ⟨l, hl, he, hm⟩ := chain_prefix h 3 (by omega)
        have hsum : 3 + (r - 3) = r := by omega
        simpa only [hsum] using follow h (r - 3) 3 3 l (by omega)
          (by omega) he hm (checkedLong l hl)
    exact bound_table ⟨r, by omega⟩ x (h.2.1 ▸ good)
  · exact (bound_max x).trans (by omega)
