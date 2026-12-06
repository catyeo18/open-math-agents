import OMAStatements.S_mse_2494916
import Mathlib

def OMA.W2494916 : List (OMA.S_mse_2494916.P × OMA.S_mse_2494916.P) := [
  (⟨![0,1,2,3,4], ![0,1,2,3,4], by decide, by decide⟩, ⟨![0,1,2,3,4], ![0,1,2,3,4], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![0,2,1,4,3], ![0,2,1,4,3], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![0,3,1,2,4], ![0,2,3,1,4], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![0,4,1,3,2], ![0,2,4,3,1], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![1,0,2,4,3], ![1,0,2,4,3], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![1,2,0,3,4], ![2,0,1,3,4], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![1,3,0,4,2], ![2,0,4,1,3], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![1,4,0,2,3], ![2,0,3,4,1], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![2,0,1,3,4], ![1,2,0,3,4], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![2,1,0,4,3], ![2,1,0,4,3], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![2,3,0,1,4], ![2,3,0,1,4], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![2,4,0,3,1], ![2,4,0,3,1], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![3,0,1,4,2], ![1,2,4,0,3], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![3,1,0,2,4], ![2,1,3,0,4], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![3,2,0,4,1], ![2,4,1,0,3], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![3,4,0,1,2], ![2,3,4,0,1], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![4,0,1,2,3], ![1,2,3,4,0], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![4,1,0,3,2], ![2,1,4,3,0], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![4,2,0,1,3], ![2,3,1,4,0], by decide, by decide⟩),
  (⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩, ⟨![4,3,0,2,1], ![2,4,3,1,0], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![1,0,2,4,3], ![1,0,2,4,3], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![1,2,0,3,4], ![2,0,1,3,4], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![1,3,0,4,2], ![2,0,4,1,3], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![1,4,0,2,3], ![2,0,3,4,1], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![2,0,1,3,4], ![1,2,0,3,4], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![2,3,0,1,4], ![2,3,0,1,4], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![2,4,0,3,1], ![2,4,0,3,1], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![3,0,1,4,2], ![1,2,4,0,3], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![3,2,0,4,1], ![2,4,1,0,3], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![3,4,0,1,2], ![2,3,4,0,1], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![4,0,1,2,3], ![1,2,3,4,0], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![4,2,0,1,3], ![2,3,1,4,0], by decide, by decide⟩),
  (⟨![0,1,4,2,3], ![0,1,3,4,2], by decide, by decide⟩, ⟨![4,3,0,2,1], ![2,4,3,1,0], by decide, by decide⟩),
  (⟨![0,2,1,4,3], ![0,2,1,4,3], by decide, by decide⟩, ⟨![1,0,2,4,3], ![1,0,2,4,3], by decide, by decide⟩),
  (⟨![0,2,1,4,3], ![0,2,1,4,3], by decide, by decide⟩, ⟨![1,0,3,2,4], ![1,0,3,2,4], by decide, by decide⟩),
  (⟨![0,2,1,4,3], ![0,2,1,4,3], by decide, by decide⟩, ⟨![1,0,4,3,2], ![1,0,4,3,2], by decide, by decide⟩),
  (⟨![0,2,1,4,3], ![0,2,1,4,3], by decide, by decide⟩, ⟨![2,0,1,3,4], ![1,2,0,3,4], by decide, by decide⟩),
  (⟨![0,2,1,4,3], ![0,2,1,4,3], by decide, by decide⟩, ⟨![2,0,3,4,1], ![1,4,0,2,3], by decide, by decide⟩),
  (⟨![0,2,1,4,3], ![0,2,1,4,3], by decide, by decide⟩, ⟨![2,0,4,1,3], ![1,3,0,4,2], by decide, by decide⟩),
  (⟨![0,2,3,1,4], ![0,3,1,2,4], by decide, by decide⟩, ⟨![1,0,2,4,3], ![1,0,2,4,3], by decide, by decide⟩),
  (⟨![0,2,3,1,4], ![0,3,1,2,4], by decide, by decide⟩, ⟨![1,0,3,2,4], ![1,0,3,2,4], by decide, by decide⟩),
  (⟨![0,2,3,1,4], ![0,3,1,2,4], by decide, by decide⟩, ⟨![2,0,1,3,4], ![1,2,0,3,4], by decide, by decide⟩),
  (⟨![0,2,3,1,4], ![0,3,1,2,4], by decide, by decide⟩, ⟨![2,0,4,1,3], ![1,3,0,4,2], by decide, by decide⟩),
  (⟨![0,2,3,1,4], ![0,3,1,2,4], by decide, by decide⟩, ⟨![3,0,2,1,4], ![1,3,2,0,4], by decide, by decide⟩),
  (⟨![0,2,3,1,4], ![0,3,1,2,4], by decide, by decide⟩, ⟨![4,0,1,2,3], ![1,2,3,4,0], by decide, by decide⟩),
  (⟨![0,2,4,3,1], ![0,4,1,3,2], by decide, by decide⟩, ⟨![1,0,2,4,3], ![1,0,2,4,3], by decide, by decide⟩),
  (⟨![0,2,4,3,1], ![0,4,1,3,2], by decide, by decide⟩, ⟨![1,0,4,3,2], ![1,0,4,3,2], by decide, by decide⟩),
  (⟨![0,2,4,3,1], ![0,4,1,3,2], by decide, by decide⟩, ⟨![2,0,1,3,4], ![1,2,0,3,4], by decide, by decide⟩),
  (⟨![0,2,4,3,1], ![0,4,1,3,2], by decide, by decide⟩, ⟨![2,0,3,4,1], ![1,4,0,2,3], by decide, by decide⟩),
  (⟨![0,2,4,3,1], ![0,4,1,3,2], by decide, by decide⟩, ⟨![3,0,1,4,2], ![1,2,4,0,3], by decide, by decide⟩),
  (⟨![0,2,4,3,1], ![0,4,1,3,2], by decide, by decide⟩, ⟨![4,0,2,3,1], ![1,4,2,3,0], by decide, by decide⟩),
  (⟨![0,3,1,2,4], ![0,2,3,1,4], by decide, by decide⟩, ⟨![2,0,3,4,1], ![1,4,0,2,3], by decide, by decide⟩),
  (⟨![0,3,1,2,4], ![0,2,3,1,4], by decide, by decide⟩, ⟨![3,0,4,2,1], ![1,4,3,0,2], by decide, by decide⟩),
  (⟨![0,3,1,2,4], ![0,2,3,1,4], by decide, by decide⟩, ⟨![4,0,2,3,1], ![1,4,2,3,0], by decide, by decide⟩),
  (⟨![0,3,2,4,1], ![0,4,2,1,3], by decide, by decide⟩, ⟨![1,0,2,4,3], ![1,0,2,4,3], by decide, by decide⟩),
  (⟨![0,3,2,4,1], ![0,4,2,1,3], by decide, by decide⟩, ⟨![3,0,2,1,4], ![1,3,2,0,4], by decide, by decide⟩),
  (⟨![0,3,2,4,1], ![0,4,2,1,3], by decide, by decide⟩, ⟨![4,0,2,3,1], ![1,4,2,3,0], by decide, by decide⟩),
  (⟨![0,4,1,3,2], ![0,2,4,3,1], by decide, by decide⟩, ⟨![2,0,4,1,3], ![1,3,0,4,2], by decide, by decide⟩),
  (⟨![0,4,1,3,2], ![0,2,4,3,1], by decide, by decide⟩, ⟨![3,0,2,1,4], ![1,3,2,0,4], by decide, by decide⟩),
  (⟨![0,4,1,3,2], ![0,2,4,3,1], by decide, by decide⟩, ⟨![4,0,3,1,2], ![1,3,4,2,0], by decide, by decide⟩)]
set_option maxRecDepth 100000 in
theorem OMA.key2494916 : ∀ g : OMA.S_mse_2494916.P, Equiv.Perm.sign g = 1 → ∃ ab ∈ OMA.W2494916, ab.1*ab.2*ab.1⁻¹*ab.2⁻¹ = g := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.keyS2494916 : ∀ ab ∈ OMA.W2494916, Equiv.Perm.sign ab.1 = 1 ∧ Equiv.Perm.sign ab.2 = 1 := by
  decide +kernel
theorem OMA.solution : type_of% @OMA.S_mse_2494916.main := by
  intro g hg
  obtain ⟨ab, hab, h⟩ := OMA.key2494916 g hg
  exact ⟨ab.1, ab.2, (OMA.keyS2494916 ab hab).1, (OMA.keyS2494916 ab hab).2, h⟩
