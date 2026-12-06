import OMAStatements.S_mo_279072
import Mathlib

open scoped TensorProduct

namespace OMA.D279
open OMA.S_mo_279072

def P11 : Nat.Partition 2 := ⟨{1, 1}, by intro i hi; simp at hi; omega, by decide⟩
def P2 : Nat.Partition 2 := ⟨{2}, by intro i hi; simp at hi; omega, by decide⟩

theorem hP11_0 : height P11 0 = 2 := by decide
theorem hP11_1 : height P11 1 = 0 := by decide
theorem hP2_0 : height P2 0 = 1 := by decide
theorem hP2_1 : height P2 1 = 1 := by decide

theorem sortP11 : P11.parts.sort (fun i j : ℕ => j ≤ i) = [1, 1] := by
  have h : ((P11.parts.sort (fun i j : ℕ => j ≤ i) : List ℕ) : Multiset ℕ) =
      ((List.replicate 2 1 : List ℕ) : Multiset ℕ) := by
    rw [Multiset.sort_eq]; rfl
  exact List.perm_replicate.1 (Multiset.coe_eq_coe.1 h)

theorem sortP2 : P2.parts.sort (fun i j : ℕ => j ≤ i) = [2] := by
  have h : ((P2.parts.sort (fun i j : ℕ => j ≤ i) : List ℕ) : Multiset ℕ) =
      ((List.replicate 1 2 : List ℕ) : Multiset ℕ) := by
    rw [Multiset.sort_eq]; rfl
  exact List.perm_replicate.1 (Multiset.coe_eq_coe.1 h)

theorem before_P : before P11 P2 := by
  unfold before; rw [sortP11, sortP2]; decide

section
variable {A : Type*} [CommRing A]
theorem det_two {k : ℕ} (hk : k = 2) (M : Matrix (Fin k) (Fin k) A) :
    M.det = M ⟨0, by omega⟩ ⟨0, by omega⟩ * M ⟨1, by omega⟩ ⟨1, by omega⟩ -
      M ⟨0, by omega⟩ ⟨1, by omega⟩ * M ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  subst hk; exact Matrix.det_fin_two M
theorem det_one {k : ℕ} (hk : k = 1) (M : Matrix (Fin k) (Fin k) A) :
    M.det = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  subst hk; exact Matrix.det_fin_one M
theorem det_zero {k : ℕ} (hk : k = 0) (M : Matrix (Fin k) (Fin k) A) : M.det = 1 := by
  subst hk; exact Matrix.det_fin_zero
end

section
variable (F G : Type) [AddCommGroup F] [AddCommGroup G] [Module ℚ F] [Module ℚ G]

theorem bidet_P2 (x y : F) (u v : G) :
    bidet ℚ (shape := P2) (fun a => if a.1 = 0 then x else y)
        (fun a => if a.1 = 0 then u else v) =
      SymmetricAlgebra.ι ℚ (F ⊗[ℚ] G) (x ⊗ₜ u) * SymmetricAlgebra.ι ℚ (F ⊗[ℚ] G) (y ⊗ₜ v) := by
  unfold bidet
  rw [Fin.prod_univ_two, det_one hP2_0, det_one hP2_1]
  simp

theorem mem_P11 (f : Tableau P11 F) (g : Tableau P11 G) :
    bidet ℚ f g ∈ filtration ℚ (before P11) F G := by
  have h0 : 0 < height P11 0 := by rw [hP11_0]; omega
  have h1 : 1 < height P11 0 := by rw [hP11_0]; omega
  have key : bidet ℚ f g =
      bidet ℚ (shape := P2) (fun a => if a.1 = 0 then f ⟨0, ⟨0, h0⟩⟩ else f ⟨0, ⟨1, h1⟩⟩)
        (fun a => if a.1 = 0 then g ⟨0, ⟨0, h0⟩⟩ else g ⟨0, ⟨1, h1⟩⟩) -
      bidet ℚ (shape := P2) (fun a => if a.1 = 0 then f ⟨0, ⟨0, h0⟩⟩ else f ⟨0, ⟨1, h1⟩⟩)
        (fun a => if a.1 = 0 then g ⟨0, ⟨1, h1⟩⟩ else g ⟨0, ⟨0, h0⟩⟩) := by
    rw [bidet_P2, bidet_P2]
    unfold bidet
    rw [Fin.prod_univ_two, det_two hP11_0, det_zero hP11_1]
    simp
  rw [key]
  apply Submodule.sub_mem <;> apply Submodule.subset_span <;> exact ⟨P2, before_P, _, _, rfl⟩

theorem M_le : filtration ℚ (fun s => P11 = s ∨ before P11 s) F G ≤
    filtration ℚ (before P11) F G := by
  apply Submodule.span_le.2
  rintro x ⟨s, hs | hs, f, g, rfl⟩
  · subst hs; exact mem_P11 F G f g
  · exact Submodule.subset_span ⟨s, hs, f, g, rfl⟩
end

abbrev V := Fin 2 → ℚ


noncomputable def Lk (k : ℕ) : V →ₗ[ℚ] (Fin k → ℚ) :=
  LinearMap.pi fun b => if h : b.val < 2 then LinearMap.proj ⟨b.val, h⟩ else 0

noncomputable def phi (k : ℕ) : ⋀[ℚ]^k V →ₗ[ℚ] ℚ :=
  exteriorPower.alternatingMapLinearEquiv ((Matrix.detRowAlternating).compLinearMap (Lk k))

theorem phi_ι (k : ℕ) (v : Fin k → V) :
    phi k (exteriorPower.ιMulti ℚ k v) = Matrix.det (Matrix.of fun a b => Lk k (v a) b) := by
  unfold phi; rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

noncomputable def Lam : ColumnTensor ℚ P11 V →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap (fun j => phi (height P11 j)))

theorem Lam_ct (t : Tableau P11 V) : Lam (columnTensor ℚ t) =
    ∏ j : Fin 2, Matrix.det (Matrix.of fun a b => Lk (height P11 j) (t ⟨j, a⟩) b) := by
  unfold Lam columnTensor; rw [PiTensorProduct.lift.tprod]; simp [phi_ι]

theorem empty_of_zero : ∀ (k : ℕ) (_ : k = 0) (J : Finset (Fin k)), J = ∅ := by
  rintro k rfl J; exact Subsingleton.elim _ _

theorem rel_le : relations ℚ P11 V ≤ LinearMap.ker Lam := by
  apply Submodule.span_le.2
  rintro x ⟨t, i, j, hij, J, rfl⟩
  fin_cases i <;> fin_cases j <;> simp at hij
  have hJ : J = ∅ := empty_of_zero _ (by decide) J
  subst hJ
  have hex : exchange t 0 1 ∅ ∅ = t := by
    funext a; unfold exchange; simp
  simp [hex]

def t0 : Tableau P11 V := fun a => fun c => if c.val = a.2.val then 1 else 0

theorem Lam_t0 : Lam (columnTensor ℚ t0) = 1 := by
  rw [Lam_ct]
  apply Finset.prod_eq_one
  intro j _
  have hj : height P11 j ≤ 2 := by fin_cases j <;> decide
  have : (Matrix.of fun a b => Lk (height P11 j) (t0 ⟨j, a⟩) b) = 1 := by
    ext a b
    have ha := a.isLt
    have hb := b.isLt
    have hb2 : b.val < 2 := by omega
    simp [Lk, Matrix.one_apply, Fin.ext_iff]
    rw [dif_pos (by omega)]
    simp [t0, eq_comm]
  rw [this, Matrix.det_one]

end OMA.D279

namespace OMA.D279
open OMA.S_mo_279072

theorem no_equiv (Q : Type) [AddCommGroup Q] [Module ℚ Q] [Subsingleton Q] :
    letI := columnGroup ℚ P11 V
    IsEmpty ((Schur ℚ P11 V ⊗[ℚ] Schur ℚ P11 V) ≃ₗ[ℚ] Q) := by
  letI := columnGroup ℚ P11 V
  constructor
  intro e
  let L' : Schur ℚ P11 V →ₗ[ℚ] ℚ := Submodule.liftQ (relations ℚ P11 V) Lam rel_le
  let ψ := TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ L' L')
  let zz : Schur ℚ P11 V ⊗[ℚ] Schur ℚ P11 V :=
    (relations ℚ P11 V).mkQ (columnTensor ℚ t0) ⊗ₜ[ℚ] (relations ℚ P11 V).mkQ (columnTensor ℚ t0)
  have hz : zz = 0 := e.injective (Subsingleton.elim _ _)
  have h1 : ψ zz = 1 := by
    simp [ψ, zz, L', Lam_t0]
  rw [hz, map_zero] at h1
  exact zero_ne_one h1

theorem quot_sub : Subsingleton ((filtration ℚ (fun s => P11 = s ∨ before P11 s) V V) ⧸
      (filtration ℚ (before P11) V V).comap
        (filtration ℚ (fun s => P11 = s ∨ before P11 s) V V).subtype) := by
  apply Submodule.Quotient.subsingleton_iff.2
  rw [eq_top_iff]; rintro ⟨x, hx⟩ -; exact M_le V V hx

end OMA.D279

open OMA.D279 OMA.S_mo_279072 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279072.main) := by
  intro H
  obtain ⟨e, -⟩ := H ℚ V V 2 P11
  have hs := quot_sub
  exact (no_equiv _).false e
