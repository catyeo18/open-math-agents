import OMAStatements.S_mo_389304
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_389304.main := by
  intro X _ _ _ T M hT0 hTadd hTc hTM
  have hb : ∀ x t, ‖T t x‖ ≤ M * ‖x‖ := fun x t =>
    le_trans ((T t).le_opNorm x) (mul_le_mul_of_nonneg_right (hTM t) (norm_nonneg x))
  have hbdd : ∀ x, BddAbove (Set.range fun t => ‖T t x‖) := fun x =>
    ⟨M * ‖x‖, by rintro _ ⟨t, rfl⟩; exact hb x t⟩
  have hle : ∀ x t, ‖T t x‖ ≤ OMA.S_mo_389304.orbitNorm T x := fun x t =>
    le_ciSup (hbdd x) t
  have hsup : ∀ x (c : ℝ), (∀ t, ‖T t x‖ ≤ c) → OMA.S_mo_389304.orbitNorm T x ≤ c :=
    fun x c h => ciSup_le h
  refine ⟨fun x => ⟨?_, hsup x _ (hb x)⟩, fun x y => ?_, fun a x => ?_, fun t x => ?_,
    fun p hp1 hp2 x => ?_⟩
  · have := hle x 0
    rwa [hT0, ContinuousLinearMap.id_apply] at this
  · exact hsup _ _ (fun t => by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hle x t) (hle y t)))
  · unfold OMA.S_mo_389304.orbitNorm
    simp only [map_smul, norm_smul]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg a)]
  · exact hsup _ _ (fun s => by
      have := hle x (s + t)
      rw [hTadd, ContinuousLinearMap.comp_apply] at this; exact this)
  · exact hsup _ _ (fun t => (hp1 _).trans (hp2 t x))
