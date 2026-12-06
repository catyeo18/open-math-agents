import OMAReductions.R_Erdos1142_erdos_1142_R1
import Mathlib

namespace Erdos1142R1H1

private theorem solve_H1 : OMA.R_Erdos1142_erdos_1142_R1.H1 := by
  intro hcore
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨m, hm, hprime⟩ := hcore (N + 1)
  refine ⟨4290 * m + 2145, ?_, by omega⟩
  refine ⟨by omega, fun k hk hlt => ?_⟩
  have hle_log : k ≤ Nat.log 2 (4290 * m + 2144) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega)
  exact hprime k (Finset.mem_Icc.mpr ⟨hk, hle_log⟩)

end Erdos1142R1H1

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R1.H1 :=
  Erdos1142R1H1.solve_H1
