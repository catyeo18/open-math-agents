import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R2
import Mathlib

-- Finite search: kernel decision over n < 202, k < 8, b < 9.

namespace OMA.P_E373sR2H2

theorem h : OMA.R_Erdos373_erdos_373_variants_suranyi_R2.H2 := by
  unfold OMA.R_Erdos373_erdos_373_variants_suranyi_R2.H2
  decide +kernel

end OMA.P_E373sR2H2

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R2.H2 := OMA.P_E373sR2H2.h
