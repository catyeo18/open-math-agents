import OMAReductions.R_Erdos479_erdos_479_R1_H2_R1
import Mathlib

-- Step Erdos479.erdos_479.R1.H2.R1.H2
-- Credit: @YevhenDiachenko0
-- Proof: dropping the primality conjunct gives the inclusion.

namespace OMA.P_Erdos479R1H2R1H2

theorem h2 : OMA.R_Erdos479_erdos_479_R1_H2_R1.H2 := fun _ _ hn => hn.2

end OMA.P_Erdos479R1H2R1H2

theorem OMA.solution : OMA.R_Erdos479_erdos_479_R1_H2_R1.H2 :=
  OMA.P_Erdos479R1H2R1H2.h2
