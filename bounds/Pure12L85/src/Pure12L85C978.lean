import Pure12L85C977
import CertHelpers
import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
theorem lower_12 : LowerBound 12 85 := by
  refine lowerBound_of_checkTree (root := t0) (subLbs := []) (by decide) ?_ ?_
  · intro _ _ _ _; exact Nat.zero_le _
  · unfold checkTree; simpa [fgInit] using t0_ok

#print axioms lower_12
end Pure12L85
