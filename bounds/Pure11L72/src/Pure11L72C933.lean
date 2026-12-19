import Pure11L72C932
import CertHelpers
import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
theorem lower_11 : LowerBound 11 72 := by
  refine lowerBound_of_checkTree (root := t0) (subLbs := []) (by decide) ?_ ?_
  · intro _ _ _ _; exact Nat.zero_le _
  · unfold checkTree; simpa [fgInit] using t0_ok

#print axioms lower_11
end Pure11L72
