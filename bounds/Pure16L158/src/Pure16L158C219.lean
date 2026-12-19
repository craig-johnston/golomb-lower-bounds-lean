import Pure16L158C0
import Pure16L158C218

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40 : Forces 16 158 4 [1,3,0,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step66
  decide +kernel

end Pure16L158
