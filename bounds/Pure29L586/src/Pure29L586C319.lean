import Pure29L586C0
import Pure29L586C318

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure29L586
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72 : Forces 29 586 4 [1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step124
  decide +kernel

end Pure29L586
