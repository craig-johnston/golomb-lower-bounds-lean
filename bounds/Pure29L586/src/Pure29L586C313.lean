import Pure29L586C0
import Pure29L586C312

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure29L586
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step454 : Forces 29 586 10 [1,3,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,5,2] [] Required := by
  refine advance 0 3 ?_ step593
  decide +kernel

end Pure29L586
