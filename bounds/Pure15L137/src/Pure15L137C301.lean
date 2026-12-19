import Pure15L137C0
import Pure15L137C300

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step52 : Forces 15 137 4 [1,3,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step102
  decide +kernel

end Pure15L137
