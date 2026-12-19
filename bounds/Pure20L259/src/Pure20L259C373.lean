import Pure20L259C0
import Pure20L259C372

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step221 : Forces 20 259 7 [1,3,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine advance 17 19 ?_ step299
  decide +kernel

end Pure20L259
