import Pure20L259C0
import Pure20L259C375

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step50 : Forces 20 259 4 [1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step84
  decide +kernel

end Pure20L259
