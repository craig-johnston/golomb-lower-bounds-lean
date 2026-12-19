import Pure17L181C0
import Pure17L181C1319

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step59 : Forces 17 181 4 [1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step117
  decide +kernel

end Pure17L181
