import Pure20L259C0
import Pure20L259C370

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step339 : Forces 20 259 9 [1,3,6,0,0,0,0,0,0,8,0,0,0,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step600
  decide +kernel

theorem step340 : Forces 20 259 9 [1,3,6,0,0,0,0,0,0,0,8,0,0,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step601
  decide +kernel

theorem step341 : Forces 20 259 9 [1,3,6,0,0,0,0,0,0,0,0,8,0,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step602
  decide +kernel

theorem step342 : Forces 20 259 9 [1,3,6,0,0,0,0,0,0,0,0,0,8,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step603
  decide +kernel

end Pure20L259
