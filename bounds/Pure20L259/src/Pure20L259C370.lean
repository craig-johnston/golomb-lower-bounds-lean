import Pure20L259C0
import Pure20L259C369

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step337 : Forces 20 259 9 [1,3,6,0,0,0,0,8,0,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step598
  decide +kernel

theorem step600 : Forces 20 259 10 [1,3,6,0,0,0,0,0,0,8,0,0,0,0,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step1237
  decide +kernel

theorem step601 : Forces 20 259 10 [1,3,6,0,0,0,0,0,0,0,8,0,0,0,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step1238
  decide +kernel

theorem step602 : Forces 20 259 10 [1,3,6,0,0,0,0,0,0,0,0,8,0,0,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step1239
  decide +kernel

theorem step603 : Forces 20 259 10 [1,3,6,0,0,0,0,0,0,0,0,0,8,0,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step1240
  decide +kernel

theorem step343 : Forces 20 259 9 [1,3,6,0,0,0,0,0,0,0,0,0,0,8,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step604
  decide +kernel

end Pure20L259
