import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23649 : Forces 13 101 9 [1,2,0,0,0,5,0,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23650 : Forces 13 101 9 [1,2,8,0,0,5,0,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52884 : Forces 13 101 10 [1,2,0,8,0,5,0,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52885 : Forces 13 101 10 [1,2,9,8,0,5,0,0,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step52886 : Forces 13 101 10 [1,2,0,8,9,5,0,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step169633 : Forces 13 101 12 [1,2,0,8,0,5,9,0,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step169634 : Forces 13 101 12 [1,2,11,8,0,5,9,0,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257225 : Forces 13 101 13 [1,2,0,8,11,5,9,0,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step257226 : Forces 13 101 13 [1,2,12,8,11,5,9,0,0,7,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432519 : Forces 13 101 16 [1,2,0,8,11,5,9,12,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432520 : Forces 13 101 16 [1,2,15,8,11,5,9,12,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450507 : Forces 13 101 19 [1,2,0,8,11,5,9,12,15,7,6,4] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450508 : Forces 13 101 19 [1,2,18,8,11,5,9,12,15,7,6,4] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step449293 : Forces 13 101 18 [1,2,0,8,11,5,9,12,15,7,6,4] [] Required := by
  refine splitGap ?_ step450507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444603 : Forces 13 101 17 [1,2,0,8,11,5,9,12,15,7,6,4] [] Required := by
  refine advance 9 12 ?_ step449293
  decide +kernel

theorem step432521 : Forces 13 101 16 [1,2,0,8,11,5,9,12,15,7,6,4] [] Required := by
  refine advance 4 6 ?_ step444603
  decide +kernel

theorem step404639 : Forces 13 101 15 [1,2,0,8,11,5,9,12,0,7,6,4] [] Required := by
  refine splitGap ?_ step432519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350583 : Forces 13 101 14 [1,2,0,8,11,5,9,12,0,7,6,4] [] Required := by
  refine advance 5 7 ?_ step404639
  decide +kernel

theorem step257227 : Forces 13 101 13 [1,2,0,8,11,5,9,12,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350583
  decide +kernel

theorem step257228 : Forces 13 101 13 [1,2,0,8,11,5,9,0,12,7,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step169635 : Forces 13 101 12 [1,2,0,8,11,5,9,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step257225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257227⟩, step257228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257229 : Forces 13 101 13 [1,2,0,8,0,5,9,11,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257230 : Forces 13 101 13 [1,2,12,8,0,5,9,11,0,7,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step257231 : Forces 13 101 13 [1,2,0,8,12,5,9,11,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step257232 : Forces 13 101 13 [1,2,0,8,0,5,9,11,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step169636 : Forces 13 101 12 [1,2,0,8,0,5,9,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step257229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257230⟩, True.intro⟩, step257231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257233 : Forces 13 101 13 [1,2,0,8,0,5,9,0,11,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257234 : Forces 13 101 13 [1,2,12,8,0,5,9,0,11,7,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257235 : Forces 13 101 13 [1,2,0,8,12,5,9,0,11,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step257236 : Forces 13 101 13 [1,2,0,8,0,5,9,12,11,7,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step169637 : Forces 13 101 12 [1,2,0,8,0,5,9,0,11,7,6,4] [] Required := by
  refine splitGap ?_ step257233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257234⟩, True.intro⟩, step257235⟩, True.intro⟩, True.intro⟩, step257236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103820 : Forces 13 101 11 [1,2,0,8,0,5,9,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step169633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169634⟩, True.intro⟩, step169635⟩, True.intro⟩, True.intro⟩, step169636⟩, step169637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52887 : Forces 13 101 10 [1,2,0,8,0,5,9,0,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step103820
  decide +kernel

theorem step169638 : Forces 13 101 12 [1,2,0,8,0,5,0,9,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169639 : Forces 13 101 12 [1,2,11,8,0,5,0,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257237 : Forces 13 101 13 [1,2,0,8,11,5,0,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step257238 : Forces 13 101 13 [1,2,12,8,11,5,0,9,0,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step257239 : Forces 13 101 13 [1,2,0,8,11,5,12,9,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257240 : Forces 13 101 13 [1,2,0,8,11,5,0,9,12,7,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step169640 : Forces 13 101 12 [1,2,0,8,11,5,0,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step257237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257239⟩, True.intro⟩, step257240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257241 : Forces 13 101 13 [1,2,0,8,0,5,11,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257242 : Forces 13 101 13 [1,2,12,8,0,5,11,9,0,7,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step257243 : Forces 13 101 13 [1,2,0,8,12,5,11,9,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step257244 : Forces 13 101 13 [1,2,0,8,0,5,11,9,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step169641 : Forces 13 101 12 [1,2,0,8,0,5,11,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step257241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257242⟩, True.intro⟩, step257243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169642 : Forces 13 101 12 [1,2,0,8,0,5,0,9,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step103821 : Forces 13 101 11 [1,2,0,8,0,5,0,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step169638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169639⟩, True.intro⟩, step169640⟩, True.intro⟩, step169641⟩, True.intro⟩, step169642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52888 : Forces 13 101 10 [1,2,0,8,0,5,0,9,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step103821
  decide +kernel

theorem step52889 : Forces 13 101 10 [1,2,0,8,0,5,0,0,9,7,6,4] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x55120e61e314824418820c2),(555,p 0x44f1ce61a2948)] ?_
  decide +kernel

theorem step23651 : Forces 13 101 9 [1,2,0,8,0,5,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step52884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52885⟩, True.intro⟩, step52886⟩, True.intro⟩, step52887⟩, step52888⟩, step52889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23652 : Forces 13 101 9 [1,2,0,0,8,5,0,0,0,7,6,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step23653 : Forces 13 101 9 [1,2,0,0,0,5,8,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step52890 : Forces 13 101 10 [1,2,0,0,0,5,0,8,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52891 : Forces 13 101 10 [1,2,9,0,0,5,0,8,0,7,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a504473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step169643 : Forces 13 101 12 [1,2,0,9,0,5,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169644 : Forces 13 101 12 [1,2,11,9,0,5,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257245 : Forces 13 101 13 [1,2,0,9,11,5,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step257246 : Forces 13 101 13 [1,2,12,9,11,5,0,8,0,7,6,4] [] Required := by
  refine priced 5 [(1,p 0x1525282239cc),(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step257247 : Forces 13 101 13 [1,2,0,9,11,5,12,8,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257248 : Forces 13 101 13 [1,2,0,9,11,5,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169645 : Forces 13 101 12 [1,2,0,9,11,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step257245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257247⟩, True.intro⟩, step257248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257249 : Forces 13 101 13 [1,2,0,9,0,5,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257250 : Forces 13 101 13 [1,2,12,9,0,5,11,8,0,7,6,4] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step257251 : Forces 13 101 13 [1,2,0,9,12,5,11,8,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step257252 : Forces 13 101 13 [1,2,0,9,0,5,11,8,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step169646 : Forces 13 101 12 [1,2,0,9,0,5,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step257249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257250⟩, True.intro⟩, step257251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169647 : Forces 13 101 12 [1,2,0,9,0,5,0,8,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step103822 : Forces 13 101 11 [1,2,0,9,0,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step169643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169644⟩, True.intro⟩, step169645⟩, True.intro⟩, step169646⟩, True.intro⟩, step169647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52892 : Forces 13 101 10 [1,2,0,9,0,5,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step103822
  decide +kernel

theorem step169648 : Forces 13 101 12 [1,2,0,0,9,5,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step169649 : Forces 13 101 12 [1,2,11,0,9,5,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257253 : Forces 13 101 13 [1,2,0,11,9,5,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step257254 : Forces 13 101 13 [1,2,12,11,9,5,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step257255 : Forces 13 101 13 [1,2,0,11,9,5,12,8,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257256 : Forces 13 101 13 [1,2,0,11,9,5,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169650 : Forces 13 101 12 [1,2,0,11,9,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step257253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257255⟩, True.intro⟩, step257256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257257 : Forces 13 101 13 [1,2,0,0,9,5,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step257258 : Forces 13 101 13 [1,2,12,0,9,5,11,8,0,7,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step432522 : Forces 13 101 16 [1,2,0,12,9,5,11,8,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432523 : Forces 13 101 16 [1,2,15,12,9,5,11,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450509 : Forces 13 101 19 [1,2,0,12,9,5,11,8,15,7,6,4] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450510 : Forces 13 101 19 [1,2,18,12,9,5,11,8,15,7,6,4] [] Required := by
  refine collision 1 4 8 12 32 ?_
  decide +kernel

theorem step449294 : Forces 13 101 18 [1,2,0,12,9,5,11,8,15,7,6,4] [] Required := by
  refine splitGap ?_ step450509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444604 : Forces 13 101 17 [1,2,0,12,9,5,11,8,15,7,6,4] [] Required := by
  refine advance 9 12 ?_ step449294
  decide +kernel

theorem step432524 : Forces 13 101 16 [1,2,0,12,9,5,11,8,15,7,6,4] [] Required := by
  refine advance 5 7 ?_ step444604
  decide +kernel

theorem step404640 : Forces 13 101 15 [1,2,0,12,9,5,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step432522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350584 : Forces 13 101 14 [1,2,0,12,9,5,11,8,0,7,6,4] [] Required := by
  refine advance 4 6 ?_ step404640
  decide +kernel

theorem step257259 : Forces 13 101 13 [1,2,0,12,9,5,11,8,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350584
  decide +kernel

theorem step257260 : Forces 13 101 13 [1,2,0,0,9,5,11,8,12,7,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step169651 : Forces 13 101 12 [1,2,0,0,9,5,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step257257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257258⟩, step257259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257261 : Forces 13 101 13 [1,2,0,0,9,5,0,8,11,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step257262 : Forces 13 101 13 [1,2,12,0,9,5,0,8,11,7,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step257263 : Forces 13 101 13 [1,2,0,12,9,5,0,8,11,7,6,4] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step257264 : Forces 13 101 13 [1,2,0,0,9,5,12,8,11,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step169652 : Forces 13 101 12 [1,2,0,0,9,5,0,8,11,7,6,4] [] Required := by
  refine splitGap ?_ step257261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257262⟩, step257263⟩, True.intro⟩, True.intro⟩, step257264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103823 : Forces 13 101 11 [1,2,0,0,9,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step169648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169649⟩, step169650⟩, True.intro⟩, True.intro⟩, step169651⟩, True.intro⟩, step169652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52893 : Forces 13 101 10 [1,2,0,0,9,5,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step103823
  decide +kernel

theorem step52894 : Forces 13 101 10 [1,2,0,0,0,5,9,8,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step52895 : Forces 13 101 10 [1,2,0,0,0,5,0,8,9,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23654 : Forces 13 101 9 [1,2,0,0,0,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step52890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52891⟩, step52892⟩, step52893⟩, True.intro⟩, step52894⟩, True.intro⟩, step52895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23655 : Forces 13 101 9 [1,2,0,0,0,5,0,0,8,7,6,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step10828 : Forces 13 101 8 [1,2,0,0,0,5,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step23649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23650⟩, step23651⟩, step23652⟩, True.intro⟩, step23653⟩, step23654⟩, step23655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4320 : Forces 13 101 7 [1,2,0,0,0,0,5,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step4321 : Forces 13 101 7 [1,2,6,0,0,0,5,0,0,0,0,4] [] Required := by
  refine priced 9999 [(370,p 0x1965954a41c9a268a41852082902),(1111,p 0x196574c941c89e58a41842082102),(1112,p 0x1955321081a294a)] ?_
  decide +kernel

theorem step10829 : Forces 13 101 8 [1,2,0,6,0,0,5,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step10830 : Forces 13 101 8 [1,2,7,6,0,0,5,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step10831 : Forces 13 101 8 [1,2,0,6,7,0,5,0,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step23656 : Forces 13 101 9 [1,2,0,6,0,7,5,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step23657 : Forces 13 101 9 [1,2,8,6,0,7,5,0,0,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x196594c941c420c3c52902946),(1,p 0x196554c941c420c3c52902946)] ?_
  decide +kernel

theorem step23658 : Forces 13 101 9 [1,2,0,6,8,7,5,0,0,0,0,4] [] Required := by
  refine priced 15 [(1,p 0x6596592d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step23659 : Forces 13 101 9 [1,2,0,6,0,7,5,8,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x32caa525025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23660 : Forces 13 101 9 [1,2,0,6,0,7,5,0,8,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52896 : Forces 13 101 10 [1,2,0,6,0,7,5,0,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52897 : Forces 13 101 10 [1,2,9,6,0,7,5,0,0,8,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step52898 : Forces 13 101 10 [1,2,0,6,9,7,5,0,0,8,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step52899 : Forces 13 101 10 [1,2,0,6,0,7,5,9,0,8,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e25262239482c418820c2),(1,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step52900 : Forces 13 101 10 [1,2,0,6,0,7,5,0,9,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103824 : Forces 13 101 11 [1,2,0,6,0,7,5,0,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103825 : Forces 13 101 11 [1,2,10,6,0,7,5,0,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103826 : Forces 13 101 11 [1,2,0,6,10,7,5,0,0,8,9,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step169653 : Forces 13 101 12 [1,2,0,6,0,7,5,10,0,8,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169654 : Forces 13 101 12 [1,2,11,6,0,7,5,10,0,8,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169655 : Forces 13 101 12 [1,2,0,6,11,7,5,10,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step169656 : Forces 13 101 12 [1,2,0,6,0,7,5,10,11,8,9,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step103827 : Forces 13 101 11 [1,2,0,6,0,7,5,10,0,8,9,4] [] Required := by
  refine splitGap ?_ step169653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169654⟩, True.intro⟩, step169655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103828 : Forces 13 101 11 [1,2,0,6,0,7,5,0,10,8,9,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52901 : Forces 13 101 10 [1,2,0,6,0,7,5,0,0,8,9,4] [] Required := by
  refine splitGap ?_ step103824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103825⟩, True.intro⟩, step103826⟩, True.intro⟩, True.intro⟩, step103827⟩, step103828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23661 : Forces 13 101 9 [1,2,0,6,0,7,5,0,0,8,0,4] [] Required := by
  refine splitGap ?_ step52896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52897⟩, True.intro⟩, step52898⟩, True.intro⟩, True.intro⟩, step52899⟩, step52900⟩, True.intro⟩, step52901⟩, True.intro⟩
  decide +kernel

theorem step23662 : Forces 13 101 9 [1,2,0,6,0,7,5,0,0,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10832 : Forces 13 101 8 [1,2,0,6,0,7,5,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23657⟩, True.intro⟩, step23658⟩, True.intro⟩, True.intro⟩, step23659⟩, step23660⟩, step23661⟩, step23662⟩, True.intro⟩
  decide +kernel

theorem step23663 : Forces 13 101 9 [1,2,0,6,0,0,5,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step23664 : Forces 13 101 9 [1,2,8,6,0,0,5,7,0,0,0,4] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0524e4d118a40c51852882942),(222,p 0x65964c4a04a4e4d118a40c51852882942),(126,p 0x65964b4a04a4e45118a40a51852882942),(159,p 0x6595ca4a04a4e45114a40a51852882942),(601,p 0x19653252822314a),(32,p 0x1965325281a294a),(31,p 0x65525291a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step23665 : Forces 13 101 9 [1,2,0,6,8,0,5,7,0,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step23666 : Forces 13 101 9 [1,2,0,6,0,8,5,7,0,0,0,4] [] Required := by
  refine priced 10002 [(159,p 0x65964c4a05a4e29262241482c518828c2),(317,p 0x65964b4a0524e25262241482c518828c2),(953,p 0x32caa525025271e314824418820c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step23667 : Forces 13 101 9 [1,2,0,6,0,0,5,7,8,0,0,4] [] Required := by
  refine priced 9999 [(909,p 0x659314918a40a51c9a239482c518828c2),(121,p 0x32c96a48a52099a294824418820c2),(182,p 0x64a52889a294824418820c2),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step52902 : Forces 13 101 10 [1,2,0,6,0,0,5,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step52903 : Forces 13 101 10 [1,2,9,6,0,0,5,7,0,8,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step52904 : Forces 13 101 10 [1,2,0,6,9,0,5,7,0,8,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step52905 : Forces 13 101 10 [1,2,0,6,0,9,5,7,0,8,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464b4a0524e25262241482c518828c2),(476,p 0x19316a2e525025271e314824418820c2),(477,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52906 : Forces 13 101 10 [1,2,0,6,0,0,5,7,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step103829 : Forces 13 101 11 [1,2,0,6,0,0,5,7,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step103830 : Forces 13 101 11 [1,2,10,6,0,0,5,7,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103831 : Forces 13 101 11 [1,2,0,6,10,0,5,7,0,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step169657 : Forces 13 101 12 [1,2,0,6,0,10,5,7,0,8,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169658 : Forces 13 101 12 [1,2,11,6,0,10,5,7,0,8,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169659 : Forces 13 101 12 [1,2,0,6,11,10,5,7,0,8,9,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step169660 : Forces 13 101 12 [1,2,0,6,0,10,5,7,11,8,9,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step103832 : Forces 13 101 11 [1,2,0,6,0,10,5,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step169657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169658⟩, True.intro⟩, step169659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103833 : Forces 13 101 11 [1,2,0,6,0,0,5,7,10,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52907 : Forces 13 101 10 [1,2,0,6,0,0,5,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step103829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103830⟩, True.intro⟩, step103831⟩, step103832⟩, True.intro⟩, True.intro⟩, step103833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23668 : Forces 13 101 9 [1,2,0,6,0,0,5,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step52902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52903⟩, True.intro⟩, step52904⟩, step52905⟩, True.intro⟩, True.intro⟩, step52906⟩, True.intro⟩, step52907⟩, True.intro⟩
  decide +kernel

theorem step23669 : Forces 13 101 9 [1,2,0,6,0,0,5,7,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step10833 : Forces 13 101 8 [1,2,0,6,0,0,5,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23664⟩, True.intro⟩, step23665⟩, step23666⟩, True.intro⟩, True.intro⟩, step23667⟩, step23668⟩, step23669⟩, True.intro⟩
  decide +kernel

theorem step23670 : Forces 13 101 9 [1,2,0,6,0,0,5,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23671 : Forces 13 101 9 [1,2,8,6,0,0,5,0,7,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step23672 : Forces 13 101 9 [1,2,0,6,8,0,5,0,7,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x5ca528318c)] ?_
  decide +kernel

theorem step23673 : Forces 13 101 9 [1,2,0,6,0,8,5,0,7,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23674 : Forces 13 101 9 [1,2,0,6,0,0,5,8,7,0,0,4] [] Required := by
  refine priced 9999 [(909,p 0x659314918a40a51c9a239482c518828c2),(121,p 0x32c96a48a52099a294824418820c2),(182,p 0x64a52889a294824418820c2),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23675 : Forces 13 101 9 [1,2,0,6,0,0,5,0,7,8,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step52908 : Forces 13 101 10 [1,2,0,6,0,0,5,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step52909 : Forces 13 101 10 [1,2,9,6,0,0,5,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52910 : Forces 13 101 10 [1,2,0,6,9,0,5,0,7,0,8,4] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step52911 : Forces 13 101 10 [1,2,0,6,0,9,5,0,7,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step52912 : Forces 13 101 10 [1,2,0,6,0,0,5,9,7,0,8,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(105,p 0x19314916a40a51c99e314824418820c2),(212,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step52913 : Forces 13 101 10 [1,2,0,6,0,0,5,0,7,9,8,4] [] Required := by
  refine priced 9999 [(156,p 0x64a41c9a239482c518828c2),(313,p 0x5ca41c89e39482c518828c2),(156,p 0x54a41c89e39482c418820c2),(625,p 0x54941c89e394824418820c2),(156,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step23676 : Forces 13 101 9 [1,2,0,6,0,0,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step52908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52909⟩, True.intro⟩, step52910⟩, step52911⟩, True.intro⟩, step52912⟩, True.intro⟩, step52913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10834 : Forces 13 101 8 [1,2,0,6,0,0,5,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23671⟩, True.intro⟩, step23672⟩, step23673⟩, True.intro⟩, step23674⟩, True.intro⟩, step23675⟩, step23676⟩, True.intro⟩
  decide +kernel

theorem step23677 : Forces 13 101 9 [1,2,0,6,0,0,5,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23678 : Forces 13 101 9 [1,2,8,6,0,0,5,0,0,7,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step23679 : Forces 13 101 9 [1,2,0,6,8,0,5,0,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8cae520e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step52914 : Forces 13 101 10 [1,2,0,6,0,8,5,0,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52915 : Forces 13 101 10 [1,2,9,6,0,8,5,0,0,7,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step52916 : Forces 13 101 10 [1,2,0,6,9,8,5,0,0,7,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step103834 : Forces 13 101 11 [1,2,0,6,0,8,5,9,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103835 : Forces 13 101 11 [1,2,10,6,0,8,5,9,0,7,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103836 : Forces 13 101 11 [1,2,0,6,10,8,5,9,0,7,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c98940a49c4a4c34618830c2),(334,p 0x64c5a8c98940949c4a4c2c518828c2),(333,p 0x64c5a8c96940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step103837 : Forces 13 101 11 [1,2,0,6,0,8,5,9,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step103838 : Forces 13 101 11 [1,2,0,6,0,8,5,9,0,7,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step52917 : Forces 13 101 10 [1,2,0,6,0,8,5,9,0,7,0,4] [] Required := by
  refine splitGap ?_ step103834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103835⟩, True.intro⟩, step103836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103837⟩, True.intro⟩, step103838⟩, True.intro⟩
  decide +kernel

theorem step52918 : Forces 13 101 10 [1,2,0,6,0,8,5,0,9,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52919 : Forces 13 101 10 [1,2,0,6,0,8,5,0,0,7,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23680 : Forces 13 101 9 [1,2,0,6,0,8,5,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step52914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52915⟩, True.intro⟩, step52916⟩, True.intro⟩, True.intro⟩, step52917⟩, step52918⟩, True.intro⟩, step52919⟩, True.intro⟩
  decide +kernel

theorem step52920 : Forces 13 101 10 [1,2,0,6,0,0,5,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step52921 : Forces 13 101 10 [1,2,9,6,0,0,5,8,0,7,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step52922 : Forces 13 101 10 [1,2,0,6,9,0,5,8,0,7,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step103839 : Forces 13 101 11 [1,2,0,6,0,9,5,8,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103840 : Forces 13 101 11 [1,2,10,6,0,9,5,8,0,7,0,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step103841 : Forces 13 101 11 [1,2,0,6,10,9,5,8,0,7,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c98940a49c4a4c34618830c2),(334,p 0x64c5a8c98940949c4a4c2c518828c2),(333,p 0x64c5a8c96940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step103842 : Forces 13 101 11 [1,2,0,6,0,9,5,8,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step103843 : Forces 13 101 11 [1,2,0,6,0,9,5,8,0,7,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step52923 : Forces 13 101 10 [1,2,0,6,0,9,5,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step103839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103840⟩, True.intro⟩, step103841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103842⟩, True.intro⟩, step103843⟩, True.intro⟩
  decide +kernel

theorem step52924 : Forces 13 101 10 [1,2,0,6,0,0,5,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step52925 : Forces 13 101 10 [1,2,0,6,0,0,5,8,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23681 : Forces 13 101 9 [1,2,0,6,0,0,5,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step52920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52921⟩, True.intro⟩, step52922⟩, step52923⟩, True.intro⟩, True.intro⟩, step52924⟩, True.intro⟩, step52925⟩, True.intro⟩
  decide +kernel

theorem step23682 : Forces 13 101 9 [1,2,0,6,0,0,5,0,8,7,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step52926 : Forces 13 101 10 [1,2,0,6,0,0,5,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step52927 : Forces 13 101 10 [1,2,9,6,0,0,5,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52928 : Forces 13 101 10 [1,2,0,6,9,0,5,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103844 : Forces 13 101 11 [1,2,0,6,0,9,5,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103845 : Forces 13 101 11 [1,2,10,6,0,9,5,0,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103846 : Forces 13 101 11 [1,2,0,6,10,9,5,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step103847 : Forces 13 101 11 [1,2,0,6,0,9,5,10,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step103848 : Forces 13 101 11 [1,2,0,6,0,9,5,0,10,7,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52929 : Forces 13 101 10 [1,2,0,6,0,9,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step103844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103845⟩, True.intro⟩, step103846⟩, True.intro⟩, True.intro⟩, step103847⟩, step103848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103849 : Forces 13 101 11 [1,2,0,6,0,0,5,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step103850 : Forces 13 101 11 [1,2,10,6,0,0,5,9,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step169661 : Forces 13 101 12 [1,2,0,6,10,0,5,9,0,7,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169662 : Forces 13 101 12 [1,2,11,6,10,0,5,9,0,7,8,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step169663 : Forces 13 101 12 [1,2,0,6,10,11,5,9,0,7,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169664 : Forces 13 101 12 [1,2,0,6,10,0,5,9,11,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step103851 : Forces 13 101 11 [1,2,0,6,10,0,5,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step169661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169662⟩, True.intro⟩, True.intro⟩, step169663⟩, True.intro⟩, True.intro⟩, step169664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103852 : Forces 13 101 11 [1,2,0,6,0,10,5,9,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103853 : Forces 13 101 11 [1,2,0,6,0,0,5,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step52930 : Forces 13 101 10 [1,2,0,6,0,0,5,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step103849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103850⟩, True.intro⟩, step103851⟩, step103852⟩, True.intro⟩, True.intro⟩, step103853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52931 : Forces 13 101 10 [1,2,0,6,0,0,5,0,9,7,8,4] [] Required := by
  refine priced 9999 [(156,p 0x64a41c9a239482c518828c2),(313,p 0x5ca41c89e39482c518828c2),(156,p 0x54a41c89e39482c418820c2),(625,p 0x54941c89e394824418820c2),(156,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step23683 : Forces 13 101 9 [1,2,0,6,0,0,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step52926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52927⟩, True.intro⟩, step52928⟩, step52929⟩, True.intro⟩, step52930⟩, step52931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10835 : Forces 13 101 8 [1,2,0,6,0,0,5,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23678⟩, True.intro⟩, step23679⟩, step23680⟩, True.intro⟩, step23681⟩, step23682⟩, True.intro⟩, step23683⟩, True.intro⟩
  decide +kernel

end Pure13L101
