import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45473 : Forces 13 101 9 [2,1,0,0,0,6,0,0,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45474 : Forces 13 101 9 [2,1,8,0,0,6,0,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156955 : Forces 13 101 11 [2,1,0,8,0,6,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156956 : Forces 13 101 11 [2,1,10,8,0,6,0,0,0,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step156957 : Forces 13 101 11 [2,1,0,8,10,6,0,0,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156958 : Forces 13 101 11 [2,1,0,8,0,6,10,0,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step239119 : Forces 13 101 12 [2,1,0,8,0,6,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239120 : Forces 13 101 12 [2,1,11,8,0,6,0,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396611 : Forces 13 101 14 [2,1,0,8,11,6,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396612 : Forces 13 101 14 [2,1,13,8,11,6,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396613 : Forces 13 101 14 [2,1,0,8,11,6,13,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396614 : Forces 13 101 14 [2,1,0,8,11,6,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step334537 : Forces 13 101 13 [2,1,0,8,11,6,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396613⟩, True.intro⟩, step396614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239121 : Forces 13 101 12 [2,1,0,8,11,6,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334537
  decide +kernel

theorem step396615 : Forces 13 101 14 [2,1,0,8,0,6,11,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396616 : Forces 13 101 14 [2,1,13,8,0,6,11,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396617 : Forces 13 101 14 [2,1,0,8,13,6,11,10,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step396618 : Forces 13 101 14 [2,1,0,8,0,6,11,10,13,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step334538 : Forces 13 101 13 [2,1,0,8,0,6,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396616⟩, True.intro⟩, step396617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239122 : Forces 13 101 12 [2,1,0,8,0,6,11,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334538
  decide +kernel

theorem step239123 : Forces 13 101 12 [2,1,0,8,0,6,0,10,11,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156959 : Forces 13 101 11 [2,1,0,8,0,6,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step239119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239120⟩, True.intro⟩, step239121⟩, True.intro⟩, step239122⟩, True.intro⟩, step239123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156960 : Forces 13 101 11 [2,1,0,8,0,6,0,0,10,7,5,4] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93675 : Forces 13 101 10 [2,1,0,8,0,6,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step156955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156956⟩, True.intro⟩, step156957⟩, True.intro⟩, step156958⟩, step156959⟩, step156960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45475 : Forces 13 101 9 [2,1,0,8,0,6,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93675
  decide +kernel

theorem step156961 : Forces 13 101 11 [2,1,0,0,8,6,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step156962 : Forces 13 101 11 [2,1,10,0,8,6,0,0,0,7,5,4] [] Required := by
  refine priced 4 [(1,p 0x5534473982908),(1,p 0x1344739c2908)] ?_
  decide +kernel

theorem step239124 : Forces 13 101 12 [2,1,0,10,8,6,0,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step239125 : Forces 13 101 12 [2,1,11,10,8,6,0,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step239126 : Forces 13 101 12 [2,1,0,10,8,6,11,0,0,7,5,4] [] Required := by
  refine priced 2 [(1,p 0x1321080e18c4),(1,p 0x264210)] ?_
  decide +kernel

theorem step396619 : Forces 13 101 14 [2,1,0,10,8,6,0,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396620 : Forces 13 101 14 [2,1,13,10,8,6,0,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396621 : Forces 13 101 14 [2,1,0,10,8,6,13,11,0,7,5,4] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step396622 : Forces 13 101 14 [2,1,0,10,8,6,0,11,13,7,5,4] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step334539 : Forces 13 101 13 [2,1,0,10,8,6,0,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step396619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396621⟩, True.intro⟩, step396622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239127 : Forces 13 101 12 [2,1,0,10,8,6,0,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334539
  decide +kernel

theorem step239128 : Forces 13 101 12 [2,1,0,10,8,6,0,0,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step156963 : Forces 13 101 11 [2,1,0,10,8,6,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step239124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239126⟩, step239127⟩, step239128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156964 : Forces 13 101 11 [2,1,0,0,8,6,10,0,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step239129 : Forces 13 101 12 [2,1,0,0,8,6,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step239130 : Forces 13 101 12 [2,1,11,0,8,6,0,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396623 : Forces 13 101 14 [2,1,0,11,8,6,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396624 : Forces 13 101 14 [2,1,13,11,8,6,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396625 : Forces 13 101 14 [2,1,0,11,8,6,13,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396626 : Forces 13 101 14 [2,1,0,11,8,6,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step334540 : Forces 13 101 13 [2,1,0,11,8,6,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396625⟩, True.intro⟩, step396626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239131 : Forces 13 101 12 [2,1,0,11,8,6,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334540
  decide +kernel

theorem step239132 : Forces 13 101 12 [2,1,0,0,8,6,11,10,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step239133 : Forces 13 101 12 [2,1,0,0,8,6,0,10,11,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step156965 : Forces 13 101 11 [2,1,0,0,8,6,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step239129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239130⟩, step239131⟩, True.intro⟩, True.intro⟩, step239132⟩, True.intro⟩, step239133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156966 : Forces 13 101 11 [2,1,0,0,8,6,0,0,10,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93676 : Forces 13 101 10 [2,1,0,0,8,6,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step156961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156962⟩, step156963⟩, True.intro⟩, True.intro⟩, step156964⟩, step156965⟩, step156966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45476 : Forces 13 101 9 [2,1,0,0,8,6,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93676
  decide +kernel

theorem step156967 : Forces 13 101 11 [2,1,0,0,0,6,8,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step156968 : Forces 13 101 11 [2,1,10,0,0,6,8,0,0,7,5,4] [] Required := by
  refine priced 10000 [(10000,p 0x2529162108)] ?_
  decide +kernel

theorem step239134 : Forces 13 101 12 [2,1,0,10,0,6,8,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step239135 : Forces 13 101 12 [2,1,11,10,0,6,8,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step239136 : Forces 13 101 12 [2,1,0,10,11,6,8,0,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step396627 : Forces 13 101 14 [2,1,0,10,0,6,8,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396628 : Forces 13 101 14 [2,1,13,10,0,6,8,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396629 : Forces 13 101 14 [2,1,0,10,13,6,8,11,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396630 : Forces 13 101 14 [2,1,0,10,0,6,8,11,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step334541 : Forces 13 101 13 [2,1,0,10,0,6,8,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step396627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396628⟩, True.intro⟩, step396629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239137 : Forces 13 101 12 [2,1,0,10,0,6,8,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334541
  decide +kernel

theorem step239138 : Forces 13 101 12 [2,1,0,10,0,6,8,0,11,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step156969 : Forces 13 101 11 [2,1,0,10,0,6,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step239134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239135⟩, True.intro⟩, step239136⟩, True.intro⟩, True.intro⟩, step239137⟩, step239138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156970 : Forces 13 101 11 [2,1,0,0,10,6,8,0,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step239139 : Forces 13 101 12 [2,1,0,0,0,6,8,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step239140 : Forces 13 101 12 [2,1,11,0,0,6,8,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396631 : Forces 13 101 14 [2,1,0,11,0,6,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396632 : Forces 13 101 14 [2,1,13,11,0,6,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396633 : Forces 13 101 14 [2,1,0,11,13,6,8,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step396634 : Forces 13 101 14 [2,1,0,11,0,6,8,10,13,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step334542 : Forces 13 101 13 [2,1,0,11,0,6,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step396631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396632⟩, True.intro⟩, step396633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239141 : Forces 13 101 12 [2,1,0,11,0,6,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334542
  decide +kernel

theorem step239142 : Forces 13 101 12 [2,1,0,0,11,6,8,10,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step239143 : Forces 13 101 12 [2,1,0,0,0,6,8,10,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156971 : Forces 13 101 11 [2,1,0,0,0,6,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step239139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239140⟩, step239141⟩, step239142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156972 : Forces 13 101 11 [2,1,0,0,0,6,8,0,10,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step93677 : Forces 13 101 10 [2,1,0,0,0,6,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step156967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156968⟩, step156969⟩, step156970⟩, True.intro⟩, True.intro⟩, step156971⟩, step156972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45477 : Forces 13 101 9 [2,1,0,0,0,6,8,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93677
  decide +kernel

theorem step156973 : Forces 13 101 11 [2,1,0,0,0,6,0,8,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step156974 : Forces 13 101 11 [2,1,10,0,0,6,0,8,0,7,5,4] [] Required := by
  refine priced 10002 [(952,p 0xc9494111ce61a58841842082102),(477,p 0xa9294111ce61a58841842082102),(2857,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step239144 : Forces 13 101 12 [2,1,0,10,0,6,0,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239145 : Forces 13 101 12 [2,1,11,10,0,6,0,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396635 : Forces 13 101 14 [2,1,0,10,11,6,0,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396636 : Forces 13 101 14 [2,1,13,10,11,6,0,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396637 : Forces 13 101 14 [2,1,0,10,11,6,13,8,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step396638 : Forces 13 101 14 [2,1,0,10,11,6,0,8,13,7,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step334543 : Forces 13 101 13 [2,1,0,10,11,6,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396637⟩, True.intro⟩, step396638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239146 : Forces 13 101 12 [2,1,0,10,11,6,0,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334543
  decide +kernel

theorem step396639 : Forces 13 101 14 [2,1,0,10,0,6,11,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396640 : Forces 13 101 14 [2,1,13,10,0,6,11,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396641 : Forces 13 101 14 [2,1,0,10,13,6,11,8,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396642 : Forces 13 101 14 [2,1,0,10,0,6,11,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step334544 : Forces 13 101 13 [2,1,0,10,0,6,11,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step396639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396640⟩, True.intro⟩, step396641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239147 : Forces 13 101 12 [2,1,0,10,0,6,11,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step334544
  decide +kernel

theorem step239148 : Forces 13 101 12 [2,1,0,10,0,6,0,8,11,7,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156975 : Forces 13 101 11 [2,1,0,10,0,6,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step239144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239145⟩, True.intro⟩, step239146⟩, True.intro⟩, step239147⟩, True.intro⟩, step239148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156976 : Forces 13 101 11 [2,1,0,0,10,6,0,8,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step156977 : Forces 13 101 11 [2,1,0,0,0,6,10,8,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step156978 : Forces 13 101 11 [2,1,0,0,0,6,0,8,10,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93678 : Forces 13 101 10 [2,1,0,0,0,6,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step156973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156974⟩, step156975⟩, step156976⟩, True.intro⟩, step156977⟩, True.intro⟩, step156978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45478 : Forces 13 101 9 [2,1,0,0,0,6,0,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93678
  decide +kernel

theorem step45479 : Forces 13 101 9 [2,1,0,0,0,6,0,0,8,7,5,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20055 : Forces 13 101 8 [2,1,0,0,0,6,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step45473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45474⟩, step45475⟩, step45476⟩, True.intro⟩, step45477⟩, step45478⟩, step45479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20056 : Forces 13 101 8 [2,1,0,0,0,0,6,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20057 : Forces 13 101 8 [2,1,7,0,0,0,6,0,0,0,5,4] [] Required := by
  refine priced 16 [(2,p 0x6594c941c89e58a41852082102),(1,p 0x5d344841c7962108),(1,p 0x55344841c7962108),(1,p 0x55321081a294a),(1,p 0x4c8420294a)] ?_
  decide +kernel

end Pure13L101
