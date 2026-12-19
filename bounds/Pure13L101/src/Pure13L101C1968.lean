import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96170 : Forces 13 101 10 [3,1,0,0,0,7,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96171 : Forces 13 101 10 [3,1,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step160915 : Forces 13 101 11 [3,1,0,9,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160916 : Forces 13 101 11 [3,1,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step245567 : Forces 13 101 12 [3,1,0,9,10,7,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245568 : Forces 13 101 12 [3,1,11,9,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step341651 : Forces 13 101 13 [3,1,0,9,10,7,11,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341652 : Forces 13 101 13 [3,1,12,9,10,7,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step341653 : Forces 13 101 13 [3,1,0,9,10,7,11,5,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step341654 : Forces 13 101 13 [3,1,0,9,10,7,11,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step245569 : Forces 13 101 12 [3,1,0,9,10,7,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341653⟩, step341654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341655 : Forces 13 101 13 [3,1,0,9,10,7,0,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341656 : Forces 13 101 13 [3,1,12,9,10,7,0,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341657 : Forces 13 101 13 [3,1,0,9,10,7,12,5,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step400096 : Forces 13 101 14 [3,1,0,9,10,7,0,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step400097 : Forces 13 101 14 [3,1,13,9,10,7,0,5,11,12,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step400098 : Forces 13 101 14 [3,1,0,9,10,7,13,5,11,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step341658 : Forces 13 101 13 [3,1,0,9,10,7,0,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step400096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245570 : Forces 13 101 12 [3,1,0,9,10,7,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step341655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341657⟩, True.intro⟩, True.intro⟩, step341658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245571 : Forces 13 101 12 [3,1,0,9,10,7,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160917 : Forces 13 101 11 [3,1,0,9,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245569⟩, True.intro⟩, step245570⟩, step245571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245572 : Forces 13 101 12 [3,1,0,9,0,7,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245573 : Forces 13 101 12 [3,1,11,9,0,7,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341659 : Forces 13 101 13 [3,1,0,9,11,7,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341660 : Forces 13 101 13 [3,1,12,9,11,7,10,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step341661 : Forces 13 101 13 [3,1,0,9,11,7,10,5,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step341662 : Forces 13 101 13 [3,1,0,9,11,7,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step245574 : Forces 13 101 12 [3,1,0,9,11,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341661⟩, step341662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341663 : Forces 13 101 13 [3,1,0,9,0,7,10,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341664 : Forces 13 101 13 [3,1,12,9,0,7,10,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400099 : Forces 13 101 14 [3,1,0,9,12,7,10,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400100 : Forces 13 101 14 [3,1,13,9,12,7,10,5,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step400101 : Forces 13 101 14 [3,1,0,9,12,7,10,5,11,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step341665 : Forces 13 101 13 [3,1,0,9,12,7,10,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step400099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341666 : Forces 13 101 13 [3,1,0,9,0,7,10,5,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step245575 : Forces 13 101 12 [3,1,0,9,0,7,10,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step341663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341664⟩, True.intro⟩, step341665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245576 : Forces 13 101 12 [3,1,0,9,0,7,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160918 : Forces 13 101 11 [3,1,0,9,0,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245573⟩, True.intro⟩, step245574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245575⟩, step245576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245577 : Forces 13 101 12 [3,1,0,9,0,7,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245578 : Forces 13 101 12 [3,1,11,9,0,7,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341667 : Forces 13 101 13 [3,1,0,9,11,7,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341668 : Forces 13 101 13 [3,1,12,9,11,7,0,5,10,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step341669 : Forces 13 101 13 [3,1,0,9,11,7,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341670 : Forces 13 101 13 [3,1,0,9,11,7,0,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step245579 : Forces 13 101 12 [3,1,0,9,11,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341669⟩, True.intro⟩, True.intro⟩, step341670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341671 : Forces 13 101 13 [3,1,0,9,0,7,11,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341672 : Forces 13 101 13 [3,1,12,9,0,7,11,5,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400102 : Forces 13 101 14 [3,1,0,9,12,7,11,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400103 : Forces 13 101 14 [3,1,13,9,12,7,11,5,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step400104 : Forces 13 101 14 [3,1,0,9,12,7,11,5,10,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step341673 : Forces 13 101 13 [3,1,0,9,12,7,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341674 : Forces 13 101 13 [3,1,0,9,0,7,11,5,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step245580 : Forces 13 101 12 [3,1,0,9,0,7,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341672⟩, True.intro⟩, step341673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245581 : Forces 13 101 12 [3,1,0,9,0,7,0,5,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step160919 : Forces 13 101 11 [3,1,0,9,0,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245578⟩, True.intro⟩, step245579⟩, True.intro⟩, step245580⟩, True.intro⟩, True.intro⟩, step245581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245582 : Forces 13 101 12 [3,1,0,9,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245583 : Forces 13 101 12 [3,1,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step245584 : Forces 13 101 12 [3,1,0,9,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step245585 : Forces 13 101 12 [3,1,0,9,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step245586 : Forces 13 101 12 [3,1,0,9,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160920 : Forces 13 101 11 [3,1,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step245582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245583⟩, True.intro⟩, step245584⟩, True.intro⟩, step245585⟩, True.intro⟩, step245586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96172 : Forces 13 101 10 [3,1,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160916⟩, True.intro⟩, step160917⟩, True.intro⟩, step160918⟩, True.intro⟩, step160919⟩, step160920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160921 : Forces 13 101 11 [3,1,0,0,9,7,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step341675 : Forces 13 101 13 [3,1,10,0,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step341676 : Forces 13 101 13 [3,1,10,12,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step341677 : Forces 13 101 13 [3,1,10,0,9,7,12,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step341678 : Forces 13 101 13 [3,1,10,0,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step400105 : Forces 13 101 14 [3,1,10,0,9,7,0,5,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step443791 : Forces 13 101 16 [3,1,10,13,9,7,0,5,0,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step443792 : Forces 13 101 16 [3,1,10,13,9,7,15,5,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step443793 : Forces 13 101 16 [3,1,10,13,9,7,0,5,15,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step430645 : Forces 13 101 15 [3,1,10,13,9,7,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step443791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443792⟩, True.intro⟩, step443793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400106 : Forces 13 101 14 [3,1,10,13,9,7,0,5,0,12,6,2] [] Required := by
  refine advance 0 3 ?_ step430645
  decide +kernel

theorem step400107 : Forces 13 101 14 [3,1,10,0,9,7,13,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step400108 : Forces 13 101 14 [3,1,10,0,9,7,0,5,13,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step341679 : Forces 13 101 13 [3,1,10,0,9,7,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step400105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400106⟩, True.intro⟩, True.intro⟩, step400107⟩, True.intro⟩, step400108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245587 : Forces 13 101 12 [3,1,10,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step341676⟩, True.intro⟩, True.intro⟩, step341677⟩, True.intro⟩, step341678⟩, step341679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160922 : Forces 13 101 11 [3,1,10,0,9,7,0,5,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step245587
  decide +kernel

theorem step245588 : Forces 13 101 12 [3,1,0,10,9,7,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245589 : Forces 13 101 12 [3,1,11,10,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step245590 : Forces 13 101 12 [3,1,0,10,9,7,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step245591 : Forces 13 101 12 [3,1,0,10,9,7,0,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245592 : Forces 13 101 12 [3,1,0,10,9,7,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160923 : Forces 13 101 11 [3,1,0,10,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245590⟩, True.intro⟩, step245591⟩, step245592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245593 : Forces 13 101 12 [3,1,0,0,9,7,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245594 : Forces 13 101 12 [3,1,11,0,9,7,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341680 : Forces 13 101 13 [3,1,0,11,9,7,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341681 : Forces 13 101 13 [3,1,12,11,9,7,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step341682 : Forces 13 101 13 [3,1,0,11,9,7,10,5,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step341683 : Forces 13 101 13 [3,1,0,11,9,7,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step245595 : Forces 13 101 12 [3,1,0,11,9,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341682⟩, step341683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245596 : Forces 13 101 12 [3,1,0,0,9,7,10,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245597 : Forces 13 101 12 [3,1,0,0,9,7,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160924 : Forces 13 101 11 [3,1,0,0,9,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245594⟩, step245595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245596⟩, step245597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245598 : Forces 13 101 12 [3,1,0,0,9,7,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245599 : Forces 13 101 12 [3,1,11,0,9,7,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341684 : Forces 13 101 13 [3,1,0,11,9,7,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341685 : Forces 13 101 13 [3,1,12,11,9,7,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step341686 : Forces 13 101 13 [3,1,0,11,9,7,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341687 : Forces 13 101 13 [3,1,0,11,9,7,0,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step245600 : Forces 13 101 12 [3,1,0,11,9,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341686⟩, True.intro⟩, True.intro⟩, step341687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245601 : Forces 13 101 12 [3,1,0,0,9,7,11,5,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step341688 : Forces 13 101 13 [3,1,0,0,9,7,0,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341689 : Forces 13 101 13 [3,1,12,0,9,7,0,5,10,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step341690 : Forces 13 101 13 [3,1,0,12,9,7,0,5,10,11,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step341691 : Forces 13 101 13 [3,1,0,0,9,7,12,5,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step245602 : Forces 13 101 12 [3,1,0,0,9,7,0,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step341688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341689⟩, step341690⟩, True.intro⟩, True.intro⟩, step341691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160925 : Forces 13 101 11 [3,1,0,0,9,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245599⟩, step245600⟩, True.intro⟩, True.intro⟩, step245601⟩, True.intro⟩, True.intro⟩, step245602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160926 : Forces 13 101 11 [3,1,0,0,9,7,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step96173 : Forces 13 101 10 [3,1,0,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160922⟩, step160923⟩, True.intro⟩, True.intro⟩, step160924⟩, True.intro⟩, step160925⟩, step160926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160927 : Forces 13 101 11 [3,1,0,0,0,7,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step160928 : Forces 13 101 11 [3,1,10,0,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step245603 : Forces 13 101 12 [3,1,0,10,0,7,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245604 : Forces 13 101 12 [3,1,11,10,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step245605 : Forces 13 101 12 [3,1,0,10,11,7,9,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step245606 : Forces 13 101 12 [3,1,0,10,0,7,9,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step341692 : Forces 13 101 13 [3,1,0,10,0,7,9,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341693 : Forces 13 101 13 [3,1,12,10,0,7,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step341694 : Forces 13 101 13 [3,1,0,10,12,7,9,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step341695 : Forces 13 101 13 [3,1,0,10,0,7,9,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245607 : Forces 13 101 12 [3,1,0,10,0,7,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step341692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341693⟩, True.intro⟩, step341694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160929 : Forces 13 101 11 [3,1,0,10,0,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245604⟩, True.intro⟩, step245605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245606⟩, step245607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245608 : Forces 13 101 12 [3,1,0,0,10,7,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245609 : Forces 13 101 12 [3,1,11,0,10,7,9,5,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x32a92940949c68a41852082102),(4,p 0x194c94a02908),(4,p 0x154c94a02108)] ?_
  decide +kernel

theorem step245610 : Forces 13 101 12 [3,1,0,11,10,7,9,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step245611 : Forces 13 101 12 [3,1,0,0,10,7,9,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step245612 : Forces 13 101 12 [3,1,0,0,10,7,9,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160930 : Forces 13 101 11 [3,1,0,0,10,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245609⟩, step245610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245611⟩, step245612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245613 : Forces 13 101 12 [3,1,0,0,0,7,9,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step245614 : Forces 13 101 12 [3,1,11,0,0,7,9,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341696 : Forces 13 101 13 [3,1,0,11,0,7,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341697 : Forces 13 101 13 [3,1,12,11,0,7,9,5,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step400109 : Forces 13 101 14 [3,1,0,11,12,7,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400110 : Forces 13 101 14 [3,1,13,11,12,7,9,5,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step400111 : Forces 13 101 14 [3,1,0,11,12,7,9,5,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step341698 : Forces 13 101 13 [3,1,0,11,12,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341699 : Forces 13 101 13 [3,1,0,11,0,7,9,5,10,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step245615 : Forces 13 101 12 [3,1,0,11,0,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341697⟩, True.intro⟩, step341698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341700 : Forces 13 101 13 [3,1,0,0,11,7,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341701 : Forces 13 101 13 [3,1,12,0,11,7,9,5,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step400112 : Forces 13 101 14 [3,1,0,12,11,7,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400113 : Forces 13 101 14 [3,1,13,12,11,7,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step400114 : Forces 13 101 14 [3,1,0,12,11,7,9,5,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step341702 : Forces 13 101 13 [3,1,0,12,11,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341703 : Forces 13 101 13 [3,1,0,0,11,7,9,5,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step245616 : Forces 13 101 12 [3,1,0,0,11,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341701⟩, step341702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245617 : Forces 13 101 12 [3,1,0,0,0,7,9,5,10,11,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step160931 : Forces 13 101 11 [3,1,0,0,0,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245614⟩, step245615⟩, step245616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160932 : Forces 13 101 11 [3,1,0,0,0,7,9,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step96174 : Forces 13 101 10 [3,1,0,0,0,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160928⟩, step160929⟩, step160930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160931⟩, step160932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160933 : Forces 13 101 11 [3,1,0,0,0,7,0,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step160934 : Forces 13 101 11 [3,1,10,0,0,7,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step245618 : Forces 13 101 12 [3,1,0,10,0,7,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step400115 : Forces 13 101 14 [3,1,11,10,0,7,0,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step449049 : Forces 13 101 17 [3,1,11,10,13,7,0,5,9,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449050 : Forces 13 101 17 [3,1,11,10,13,7,16,5,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step449051 : Forces 13 101 17 [3,1,11,10,13,7,0,5,9,16,6,2] [] Required := by
  refine collision 1 4 9 11 22 ?_
  decide +kernel

theorem step443794 : Forces 13 101 16 [3,1,11,10,13,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step449049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449050⟩, True.intro⟩, True.intro⟩, step449051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430646 : Forces 13 101 15 [3,1,11,10,13,7,0,5,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step443794
  decide +kernel

theorem step400116 : Forces 13 101 14 [3,1,11,10,13,7,0,5,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step430646
  decide +kernel

theorem step400117 : Forces 13 101 14 [3,1,11,10,0,7,13,5,9,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step400118 : Forces 13 101 14 [3,1,11,10,0,7,0,5,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step341704 : Forces 13 101 13 [3,1,11,10,0,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400116⟩, True.intro⟩, step400117⟩, True.intro⟩, True.intro⟩, step400118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245619 : Forces 13 101 12 [3,1,11,10,0,7,0,5,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step341704
  decide +kernel

theorem step341705 : Forces 13 101 13 [3,1,0,10,11,7,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341706 : Forces 13 101 13 [3,1,12,10,11,7,0,5,9,0,6,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step400119 : Forces 13 101 14 [3,1,0,10,11,7,12,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400120 : Forces 13 101 14 [3,1,13,10,11,7,12,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400121 : Forces 13 101 14 [3,1,0,10,11,7,12,5,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step341707 : Forces 13 101 13 [3,1,0,10,11,7,12,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341708 : Forces 13 101 13 [3,1,0,10,11,7,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step245620 : Forces 13 101 12 [3,1,0,10,11,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341707⟩, True.intro⟩, True.intro⟩, step341708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341709 : Forces 13 101 13 [3,1,0,10,0,7,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341710 : Forces 13 101 13 [3,1,12,10,0,7,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400122 : Forces 13 101 14 [3,1,0,10,12,7,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400123 : Forces 13 101 14 [3,1,13,10,12,7,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400124 : Forces 13 101 14 [3,1,0,10,12,7,11,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341711 : Forces 13 101 13 [3,1,0,10,12,7,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341712 : Forces 13 101 13 [3,1,0,10,0,7,11,5,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step245621 : Forces 13 101 12 [3,1,0,10,0,7,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341710⟩, True.intro⟩, step341711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245622 : Forces 13 101 12 [3,1,0,10,0,7,0,5,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step160935 : Forces 13 101 11 [3,1,0,10,0,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245619⟩, True.intro⟩, step245620⟩, True.intro⟩, step245621⟩, True.intro⟩, True.intro⟩, step245622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245623 : Forces 13 101 12 [3,1,0,0,10,7,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245624 : Forces 13 101 12 [3,1,11,0,10,7,0,5,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step341713 : Forces 13 101 13 [3,1,0,11,10,7,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341714 : Forces 13 101 13 [3,1,12,11,10,7,0,5,9,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step341715 : Forces 13 101 13 [3,1,0,11,10,7,12,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step341716 : Forces 13 101 13 [3,1,0,11,10,7,0,5,9,12,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step245625 : Forces 13 101 12 [3,1,0,11,10,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341715⟩, True.intro⟩, True.intro⟩, step341716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341717 : Forces 13 101 13 [3,1,0,0,10,7,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341718 : Forces 13 101 13 [3,1,12,0,10,7,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400125 : Forces 13 101 14 [3,1,0,12,10,7,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400126 : Forces 13 101 14 [3,1,13,12,10,7,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400127 : Forces 13 101 14 [3,1,0,12,10,7,11,5,9,13,6,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step341719 : Forces 13 101 13 [3,1,0,12,10,7,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341720 : Forces 13 101 13 [3,1,0,0,10,7,11,5,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step245626 : Forces 13 101 12 [3,1,0,0,10,7,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341718⟩, step341719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245627 : Forces 13 101 12 [3,1,0,0,10,7,0,5,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160936 : Forces 13 101 11 [3,1,0,0,10,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245624⟩, step245625⟩, True.intro⟩, True.intro⟩, step245626⟩, True.intro⟩, True.intro⟩, step245627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245628 : Forces 13 101 12 [3,1,0,0,0,7,10,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step245629 : Forces 13 101 12 [3,1,11,0,0,7,10,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341721 : Forces 13 101 13 [3,1,0,11,0,7,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step341722 : Forces 13 101 13 [3,1,12,11,0,7,10,5,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step400128 : Forces 13 101 14 [3,1,0,11,12,7,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400129 : Forces 13 101 14 [3,1,13,11,12,7,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400130 : Forces 13 101 14 [3,1,0,11,12,7,10,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341723 : Forces 13 101 13 [3,1,0,11,12,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341724 : Forces 13 101 13 [3,1,0,11,0,7,10,5,9,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step245630 : Forces 13 101 12 [3,1,0,11,0,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341722⟩, True.intro⟩, step341723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341725 : Forces 13 101 13 [3,1,0,0,11,7,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341726 : Forces 13 101 13 [3,1,12,0,11,7,10,5,9,0,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x64b52458841842082102),(2222,p 0xb5282108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step400131 : Forces 13 101 14 [3,1,0,12,11,7,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400132 : Forces 13 101 14 [3,1,13,12,11,7,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400133 : Forces 13 101 14 [3,1,0,12,11,7,10,5,9,13,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step341727 : Forces 13 101 13 [3,1,0,12,11,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341728 : Forces 13 101 13 [3,1,0,0,11,7,10,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step245631 : Forces 13 101 12 [3,1,0,0,11,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341726⟩, step341727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245632 : Forces 13 101 12 [3,1,0,0,0,7,10,5,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160937 : Forces 13 101 11 [3,1,0,0,0,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245629⟩, step245630⟩, step245631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160938 : Forces 13 101 11 [3,1,0,0,0,7,0,5,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step96175 : Forces 13 101 10 [3,1,0,0,0,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step160933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160934⟩, step160935⟩, step160936⟩, True.intro⟩, step160937⟩, True.intro⟩, True.intro⟩, step160938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160939 : Forces 13 101 11 [3,1,0,0,0,7,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step160940 : Forces 13 101 11 [3,1,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0xa92941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x264a501ce71a2108),(3,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step245633 : Forces 13 101 12 [3,1,0,10,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245634 : Forces 13 101 12 [3,1,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step341729 : Forces 13 101 13 [3,1,0,10,11,7,0,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341730 : Forces 13 101 13 [3,1,12,10,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc)] ?_
  decide +kernel

theorem step341731 : Forces 13 101 13 [3,1,0,10,11,7,12,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step341732 : Forces 13 101 13 [3,1,0,10,11,7,0,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245635 : Forces 13 101 12 [3,1,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step341729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341731⟩, True.intro⟩, step341732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341733 : Forces 13 101 13 [3,1,0,10,0,7,11,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341734 : Forces 13 101 13 [3,1,12,10,0,7,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400134 : Forces 13 101 14 [3,1,0,10,12,7,11,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400135 : Forces 13 101 14 [3,1,13,10,12,7,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step400136 : Forces 13 101 14 [3,1,0,10,12,7,11,5,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step341735 : Forces 13 101 13 [3,1,0,10,12,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step400134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341736 : Forces 13 101 13 [3,1,0,10,0,7,11,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245636 : Forces 13 101 12 [3,1,0,10,0,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step341733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341734⟩, True.intro⟩, step341735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245637 : Forces 13 101 12 [3,1,0,10,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step160941 : Forces 13 101 11 [3,1,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step245633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245634⟩, True.intro⟩, step245635⟩, True.intro⟩, step245636⟩, True.intro⟩, step245637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160942 : Forces 13 101 11 [3,1,0,0,10,7,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160943 : Forces 13 101 11 [3,1,0,0,0,7,10,5,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step160944 : Forces 13 101 11 [3,1,0,0,0,7,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96176 : Forces 13 101 10 [3,1,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step160939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160940⟩, step160941⟩, step160942⟩, True.intro⟩, step160943⟩, True.intro⟩, step160944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46865 : Forces 13 101 9 [3,1,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96171⟩, step96172⟩, step96173⟩, True.intro⟩, step96174⟩, True.intro⟩, step96175⟩, step96176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20455 : Forces 13 101 8 [3,1,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46865
  decide +kernel

end Pure13L101
