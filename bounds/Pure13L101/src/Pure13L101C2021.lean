import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97039 : Forces 13 101 10 [3,1,0,0,0,8,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97040 : Forces 13 101 10 [3,1,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step162570 : Forces 13 101 11 [3,1,0,9,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162571 : Forces 13 101 11 [3,1,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step248682 : Forces 13 101 12 [3,1,0,9,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step248683 : Forces 13 101 12 [3,1,11,9,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step248684 : Forces 13 101 12 [3,1,0,9,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step345648 : Forces 13 101 13 [3,1,0,9,10,8,0,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345649 : Forces 13 101 13 [3,1,12,9,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step345650 : Forces 13 101 13 [3,1,0,9,10,8,12,6,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step345651 : Forces 13 101 13 [3,1,0,9,10,8,0,6,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248685 : Forces 13 101 12 [3,1,0,9,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345650⟩, True.intro⟩, True.intro⟩, step345651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248686 : Forces 13 101 12 [3,1,0,9,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162572 : Forces 13 101 11 [3,1,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248684⟩, True.intro⟩, step248685⟩, step248686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248687 : Forces 13 101 12 [3,1,0,9,0,8,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248688 : Forces 13 101 12 [3,1,11,9,0,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step345652 : Forces 13 101 13 [3,1,0,9,11,8,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345653 : Forces 13 101 13 [3,1,12,9,11,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345654 : Forces 13 101 13 [3,1,0,9,11,8,10,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step345655 : Forces 13 101 13 [3,1,0,9,11,8,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248689 : Forces 13 101 12 [3,1,0,9,11,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345654⟩, step345655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345656 : Forces 13 101 13 [3,1,0,9,0,8,10,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345657 : Forces 13 101 13 [3,1,12,9,0,8,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402270 : Forces 13 101 14 [3,1,0,9,12,8,10,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402271 : Forces 13 101 14 [3,1,13,9,12,8,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402272 : Forces 13 101 14 [3,1,0,9,12,8,10,6,11,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345658 : Forces 13 101 13 [3,1,0,9,12,8,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345659 : Forces 13 101 13 [3,1,0,9,0,8,10,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248690 : Forces 13 101 12 [3,1,0,9,0,8,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345657⟩, True.intro⟩, step345658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248691 : Forces 13 101 12 [3,1,0,9,0,8,10,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162573 : Forces 13 101 11 [3,1,0,9,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248688⟩, True.intro⟩, step248689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248690⟩, step248691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248692 : Forces 13 101 12 [3,1,0,9,0,8,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step402273 : Forces 13 101 14 [3,1,11,9,0,8,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step402274 : Forces 13 101 14 [3,1,11,9,13,8,0,6,10,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step402275 : Forces 13 101 14 [3,1,11,9,0,8,13,6,10,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step402276 : Forces 13 101 14 [3,1,11,9,0,8,0,6,10,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step345660 : Forces 13 101 13 [3,1,11,9,0,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step402273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402274⟩, True.intro⟩, step402275⟩, True.intro⟩, True.intro⟩, step402276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248693 : Forces 13 101 12 [3,1,11,9,0,8,0,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345660
  decide +kernel

theorem step345661 : Forces 13 101 13 [3,1,0,9,11,8,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345662 : Forces 13 101 13 [3,1,12,9,11,8,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345663 : Forces 13 101 13 [3,1,0,9,11,8,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345664 : Forces 13 101 13 [3,1,0,9,11,8,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248694 : Forces 13 101 12 [3,1,0,9,11,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345663⟩, True.intro⟩, True.intro⟩, step345664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345665 : Forces 13 101 13 [3,1,0,9,0,8,11,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345666 : Forces 13 101 13 [3,1,12,9,0,8,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402277 : Forces 13 101 14 [3,1,0,9,12,8,11,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402278 : Forces 13 101 14 [3,1,13,9,12,8,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402279 : Forces 13 101 14 [3,1,0,9,12,8,11,6,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345667 : Forces 13 101 13 [3,1,0,9,12,8,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step402277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345668 : Forces 13 101 13 [3,1,0,9,0,8,11,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248695 : Forces 13 101 12 [3,1,0,9,0,8,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345666⟩, True.intro⟩, step345667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248696 : Forces 13 101 12 [3,1,0,9,0,8,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162574 : Forces 13 101 11 [3,1,0,9,0,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248693⟩, True.intro⟩, step248694⟩, True.intro⟩, step248695⟩, True.intro⟩, True.intro⟩, step248696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248697 : Forces 13 101 12 [3,1,0,9,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248698 : Forces 13 101 12 [3,1,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345669 : Forces 13 101 13 [3,1,0,9,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345670 : Forces 13 101 13 [3,1,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc)] ?_
  decide +kernel

theorem step345671 : Forces 13 101 13 [3,1,0,9,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step345672 : Forces 13 101 13 [3,1,0,9,11,8,0,6,12,10,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step248699 : Forces 13 101 12 [3,1,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step345669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345671⟩, True.intro⟩, step345672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248700 : Forces 13 101 12 [3,1,0,9,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step248701 : Forces 13 101 12 [3,1,0,9,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162575 : Forces 13 101 11 [3,1,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step248697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248698⟩, True.intro⟩, step248699⟩, True.intro⟩, step248700⟩, True.intro⟩, step248701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97041 : Forces 13 101 10 [3,1,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162571⟩, True.intro⟩, step162572⟩, True.intro⟩, step162573⟩, True.intro⟩, step162574⟩, step162575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162576 : Forces 13 101 11 [3,1,0,0,9,8,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step345673 : Forces 13 101 13 [3,1,10,0,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step402280 : Forces 13 101 14 [3,1,10,12,9,8,0,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step402281 : Forces 13 101 14 [3,1,10,12,9,8,13,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step444125 : Forces 13 101 16 [3,1,10,12,9,8,0,6,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444126 : Forces 13 101 16 [3,1,10,12,9,8,15,6,13,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step444127 : Forces 13 101 16 [3,1,10,12,9,8,0,6,13,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431350 : Forces 13 101 15 [3,1,10,12,9,8,0,6,13,0,5,2] [] Required := by
  refine splitGap ?_ step444125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444126⟩, True.intro⟩, True.intro⟩, step444127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402282 : Forces 13 101 14 [3,1,10,12,9,8,0,6,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431350
  decide +kernel

theorem step402283 : Forces 13 101 14 [3,1,10,12,9,8,0,6,0,13,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x1325282239cc),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step345674 : Forces 13 101 13 [3,1,10,12,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step402280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402281⟩, True.intro⟩, step402282⟩, step402283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402284 : Forces 13 101 14 [3,1,10,0,9,8,12,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step444128 : Forces 13 101 16 [3,1,10,13,9,8,12,6,0,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step444129 : Forces 13 101 16 [3,1,10,13,9,8,12,6,15,0,5,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step444130 : Forces 13 101 16 [3,1,10,13,9,8,12,6,0,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step431351 : Forces 13 101 15 [3,1,10,13,9,8,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step444128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444129⟩, step444130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402285 : Forces 13 101 14 [3,1,10,13,9,8,12,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431351
  decide +kernel

theorem step444131 : Forces 13 101 16 [3,1,10,0,9,8,12,6,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444132 : Forces 13 101 16 [3,1,10,15,9,8,12,6,13,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step444133 : Forces 13 101 16 [3,1,10,0,9,8,12,6,13,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step431352 : Forces 13 101 15 [3,1,10,0,9,8,12,6,13,0,5,2] [] Required := by
  refine splitGap ?_ step444131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402286 : Forces 13 101 14 [3,1,10,0,9,8,12,6,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431352
  decide +kernel

theorem step402287 : Forces 13 101 14 [3,1,10,0,9,8,12,6,0,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step345675 : Forces 13 101 13 [3,1,10,0,9,8,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step402284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402286⟩, step402287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402288 : Forces 13 101 14 [3,1,10,0,9,8,0,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step444134 : Forces 13 101 16 [3,1,10,13,9,8,0,6,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444135 : Forces 13 101 16 [3,1,10,13,9,8,15,6,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step444136 : Forces 13 101 16 [3,1,10,13,9,8,0,6,12,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step431353 : Forces 13 101 15 [3,1,10,13,9,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step444134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444135⟩, True.intro⟩, True.intro⟩, step444136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402289 : Forces 13 101 14 [3,1,10,13,9,8,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431353
  decide +kernel

theorem step444137 : Forces 13 101 16 [3,1,10,0,9,8,13,6,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449107 : Forces 13 101 17 [3,1,10,15,9,8,13,6,12,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449108 : Forces 13 101 17 [3,1,10,15,9,8,13,6,12,16,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step444138 : Forces 13 101 16 [3,1,10,15,9,8,13,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step449107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444139 : Forces 13 101 16 [3,1,10,0,9,8,13,6,12,15,5,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step431354 : Forces 13 101 15 [3,1,10,0,9,8,13,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step444137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402290 : Forces 13 101 14 [3,1,10,0,9,8,13,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431354
  decide +kernel

theorem step402291 : Forces 13 101 14 [3,1,10,0,9,8,0,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step345676 : Forces 13 101 13 [3,1,10,0,9,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step402288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402289⟩, True.intro⟩, True.intro⟩, step402290⟩, True.intro⟩, True.intro⟩, step402291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345677 : Forces 13 101 13 [3,1,10,0,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248702 : Forces 13 101 12 [3,1,10,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step345674⟩, True.intro⟩, True.intro⟩, step345675⟩, True.intro⟩, step345676⟩, step345677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162577 : Forces 13 101 11 [3,1,10,0,9,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step248702
  decide +kernel

theorem step248703 : Forces 13 101 12 [3,1,0,10,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step248704 : Forces 13 101 12 [3,1,11,10,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step248705 : Forces 13 101 12 [3,1,0,10,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step248706 : Forces 13 101 12 [3,1,0,10,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step345678 : Forces 13 101 13 [3,1,0,10,9,8,0,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345679 : Forces 13 101 13 [3,1,12,10,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345680 : Forces 13 101 13 [3,1,0,10,9,8,12,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step345681 : Forces 13 101 13 [3,1,0,10,9,8,0,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248707 : Forces 13 101 12 [3,1,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step345678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345680⟩, True.intro⟩, step345681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162578 : Forces 13 101 11 [3,1,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248705⟩, True.intro⟩, step248706⟩, step248707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248708 : Forces 13 101 12 [3,1,0,0,9,8,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248709 : Forces 13 101 12 [3,1,11,0,9,8,10,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step345682 : Forces 13 101 13 [3,1,0,11,9,8,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345683 : Forces 13 101 13 [3,1,12,11,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345684 : Forces 13 101 13 [3,1,0,11,9,8,10,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step345685 : Forces 13 101 13 [3,1,0,11,9,8,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248710 : Forces 13 101 12 [3,1,0,11,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345684⟩, step345685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248711 : Forces 13 101 12 [3,1,0,0,9,8,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step248712 : Forces 13 101 12 [3,1,0,0,9,8,10,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162579 : Forces 13 101 11 [3,1,0,0,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248709⟩, step248710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248711⟩, step248712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248713 : Forces 13 101 12 [3,1,0,0,9,8,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step402292 : Forces 13 101 14 [3,1,11,0,9,8,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step431355 : Forces 13 101 15 [3,1,11,13,9,8,0,6,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431356 : Forces 13 101 15 [3,1,11,13,9,8,14,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431357 : Forces 13 101 15 [3,1,11,13,9,8,0,6,10,14,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step402293 : Forces 13 101 14 [3,1,11,13,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step431355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431356⟩, True.intro⟩, True.intro⟩, step431357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431358 : Forces 13 101 15 [3,1,11,0,9,8,13,6,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431359 : Forces 13 101 15 [3,1,11,14,9,8,13,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step431360 : Forces 13 101 15 [3,1,11,0,9,8,13,6,10,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step402294 : Forces 13 101 14 [3,1,11,0,9,8,13,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step431358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402295 : Forces 13 101 14 [3,1,11,0,9,8,0,6,10,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step345686 : Forces 13 101 13 [3,1,11,0,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step402292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402293⟩, True.intro⟩, True.intro⟩, step402294⟩, True.intro⟩, True.intro⟩, step402295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248714 : Forces 13 101 12 [3,1,11,0,9,8,0,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345686
  decide +kernel

theorem step345687 : Forces 13 101 13 [3,1,0,11,9,8,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345688 : Forces 13 101 13 [3,1,12,11,9,8,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345689 : Forces 13 101 13 [3,1,0,11,9,8,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345690 : Forces 13 101 13 [3,1,0,11,9,8,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248715 : Forces 13 101 12 [3,1,0,11,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345689⟩, True.intro⟩, True.intro⟩, step345690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248716 : Forces 13 101 12 [3,1,0,0,9,8,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step248717 : Forces 13 101 12 [3,1,0,0,9,8,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162580 : Forces 13 101 11 [3,1,0,0,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248714⟩, step248715⟩, True.intro⟩, True.intro⟩, step248716⟩, True.intro⟩, True.intro⟩, step248717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162581 : Forces 13 101 11 [3,1,0,0,9,8,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step97042 : Forces 13 101 10 [3,1,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162577⟩, step162578⟩, True.intro⟩, True.intro⟩, step162579⟩, True.intro⟩, step162580⟩, step162581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162582 : Forces 13 101 11 [3,1,0,0,0,8,9,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step162583 : Forces 13 101 11 [3,1,10,0,0,8,9,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x32992940d24420c2104),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step248718 : Forces 13 101 12 [3,1,0,10,0,8,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248719 : Forces 13 101 12 [3,1,11,10,0,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345691 : Forces 13 101 13 [3,1,0,10,11,8,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345692 : Forces 13 101 13 [3,1,12,10,11,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step402296 : Forces 13 101 14 [3,1,0,10,11,8,9,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402297 : Forces 13 101 14 [3,1,13,10,11,8,9,6,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step402298 : Forces 13 101 14 [3,1,0,10,11,8,9,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step345693 : Forces 13 101 13 [3,1,0,10,11,8,9,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step402296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345694 : Forces 13 101 13 [3,1,0,10,11,8,9,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248720 : Forces 13 101 12 [3,1,0,10,11,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345693⟩, step345694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248721 : Forces 13 101 12 [3,1,0,10,0,8,9,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step345695 : Forces 13 101 13 [3,1,0,10,0,8,9,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345696 : Forces 13 101 13 [3,1,12,10,0,8,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402299 : Forces 13 101 14 [3,1,0,10,12,8,9,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402300 : Forces 13 101 14 [3,1,13,10,12,8,9,6,0,11,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step402301 : Forces 13 101 14 [3,1,0,10,12,8,9,6,13,11,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step345697 : Forces 13 101 13 [3,1,0,10,12,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step402299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345698 : Forces 13 101 13 [3,1,0,10,0,8,9,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248722 : Forces 13 101 12 [3,1,0,10,0,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step345695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345696⟩, True.intro⟩, step345697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162584 : Forces 13 101 11 [3,1,0,10,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248719⟩, True.intro⟩, step248720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248721⟩, step248722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248723 : Forces 13 101 12 [3,1,0,0,10,8,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248724 : Forces 13 101 12 [3,1,11,0,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345699 : Forces 13 101 13 [3,1,0,11,10,8,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345700 : Forces 13 101 13 [3,1,12,11,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step345701 : Forces 13 101 13 [3,1,0,11,10,8,9,6,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step345702 : Forces 13 101 13 [3,1,0,11,10,8,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248725 : Forces 13 101 12 [3,1,0,11,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345701⟩, step345702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248726 : Forces 13 101 12 [3,1,0,0,10,8,9,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step248727 : Forces 13 101 12 [3,1,0,0,10,8,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162585 : Forces 13 101 11 [3,1,0,0,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248724⟩, step248725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248726⟩, step248727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248728 : Forces 13 101 12 [3,1,0,0,0,8,9,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248729 : Forces 13 101 12 [3,1,11,0,0,8,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345703 : Forces 13 101 13 [3,1,0,11,0,8,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345704 : Forces 13 101 13 [3,1,12,11,0,8,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345705 : Forces 13 101 13 [3,1,0,11,12,8,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step345706 : Forces 13 101 13 [3,1,0,11,0,8,9,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248730 : Forces 13 101 12 [3,1,0,11,0,8,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345704⟩, True.intro⟩, step345705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345707 : Forces 13 101 13 [3,1,0,0,11,8,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345708 : Forces 13 101 13 [3,1,12,0,11,8,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345709 : Forces 13 101 13 [3,1,0,12,11,8,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step345710 : Forces 13 101 13 [3,1,0,0,11,8,9,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248731 : Forces 13 101 12 [3,1,0,0,11,8,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345708⟩, step345709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248732 : Forces 13 101 12 [3,1,0,0,0,8,9,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162586 : Forces 13 101 11 [3,1,0,0,0,8,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248729⟩, step248730⟩, step248731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162587 : Forces 13 101 11 [3,1,0,0,0,8,9,6,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step97043 : Forces 13 101 10 [3,1,0,0,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162583⟩, step162584⟩, step162585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162586⟩, step162587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162588 : Forces 13 101 11 [3,1,0,0,0,8,0,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162589 : Forces 13 101 11 [3,1,10,0,0,8,0,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step248733 : Forces 13 101 12 [3,1,0,10,0,8,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248734 : Forces 13 101 12 [3,1,11,10,0,8,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345711 : Forces 13 101 13 [3,1,0,10,11,8,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step431361 : Forces 13 101 15 [3,1,12,10,11,8,0,6,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431362 : Forces 13 101 15 [3,1,12,10,11,8,14,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431363 : Forces 13 101 15 [3,1,12,10,11,8,0,6,9,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402302 : Forces 13 101 14 [3,1,12,10,11,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step431361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431362⟩, True.intro⟩, True.intro⟩, step431363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345712 : Forces 13 101 13 [3,1,12,10,11,8,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402302
  decide +kernel

theorem step402303 : Forces 13 101 14 [3,1,0,10,11,8,12,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402304 : Forces 13 101 14 [3,1,13,10,11,8,12,6,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step402305 : Forces 13 101 14 [3,1,0,10,11,8,12,6,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step345713 : Forces 13 101 13 [3,1,0,10,11,8,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345714 : Forces 13 101 13 [3,1,0,10,11,8,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248735 : Forces 13 101 12 [3,1,0,10,11,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345713⟩, True.intro⟩, True.intro⟩, step345714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345715 : Forces 13 101 13 [3,1,0,10,0,8,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345716 : Forces 13 101 13 [3,1,12,10,0,8,11,6,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step402306 : Forces 13 101 14 [3,1,0,10,12,8,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402307 : Forces 13 101 14 [3,1,13,10,12,8,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402308 : Forces 13 101 14 [3,1,0,10,12,8,11,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345717 : Forces 13 101 13 [3,1,0,10,12,8,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345718 : Forces 13 101 13 [3,1,0,10,0,8,11,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248736 : Forces 13 101 12 [3,1,0,10,0,8,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345716⟩, True.intro⟩, step345717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248737 : Forces 13 101 12 [3,1,0,10,0,8,0,6,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162590 : Forces 13 101 11 [3,1,0,10,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248734⟩, True.intro⟩, step248735⟩, True.intro⟩, step248736⟩, True.intro⟩, True.intro⟩, step248737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248738 : Forces 13 101 12 [3,1,0,0,10,8,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step248739 : Forces 13 101 12 [3,1,11,0,10,8,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345719 : Forces 13 101 13 [3,1,0,11,10,8,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step431364 : Forces 13 101 15 [3,1,12,11,10,8,0,6,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431365 : Forces 13 101 15 [3,1,12,11,10,8,14,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431366 : Forces 13 101 15 [3,1,12,11,10,8,0,6,9,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402309 : Forces 13 101 14 [3,1,12,11,10,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step431364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431365⟩, True.intro⟩, True.intro⟩, step431366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345720 : Forces 13 101 13 [3,1,12,11,10,8,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402309
  decide +kernel

theorem step345721 : Forces 13 101 13 [3,1,0,11,10,8,12,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step345722 : Forces 13 101 13 [3,1,0,11,10,8,0,6,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step248740 : Forces 13 101 12 [3,1,0,11,10,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345721⟩, True.intro⟩, True.intro⟩, step345722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345723 : Forces 13 101 13 [3,1,0,0,10,8,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345724 : Forces 13 101 13 [3,1,12,0,10,8,11,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step402310 : Forces 13 101 14 [3,1,0,12,10,8,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402311 : Forces 13 101 14 [3,1,13,12,10,8,11,6,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step402312 : Forces 13 101 14 [3,1,0,12,10,8,11,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step345725 : Forces 13 101 13 [3,1,0,12,10,8,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345726 : Forces 13 101 13 [3,1,0,0,10,8,11,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248741 : Forces 13 101 12 [3,1,0,0,10,8,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345724⟩, step345725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248742 : Forces 13 101 12 [3,1,0,0,10,8,0,6,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162591 : Forces 13 101 11 [3,1,0,0,10,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248739⟩, step248740⟩, True.intro⟩, True.intro⟩, step248741⟩, True.intro⟩, True.intro⟩, step248742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248743 : Forces 13 101 12 [3,1,0,0,0,8,10,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248744 : Forces 13 101 12 [3,1,11,0,0,8,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345727 : Forces 13 101 13 [3,1,0,11,0,8,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345728 : Forces 13 101 13 [3,1,12,11,0,8,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402313 : Forces 13 101 14 [3,1,0,11,12,8,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402314 : Forces 13 101 14 [3,1,13,11,12,8,10,6,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step402315 : Forces 13 101 14 [3,1,0,11,12,8,10,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345729 : Forces 13 101 13 [3,1,0,11,12,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345730 : Forces 13 101 13 [3,1,0,11,0,8,10,6,9,12,5,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step248745 : Forces 13 101 12 [3,1,0,11,0,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345728⟩, True.intro⟩, step345729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345731 : Forces 13 101 13 [3,1,0,0,11,8,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345732 : Forces 13 101 13 [3,1,12,0,11,8,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402316 : Forces 13 101 14 [3,1,0,12,11,8,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402317 : Forces 13 101 14 [3,1,13,12,11,8,10,6,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step402318 : Forces 13 101 14 [3,1,0,12,11,8,10,6,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step345733 : Forces 13 101 13 [3,1,0,12,11,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345734 : Forces 13 101 13 [3,1,0,0,11,8,10,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248746 : Forces 13 101 12 [3,1,0,0,11,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345732⟩, step345733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248747 : Forces 13 101 12 [3,1,0,0,0,8,10,6,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162592 : Forces 13 101 11 [3,1,0,0,0,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248744⟩, step248745⟩, step248746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162593 : Forces 13 101 11 [3,1,0,0,0,8,0,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step97044 : Forces 13 101 10 [3,1,0,0,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step162588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162589⟩, step162590⟩, step162591⟩, True.intro⟩, step162592⟩, True.intro⟩, True.intro⟩, step162593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162594 : Forces 13 101 11 [3,1,0,0,0,8,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162595 : Forces 13 101 11 [3,1,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step248748 : Forces 13 101 12 [3,1,0,10,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248749 : Forces 13 101 12 [3,1,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step345735 : Forces 13 101 13 [3,1,0,10,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345736 : Forces 13 101 13 [3,1,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402319 : Forces 13 101 14 [3,1,0,10,11,8,12,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402320 : Forces 13 101 14 [3,1,13,10,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402321 : Forces 13 101 14 [3,1,0,10,11,8,12,6,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step345737 : Forces 13 101 13 [3,1,0,10,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step402319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345738 : Forces 13 101 13 [3,1,0,10,11,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step248750 : Forces 13 101 12 [3,1,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345737⟩, True.intro⟩, step345738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345739 : Forces 13 101 13 [3,1,0,10,0,8,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345740 : Forces 13 101 13 [3,1,12,10,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402322 : Forces 13 101 14 [3,1,0,10,12,8,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402323 : Forces 13 101 14 [3,1,13,10,12,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402324 : Forces 13 101 14 [3,1,0,10,12,8,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step345741 : Forces 13 101 13 [3,1,0,10,12,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step402322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345742 : Forces 13 101 13 [3,1,0,10,0,8,11,6,12,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step248751 : Forces 13 101 12 [3,1,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345740⟩, True.intro⟩, step345741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248752 : Forces 13 101 12 [3,1,0,10,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162596 : Forces 13 101 11 [3,1,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step248748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248749⟩, True.intro⟩, step248750⟩, True.intro⟩, step248751⟩, True.intro⟩, step248752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248753 : Forces 13 101 12 [3,1,0,0,10,8,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step248754 : Forces 13 101 12 [3,1,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step345743 : Forces 13 101 13 [3,1,0,11,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345744 : Forces 13 101 13 [3,1,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345745 : Forces 13 101 13 [3,1,0,11,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step345746 : Forces 13 101 13 [3,1,0,11,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step248755 : Forces 13 101 12 [3,1,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345745⟩, True.intro⟩, step345746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345747 : Forces 13 101 13 [3,1,0,0,10,8,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step345748 : Forces 13 101 13 [3,1,12,0,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402325 : Forces 13 101 14 [3,1,0,12,10,8,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402326 : Forces 13 101 14 [3,1,13,12,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402327 : Forces 13 101 14 [3,1,0,12,10,8,11,6,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step345749 : Forces 13 101 13 [3,1,0,12,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step402325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345750 : Forces 13 101 13 [3,1,0,0,10,8,11,6,12,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step248756 : Forces 13 101 12 [3,1,0,0,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345748⟩, step345749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248757 : Forces 13 101 12 [3,1,0,0,10,8,0,6,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step162597 : Forces 13 101 11 [3,1,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step248753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248754⟩, step248755⟩, True.intro⟩, True.intro⟩, step248756⟩, True.intro⟩, step248757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162598 : Forces 13 101 11 [3,1,0,0,0,8,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step162599 : Forces 13 101 11 [3,1,0,0,0,8,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step97045 : Forces 13 101 10 [3,1,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step162594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162595⟩, step162596⟩, step162597⟩, True.intro⟩, step162598⟩, True.intro⟩, step162599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47227 : Forces 13 101 9 [3,1,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step97039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97040⟩, step97041⟩, step97042⟩, True.intro⟩, step97043⟩, True.intro⟩, step97044⟩, step97045⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
