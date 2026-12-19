import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13482 : Forces 14 118 10 [1,6,8,0,0,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a278c41852082902),(2,p 0x1b6d529282689e68841842082102),(2,p 0x1b55325282279a2108)] ?_
  decide +kernel

theorem step13483 : Forces 14 118 10 [1,6,8,9,0,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(175,p 0xdb6a9494154d11ca40c51852882942),(1053,p 0x36daa52504d13462902946),(176,p 0x36aaa52504d13452902946),(526,p 0x1b55529282279a2948),(175,p 0x1b55525282279a2948)] ?_
  decide +kernel

theorem step25757 : Forces 14 118 11 [1,6,8,0,9,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step25758 : Forces 14 118 11 [1,6,8,10,9,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step47684 : Forces 14 118 12 [1,6,8,0,9,10,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step47685 : Forces 14 118 12 [1,6,8,11,9,10,0,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step47686 : Forces 14 118 12 [1,6,8,0,9,10,11,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47687 : Forces 14 118 12 [1,6,8,0,9,10,0,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step86034 : Forces 14 118 13 [1,6,8,0,9,10,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86035 : Forces 14 118 13 [1,6,8,12,9,10,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132550 : Forces 14 118 14 [1,6,8,0,9,10,12,4,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132551 : Forces 14 118 14 [1,6,8,13,9,10,12,4,0,11,0,2,3] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step186412 : Forces 14 118 19 [1,6,8,0,9,10,12,4,13,11,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186413 : Forces 14 118 19 [1,6,8,18,9,10,12,4,13,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step186414 : Forces 14 118 19 [1,6,8,0,9,10,12,4,13,11,18,2,3] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step184892 : Forces 14 118 18 [1,6,8,0,9,10,12,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step186412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180667 : Forces 14 118 17 [1,6,8,0,9,10,12,4,13,11,0,2,3] [] Required := by
  refine advance 7 9 ?_ step184892
  decide +kernel

theorem step173648 : Forces 14 118 16 [1,6,8,0,9,10,12,4,13,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step180667
  decide +kernel

theorem step160532 : Forces 14 118 15 [1,6,8,0,9,10,12,4,13,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173648
  decide +kernel

theorem step132552 : Forces 14 118 14 [1,6,8,0,9,10,12,4,13,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160532
  decide +kernel

theorem step132553 : Forces 14 118 14 [1,6,8,0,9,10,12,4,0,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86036 : Forces 14 118 13 [1,6,8,0,9,10,12,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step132550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132552⟩, True.intro⟩, step132553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132554 : Forces 14 118 14 [1,6,8,0,9,10,0,4,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132555 : Forces 14 118 14 [1,6,8,13,9,10,0,4,12,11,0,2,3] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step132556 : Forces 14 118 14 [1,6,8,0,9,10,13,4,12,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step132557 : Forces 14 118 14 [1,6,8,0,9,10,0,4,12,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86037 : Forces 14 118 13 [1,6,8,0,9,10,0,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step132554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132555⟩, True.intro⟩, True.intro⟩, step132556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86038 : Forces 14 118 13 [1,6,8,0,9,10,0,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47688 : Forces 14 118 12 [1,6,8,0,9,10,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86035⟩, True.intro⟩, True.intro⟩, step86036⟩, True.intro⟩, step86037⟩, True.intro⟩, step86038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47689 : Forces 14 118 12 [1,6,8,0,9,10,0,4,0,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0xdaa525044839858a41842082102),(1,p 0xaa64a504473982108),(1,p 0x2a992940739c2108)] ?_
  decide +kernel

theorem step25759 : Forces 14 118 11 [1,6,8,0,9,10,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47685⟩, True.intro⟩, True.intro⟩, step47686⟩, True.intro⟩, step47687⟩, step47688⟩, step47689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25760 : Forces 14 118 11 [1,6,8,0,9,0,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step25761 : Forces 14 118 11 [1,6,8,0,9,0,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step47690 : Forces 14 118 12 [1,6,8,0,9,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step47691 : Forces 14 118 12 [1,6,8,11,9,0,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step86039 : Forces 14 118 13 [1,6,8,0,9,11,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86040 : Forces 14 118 13 [1,6,8,12,9,11,0,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step132558 : Forces 14 118 14 [1,6,8,0,9,11,12,4,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132559 : Forces 14 118 14 [1,6,8,13,9,11,12,4,0,10,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step132560 : Forces 14 118 14 [1,6,8,0,9,11,12,4,13,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step132561 : Forces 14 118 14 [1,6,8,0,9,11,12,4,0,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86041 : Forces 14 118 13 [1,6,8,0,9,11,12,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step132558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132560⟩, True.intro⟩, step132561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132562 : Forces 14 118 14 [1,6,8,0,9,11,0,4,12,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132563 : Forces 14 118 14 [1,6,8,13,9,11,0,4,12,10,0,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step186415 : Forces 14 118 19 [1,6,8,0,9,11,13,4,12,10,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186416 : Forces 14 118 19 [1,6,8,18,9,11,13,4,12,10,0,2,3] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step186417 : Forces 14 118 19 [1,6,8,0,9,11,13,4,12,10,18,2,3] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step184893 : Forces 14 118 18 [1,6,8,0,9,11,13,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step186415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180668 : Forces 14 118 17 [1,6,8,0,9,11,13,4,12,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step184893
  decide +kernel

theorem step173649 : Forces 14 118 16 [1,6,8,0,9,11,13,4,12,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step180668
  decide +kernel

theorem step160533 : Forces 14 118 15 [1,6,8,0,9,11,13,4,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173649
  decide +kernel

theorem step132564 : Forces 14 118 14 [1,6,8,0,9,11,13,4,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160533
  decide +kernel

theorem step132565 : Forces 14 118 14 [1,6,8,0,9,11,0,4,12,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86042 : Forces 14 118 13 [1,6,8,0,9,11,0,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step132562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132563⟩, True.intro⟩, True.intro⟩, step132564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86043 : Forces 14 118 13 [1,6,8,0,9,11,0,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47692 : Forces 14 118 12 [1,6,8,0,9,11,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86040⟩, True.intro⟩, True.intro⟩, step86041⟩, True.intro⟩, step86042⟩, True.intro⟩, step86043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47693 : Forces 14 118 12 [1,6,8,0,9,0,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47694 : Forces 14 118 12 [1,6,8,0,9,0,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step47695 : Forces 14 118 12 [1,6,8,0,9,0,0,4,0,10,11,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xa9494133c631458a41842082102),(1428,p 0x99294113c63142108)] ?_
  decide +kernel

theorem step25762 : Forces 14 118 11 [1,6,8,0,9,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47691⟩, True.intro⟩, step47692⟩, step47693⟩, True.intro⟩, step47694⟩, True.intro⟩, step47695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25763 : Forces 14 118 11 [1,6,8,0,9,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13484 : Forces 14 118 10 [1,6,8,0,9,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25758⟩, True.intro⟩, step25759⟩, step25760⟩, True.intro⟩, step25761⟩, step25762⟩, step25763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25764 : Forces 14 118 11 [1,6,8,0,0,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25765 : Forces 14 118 11 [1,6,8,10,0,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step47696 : Forces 14 118 12 [1,6,8,0,10,9,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step47697 : Forces 14 118 12 [1,6,8,11,10,9,0,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step47698 : Forces 14 118 12 [1,6,8,0,10,9,11,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47699 : Forces 14 118 12 [1,6,8,0,10,9,0,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step86044 : Forces 14 118 13 [1,6,8,0,10,9,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86045 : Forces 14 118 13 [1,6,8,12,10,9,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132566 : Forces 14 118 14 [1,6,8,0,10,9,12,4,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132567 : Forces 14 118 14 [1,6,8,13,10,9,12,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186418 : Forces 14 118 19 [1,6,8,0,10,9,12,4,13,11,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186419 : Forces 14 118 19 [1,6,8,18,10,9,12,4,13,11,0,2,3] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step186420 : Forces 14 118 19 [1,6,8,0,10,9,12,4,13,11,18,2,3] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step184894 : Forces 14 118 18 [1,6,8,0,10,9,12,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step186418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180669 : Forces 14 118 17 [1,6,8,0,10,9,12,4,13,11,0,2,3] [] Required := by
  refine advance 7 9 ?_ step184894
  decide +kernel

theorem step173650 : Forces 14 118 16 [1,6,8,0,10,9,12,4,13,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step180669
  decide +kernel

theorem step160534 : Forces 14 118 15 [1,6,8,0,10,9,12,4,13,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173650
  decide +kernel

theorem step132568 : Forces 14 118 14 [1,6,8,0,10,9,12,4,13,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160534
  decide +kernel

theorem step132569 : Forces 14 118 14 [1,6,8,0,10,9,12,4,0,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86046 : Forces 14 118 13 [1,6,8,0,10,9,12,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step132566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132568⟩, True.intro⟩, step132569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132570 : Forces 14 118 14 [1,6,8,0,10,9,0,4,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132571 : Forces 14 118 14 [1,6,8,13,10,9,0,4,12,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step186421 : Forces 14 118 19 [1,6,8,0,10,9,13,4,12,11,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186422 : Forces 14 118 19 [1,6,8,18,10,9,13,4,12,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step186423 : Forces 14 118 19 [1,6,8,0,10,9,13,4,12,11,18,2,3] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step184895 : Forces 14 118 18 [1,6,8,0,10,9,13,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step186421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180670 : Forces 14 118 17 [1,6,8,0,10,9,13,4,12,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step184895
  decide +kernel

theorem step173651 : Forces 14 118 16 [1,6,8,0,10,9,13,4,12,11,0,2,3] [] Required := by
  refine advance 7 9 ?_ step180670
  decide +kernel

theorem step160535 : Forces 14 118 15 [1,6,8,0,10,9,13,4,12,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173651
  decide +kernel

theorem step132572 : Forces 14 118 14 [1,6,8,0,10,9,13,4,12,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160535
  decide +kernel

theorem step132573 : Forces 14 118 14 [1,6,8,0,10,9,0,4,12,11,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86047 : Forces 14 118 13 [1,6,8,0,10,9,0,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step132570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132571⟩, True.intro⟩, True.intro⟩, step132572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86048 : Forces 14 118 13 [1,6,8,0,10,9,0,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47700 : Forces 14 118 12 [1,6,8,0,10,9,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86045⟩, True.intro⟩, True.intro⟩, step86046⟩, True.intro⟩, step86047⟩, True.intro⟩, step86048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47701 : Forces 14 118 12 [1,6,8,0,10,9,0,4,0,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0xdaa525044839858a41842082102),(1,p 0xaa64a504473982108),(1,p 0x2a992940739c2108)] ?_
  decide +kernel

theorem step25766 : Forces 14 118 11 [1,6,8,0,10,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47697⟩, True.intro⟩, True.intro⟩, step47698⟩, True.intro⟩, step47699⟩, step47700⟩, step47701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25767 : Forces 14 118 11 [1,6,8,0,0,9,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step25768 : Forces 14 118 11 [1,6,8,0,0,9,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step47702 : Forces 14 118 12 [1,6,8,0,0,9,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step47703 : Forces 14 118 12 [1,6,8,11,0,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x366ad454a4a0a92731118a40c51852882942),(1389,p 0xd9ab51529282641cc3462902946),(277,p 0x992940839c294a)] ?_
  decide +kernel

theorem step86049 : Forces 14 118 13 [1,6,8,0,11,9,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86050 : Forces 14 118 13 [1,6,8,12,11,9,0,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step132574 : Forces 14 118 14 [1,6,8,0,11,9,12,4,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132575 : Forces 14 118 14 [1,6,8,13,11,9,12,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186424 : Forces 14 118 19 [1,6,8,0,11,9,12,4,13,10,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186425 : Forces 14 118 19 [1,6,8,18,11,9,12,4,13,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step186426 : Forces 14 118 19 [1,6,8,0,11,9,12,4,13,10,18,2,3] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step184896 : Forces 14 118 18 [1,6,8,0,11,9,12,4,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step186424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180671 : Forces 14 118 17 [1,6,8,0,11,9,12,4,13,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step184896
  decide +kernel

theorem step173652 : Forces 14 118 16 [1,6,8,0,11,9,12,4,13,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step180671
  decide +kernel

theorem step160536 : Forces 14 118 15 [1,6,8,0,11,9,12,4,13,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173652
  decide +kernel

theorem step132576 : Forces 14 118 14 [1,6,8,0,11,9,12,4,13,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160536
  decide +kernel

theorem step132577 : Forces 14 118 14 [1,6,8,0,11,9,12,4,0,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86051 : Forces 14 118 13 [1,6,8,0,11,9,12,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step132574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132576⟩, True.intro⟩, step132577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132578 : Forces 14 118 14 [1,6,8,0,11,9,0,4,12,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132579 : Forces 14 118 14 [1,6,8,13,11,9,0,4,12,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d054939841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step132580 : Forces 14 118 14 [1,6,8,0,11,9,13,4,12,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step132581 : Forces 14 118 14 [1,6,8,0,11,9,0,4,12,10,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86052 : Forces 14 118 13 [1,6,8,0,11,9,0,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step132578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132579⟩, True.intro⟩, True.intro⟩, step132580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86053 : Forces 14 118 13 [1,6,8,0,11,9,0,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47704 : Forces 14 118 12 [1,6,8,0,11,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86050⟩, True.intro⟩, True.intro⟩, step86051⟩, True.intro⟩, step86052⟩, True.intro⟩, step86053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47705 : Forces 14 118 12 [1,6,8,0,0,9,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47706 : Forces 14 118 12 [1,6,8,0,0,9,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step47707 : Forces 14 118 12 [1,6,8,0,0,9,0,4,0,10,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0xa94941320e61e68841842082102),(769,p 0x2a4a504473986962106),(770,p 0x2a4a503c73986962106),(769,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step25769 : Forces 14 118 11 [1,6,8,0,0,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47703⟩, step47704⟩, True.intro⟩, step47705⟩, True.intro⟩, step47706⟩, True.intro⟩, step47707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25770 : Forces 14 118 11 [1,6,8,0,0,9,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13485 : Forces 14 118 10 [1,6,8,0,0,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25765⟩, step25766⟩, True.intro⟩, step25767⟩, True.intro⟩, step25768⟩, step25769⟩, step25770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13486 : Forces 14 118 10 [1,6,8,0,0,0,9,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0xdb6a94940a49c9a258a41842082102),(527,p 0xdb6a94940949c89e58a41842082102),(526,p 0xdb2a94940949c89e58a41842082102),(526,p 0x6554c94a07962108)] ?_
  decide +kernel

theorem step25771 : Forces 14 118 11 [1,6,8,0,0,0,0,4,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step25772 : Forces 14 118 11 [1,6,8,10,0,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x1b64a52452904d13462902946),(370,p 0x1b64a52452904cf3462902946),(370,p 0x1b54a52452904cf3452902946),(371,p 0x1b54a524529044f3452902946),(741,p 0x6d52949227962948)] ?_
  decide +kernel

theorem step47708 : Forces 14 118 12 [1,6,8,0,10,0,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step47709 : Forces 14 118 12 [1,6,8,11,10,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step86054 : Forces 14 118 13 [1,6,8,0,10,11,0,4,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step86055 : Forces 14 118 13 [1,6,8,12,10,11,0,4,9,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904c839839ca)] ?_
  decide +kernel

theorem step86056 : Forces 14 118 13 [1,6,8,0,10,11,12,4,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step86057 : Forces 14 118 13 [1,6,8,0,10,11,0,4,9,12,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step86058 : Forces 14 118 13 [1,6,8,0,10,11,0,4,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47710 : Forces 14 118 12 [1,6,8,0,10,11,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step86054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86055⟩, True.intro⟩, True.intro⟩, step86056⟩, True.intro⟩, True.intro⟩, step86057⟩, step86058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47711 : Forces 14 118 12 [1,6,8,0,10,0,11,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47712 : Forces 14 118 12 [1,6,8,0,10,0,0,4,9,11,0,2,3] [] Required := by
  refine priced 80 [(1,p 0x366ad435691ab41554931478c41862083102),(5,p 0x366ad435691ab41554931478c41852082902),(2,p 0xd96b5133c631458a41842082102)] ?_
  decide +kernel

theorem step47713 : Forces 14 118 12 [1,6,8,0,10,0,0,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step25773 : Forces 14 118 11 [1,6,8,0,10,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47709⟩, True.intro⟩, step47710⟩, step47711⟩, True.intro⟩, True.intro⟩, step47712⟩, step47713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47714 : Forces 14 118 12 [1,6,8,0,0,10,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step47715 : Forces 14 118 12 [1,6,8,11,0,10,0,4,9,0,0,2,3] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa48d520a92731118a40c51862883142),(1025,p 0x6d5294914a41320e61a2948),(257,p 0xd94a50739c294a)] ?_
  decide +kernel

theorem step86059 : Forces 14 118 13 [1,6,8,0,11,10,0,4,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step86060 : Forces 14 118 13 [1,6,8,12,11,10,0,4,9,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0xdb2529229482641cc)] ?_
  decide +kernel

theorem step86061 : Forces 14 118 13 [1,6,8,0,11,10,12,4,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step86062 : Forces 14 118 13 [1,6,8,0,11,10,0,4,9,12,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step86063 : Forces 14 118 13 [1,6,8,0,11,10,0,4,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47716 : Forces 14 118 12 [1,6,8,0,11,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step86059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86060⟩, True.intro⟩, True.intro⟩, step86061⟩, True.intro⟩, True.intro⟩, step86062⟩, step86063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47717 : Forces 14 118 12 [1,6,8,0,0,10,11,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47718 : Forces 14 118 12 [1,6,8,0,0,10,0,4,9,11,0,2,3] [] Required := by
  refine priced 10001 [(104,p 0x366ad435691ab41528e62678c41862083102),(521,p 0x366ad435691ab41528e62678c41852082902),(104,p 0x366ad435691ab41524e62268c41852082902),(313,p 0xd96b51320e61a58841842082102),(312,p 0x162108)] ?_
  decide +kernel

theorem step47719 : Forces 14 118 12 [1,6,8,0,0,10,0,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step25774 : Forces 14 118 11 [1,6,8,0,0,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47715⟩, step47716⟩, True.intro⟩, step47717⟩, True.intro⟩, True.intro⟩, step47718⟩, step47719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25775 : Forces 14 118 11 [1,6,8,0,0,0,10,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step25776 : Forces 14 118 11 [1,6,8,0,0,0,0,4,9,10,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x6cd5a86ad235682aaa678c41862083102),(1,p 0x6cd5a86ad235682aaa678c41852082902),(1,p 0x6cd5a86ad235682a9a268c41852082902),(1,p 0x1b2d6a2689a58841842082102),(1,p 0x226962108)] ?_
  decide +kernel

theorem step25777 : Forces 14 118 11 [1,6,8,0,0,0,0,4,9,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13487 : Forces 14 118 10 [1,6,8,0,0,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25772⟩, step25773⟩, step25774⟩, step25775⟩, True.intro⟩, True.intro⟩, step25776⟩, step25777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25778 : Forces 14 118 11 [1,6,8,0,0,0,0,4,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step25779 : Forces 14 118 11 [1,6,8,10,0,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8a94941544f18a40a51852882942),(454,p 0x6cd5a8a94941344d14a40a51852882942),(909,p 0x1b316a2a52504d13452902946)] ?_
  decide +kernel

theorem step47720 : Forces 14 118 12 [1,6,8,0,10,0,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step47721 : Forces 14 118 12 [1,6,8,11,10,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step86064 : Forces 14 118 13 [1,6,8,0,10,11,0,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86065 : Forces 14 118 13 [1,6,8,12,10,11,0,4,0,9,0,2,3] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step132582 : Forces 14 118 14 [1,6,8,0,10,11,12,4,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132583 : Forces 14 118 14 [1,6,8,13,10,11,12,4,0,9,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step186427 : Forces 14 118 19 [1,6,8,0,10,11,12,4,13,9,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186428 : Forces 14 118 19 [1,6,8,18,10,11,12,4,13,9,0,2,3] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step186429 : Forces 14 118 19 [1,6,8,0,10,11,12,4,13,9,18,2,3] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step184897 : Forces 14 118 18 [1,6,8,0,10,11,12,4,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step186427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180672 : Forces 14 118 17 [1,6,8,0,10,11,12,4,13,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step184897
  decide +kernel

theorem step173653 : Forces 14 118 16 [1,6,8,0,10,11,12,4,13,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step180672
  decide +kernel

theorem step160537 : Forces 14 118 15 [1,6,8,0,10,11,12,4,13,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173653
  decide +kernel

theorem step132584 : Forces 14 118 14 [1,6,8,0,10,11,12,4,13,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160537
  decide +kernel

theorem step132585 : Forces 14 118 14 [1,6,8,0,10,11,12,4,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86066 : Forces 14 118 13 [1,6,8,0,10,11,12,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132584⟩, True.intro⟩, step132585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86067 : Forces 14 118 13 [1,6,8,0,10,11,0,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step86068 : Forces 14 118 13 [1,6,8,0,10,11,0,4,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47722 : Forces 14 118 12 [1,6,8,0,10,11,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86065⟩, True.intro⟩, True.intro⟩, step86066⟩, True.intro⟩, step86067⟩, True.intro⟩, step86068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47723 : Forces 14 118 12 [1,6,8,0,10,0,11,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47724 : Forces 14 118 12 [1,6,8,0,10,0,0,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step47725 : Forces 14 118 12 [1,6,8,0,10,0,0,4,0,9,11,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xa9494133c631458a41842082102),(1428,p 0x99294113c63142108)] ?_
  decide +kernel

theorem step25780 : Forces 14 118 11 [1,6,8,0,10,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47721⟩, True.intro⟩, step47722⟩, step47723⟩, True.intro⟩, step47724⟩, True.intro⟩, step47725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47726 : Forces 14 118 12 [1,6,8,0,0,10,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step47727 : Forces 14 118 12 [1,6,8,11,0,10,0,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x366ad454a4a0a92731118a40c51852882942),(1389,p 0xd9ab51529282641cc3462902946),(277,p 0x992940839c294a)] ?_
  decide +kernel

theorem step86069 : Forces 14 118 13 [1,6,8,0,11,10,0,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86070 : Forces 14 118 13 [1,6,8,12,11,10,0,4,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step132586 : Forces 14 118 14 [1,6,8,0,11,10,12,4,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132587 : Forces 14 118 14 [1,6,8,13,11,10,12,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step132588 : Forces 14 118 14 [1,6,8,0,11,10,12,4,13,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step132589 : Forces 14 118 14 [1,6,8,0,11,10,12,4,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86071 : Forces 14 118 13 [1,6,8,0,11,10,12,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132588⟩, True.intro⟩, step132589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86072 : Forces 14 118 13 [1,6,8,0,11,10,0,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step86073 : Forces 14 118 13 [1,6,8,0,11,10,0,4,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step47728 : Forces 14 118 12 [1,6,8,0,11,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86070⟩, True.intro⟩, True.intro⟩, step86071⟩, True.intro⟩, step86072⟩, True.intro⟩, step86073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47729 : Forces 14 118 12 [1,6,8,0,0,10,11,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step47730 : Forces 14 118 12 [1,6,8,0,0,10,0,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step47731 : Forces 14 118 12 [1,6,8,0,0,10,0,4,0,9,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0xa94941320e61e68841842082102),(769,p 0x2a4a504473986962106),(770,p 0x2a4a503c73986962106),(769,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step25781 : Forces 14 118 11 [1,6,8,0,0,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47727⟩, step47728⟩, True.intro⟩, step47729⟩, True.intro⟩, step47730⟩, True.intro⟩, step47731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25782 : Forces 14 118 11 [1,6,8,0,0,0,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step25783 : Forces 14 118 11 [1,6,8,0,0,0,0,4,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step25784 : Forces 14 118 11 [1,6,8,0,0,0,0,4,0,9,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13488 : Forces 14 118 10 [1,6,8,0,0,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25779⟩, step25780⟩, step25781⟩, step25782⟩, True.intro⟩, step25783⟩, True.intro⟩, step25784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13489 : Forces 14 118 10 [1,6,8,0,0,0,0,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step6400 : Forces 14 118 9 [1,6,8,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13483⟩, step13484⟩, step13485⟩, step13486⟩, True.intro⟩, step13487⟩, step13488⟩, step13489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13490 : Forces 14 118 10 [1,6,0,8,0,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step13491 : Forces 14 118 10 [1,6,9,8,0,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(175,p 0xdb6a9494154d11ca40c51852882942),(1053,p 0x36daa52504d13462902946),(176,p 0x36aaa52504d13452902946),(526,p 0x1b55529282279a2948),(175,p 0x1b55525282279a2948)] ?_
  decide +kernel

theorem step25785 : Forces 14 118 11 [1,6,0,8,9,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step25786 : Forces 14 118 11 [1,6,10,8,9,0,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step25787 : Forces 14 118 11 [1,6,0,8,9,10,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step47732 : Forces 14 118 12 [1,6,0,8,9,0,10,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step47733 : Forces 14 118 12 [1,6,11,8,9,0,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step47734 : Forces 14 118 12 [1,6,0,8,9,11,10,4,0,0,0,2,3] [] Required := by
  refine priced 9997 [(333,p 0x1b6db31281493894984a4a34518828c2),(667,p 0xdb6a94940949c4a4c2c418820c2),(333,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step86074 : Forces 14 118 13 [1,6,0,8,9,0,10,4,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step86075 : Forces 14 118 13 [1,6,12,8,9,0,10,4,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step86076 : Forces 14 118 13 [1,6,0,8,9,12,10,4,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step86077 : Forces 14 118 13 [1,6,0,8,9,0,10,4,11,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step86078 : Forces 14 118 13 [1,6,0,8,9,0,10,4,11,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step47735 : Forces 14 118 12 [1,6,0,8,9,0,10,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step86074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86075⟩, True.intro⟩, True.intro⟩, step86076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86077⟩, step86078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47736 : Forces 14 118 12 [1,6,0,8,9,0,10,4,0,11,0,2,3] [] Required := by
  refine priced 10001 [(652,p 0x366ad46cc4a0524e4c8314418834518828c2),(218,p 0x366ad454a4a04a4e44831431882c518828c2),(217,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step47737 : Forces 14 118 12 [1,6,0,8,9,0,10,4,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step25788 : Forces 14 118 11 [1,6,0,8,9,0,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47733⟩, True.intro⟩, True.intro⟩, step47734⟩, True.intro⟩, True.intro⟩, step47735⟩, step47736⟩, step47737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25789 : Forces 14 118 11 [1,6,0,8,9,0,0,4,10,0,0,2,3] [] Required := by
  refine priced 10004 [(345,p 0x6db35491aa4154c9314418834618830c2),(345,p 0x6db35491aa4154c9314418834518828c2),(115,p 0x6db294914a41344731431882c518828c2),(344,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step25790 : Forces 14 118 11 [1,6,0,8,9,0,0,4,0,10,0,2,3] [] Required := by
  refine priced 5000 [(345,p 0x6cd5a8d9894154c8314418834518828c2),(172,p 0x6cd5a8a94941344831431882c518828c2)] ?_
  decide +kernel

theorem step47738 : Forces 14 118 12 [1,6,0,8,9,0,0,4,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step47739 : Forces 14 118 12 [1,6,11,8,9,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step132590 : Forces 14 118 14 [1,6,0,8,9,11,0,4,0,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132591 : Forces 14 118 14 [1,6,13,8,9,11,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step132592 : Forces 14 118 14 [1,6,0,8,9,11,13,4,0,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step132593 : Forces 14 118 14 [1,6,0,8,9,11,0,4,13,0,10,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step132594 : Forces 14 118 14 [1,6,0,8,9,11,0,4,0,13,10,2,3] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step86079 : Forces 14 118 13 [1,6,0,8,9,11,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step132590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132592⟩, True.intro⟩, step132593⟩, step132594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47740 : Forces 14 118 12 [1,6,0,8,9,11,0,4,0,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86079
  decide +kernel

theorem step47741 : Forces 14 118 12 [1,6,0,8,9,0,11,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47742 : Forces 14 118 12 [1,6,0,8,9,0,0,4,11,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step47743 : Forces 14 118 12 [1,6,0,8,9,0,0,4,0,11,10,2,3] [] Required := by
  refine priced 10004 [(488,p 0xd9a94154c8314418834518828c2),(732,p 0xa94941344731431882c418820c2),(243,p 0x39ce)] ?_
  decide +kernel

theorem step25791 : Forces 14 118 11 [1,6,0,8,9,0,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step47738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47739⟩, True.intro⟩, True.intro⟩, step47740⟩, step47741⟩, True.intro⟩, step47742⟩, step47743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13492 : Forces 14 118 10 [1,6,0,8,9,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25786⟩, True.intro⟩, True.intro⟩, step25787⟩, step25788⟩, True.intro⟩, step25789⟩, step25790⟩, step25791⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
