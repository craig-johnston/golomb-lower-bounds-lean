import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40821 : Forces 14 118 11 [1,6,9,0,0,8,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step78492 : Forces 14 118 12 [1,6,9,10,0,8,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea9273111ca40c51852882942),(2,p 0xd9ab51555320e61e3148),(2,p 0x6ad64d3447398314a)] ?_
  decide +kernel

theorem step78493 : Forces 14 118 12 [1,6,9,10,11,8,0,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step78494 : Forces 14 118 12 [1,6,9,10,0,8,11,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step126587 : Forces 14 118 13 [1,6,9,10,0,8,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step126588 : Forces 14 118 13 [1,6,9,10,12,8,0,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step126589 : Forces 14 118 13 [1,6,9,10,0,8,12,11,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step126590 : Forces 14 118 13 [1,6,9,10,0,8,0,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126591 : Forces 14 118 13 [1,6,9,10,0,8,0,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78495 : Forces 14 118 12 [1,6,9,10,0,8,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126588⟩, True.intro⟩, step126589⟩, True.intro⟩, step126590⟩, True.intro⟩, step126591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78496 : Forces 14 118 12 [1,6,9,10,0,8,0,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78497 : Forces 14 118 12 [1,6,9,10,0,8,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40822 : Forces 14 118 11 [1,6,9,10,0,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78493⟩, True.intro⟩, step78494⟩, step78495⟩, step78496⟩, True.intro⟩, step78497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78498 : Forces 14 118 12 [1,6,9,0,10,8,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78499 : Forces 14 118 12 [1,6,9,11,10,8,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step126592 : Forces 14 118 13 [1,6,9,0,10,8,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126593 : Forces 14 118 13 [1,6,9,12,10,8,11,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a),(53,p 0x1b356a36c96838a418520a),(9,p 0x1b356a36c94838a418420a),(22,p 0x1b356a36b94838a418420a),(468,p 0x1b356a36b948389418420a),(31,p 0x1b356a36a948389418420a),(70,p 0x1b356a2ea948388418420a),(237,p 0xd9ab51554941c420c),(343,p 0xd9ab51554841c420c),(57,p 0x2a4210)] ?_
  decide +kernel

theorem step157675 : Forces 14 118 14 [1,6,9,0,10,8,11,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157676 : Forces 14 118 14 [1,6,9,13,10,8,11,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step157677 : Forces 14 118 14 [1,6,9,0,10,8,11,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step157678 : Forces 14 118 14 [1,6,9,0,10,8,11,12,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step126594 : Forces 14 118 13 [1,6,9,0,10,8,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157677⟩, True.intro⟩, step157678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126595 : Forces 14 118 13 [1,6,9,0,10,8,11,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126596 : Forces 14 118 13 [1,6,9,0,10,8,11,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78500 : Forces 14 118 12 [1,6,9,0,10,8,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126594⟩, step126595⟩, True.intro⟩, step126596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126597 : Forces 14 118 13 [1,6,9,0,10,8,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126598 : Forces 14 118 13 [1,6,9,12,10,8,0,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step157679 : Forces 14 118 14 [1,6,9,0,10,8,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157680 : Forces 14 118 14 [1,6,9,13,10,8,12,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step172313 : Forces 14 118 15 [1,6,9,0,10,8,12,11,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172314 : Forces 14 118 15 [1,6,9,14,10,8,12,11,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step172315 : Forces 14 118 15 [1,6,9,0,10,8,12,11,13,4,14,3,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step157681 : Forces 14 118 14 [1,6,9,0,10,8,12,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157682 : Forces 14 118 14 [1,6,9,0,10,8,12,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step126599 : Forces 14 118 13 [1,6,9,0,10,8,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157681⟩, True.intro⟩, step157682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126600 : Forces 14 118 13 [1,6,9,0,10,8,0,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126601 : Forces 14 118 13 [1,6,9,0,10,8,0,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78501 : Forces 14 118 12 [1,6,9,0,10,8,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126598⟩, True.intro⟩, True.intro⟩, step126599⟩, True.intro⟩, step126600⟩, True.intro⟩, step126601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78502 : Forces 14 118 12 [1,6,9,0,10,8,0,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78503 : Forces 14 118 12 [1,6,9,0,10,8,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40823 : Forces 14 118 11 [1,6,9,0,10,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78499⟩, True.intro⟩, True.intro⟩, step78500⟩, step78501⟩, step78502⟩, True.intro⟩, step78503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78504 : Forces 14 118 12 [1,6,9,0,0,8,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step126602 : Forces 14 118 13 [1,6,9,11,0,8,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step126603 : Forces 14 118 13 [1,6,9,11,12,8,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step157683 : Forces 14 118 14 [1,6,9,11,0,8,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step157684 : Forces 14 118 14 [1,6,9,11,13,8,10,12,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step172316 : Forces 14 118 15 [1,6,9,11,0,8,10,12,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step172317 : Forces 14 118 15 [1,6,9,11,14,8,10,12,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step172318 : Forces 14 118 15 [1,6,9,11,0,8,10,12,13,4,14,3,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step157685 : Forces 14 118 14 [1,6,9,11,0,8,10,12,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157686 : Forces 14 118 14 [1,6,9,11,0,8,10,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126604 : Forces 14 118 13 [1,6,9,11,0,8,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157685⟩, True.intro⟩, step157686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126605 : Forces 14 118 13 [1,6,9,11,0,8,10,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126606 : Forces 14 118 13 [1,6,9,11,0,8,10,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78505 : Forces 14 118 12 [1,6,9,11,0,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126603⟩, True.intro⟩, True.intro⟩, step126604⟩, step126605⟩, True.intro⟩, step126606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126607 : Forces 14 118 13 [1,6,9,0,11,8,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126608 : Forces 14 118 13 [1,6,9,12,11,8,10,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a),(53,p 0x1b356a36c96838a418520a),(9,p 0x1b356a36c94838a418420a),(22,p 0x1b356a36b94838a418420a),(468,p 0x1b356a36b948389418420a),(31,p 0x1b356a36a948389418420a),(70,p 0x1b356a2ea948388418420a),(237,p 0xd9ab51554941c420c),(343,p 0xd9ab51554841c420c),(57,p 0x2a4210)] ?_
  decide +kernel

theorem step157687 : Forces 14 118 14 [1,6,9,0,11,8,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157688 : Forces 14 118 14 [1,6,9,13,11,8,10,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step157689 : Forces 14 118 14 [1,6,9,0,11,8,10,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step157690 : Forces 14 118 14 [1,6,9,0,11,8,10,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126609 : Forces 14 118 13 [1,6,9,0,11,8,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157689⟩, True.intro⟩, step157690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126610 : Forces 14 118 13 [1,6,9,0,11,8,10,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126611 : Forces 14 118 13 [1,6,9,0,11,8,10,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78506 : Forces 14 118 12 [1,6,9,0,11,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126609⟩, step126610⟩, True.intro⟩, step126611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126612 : Forces 14 118 13 [1,6,9,0,0,8,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126613 : Forces 14 118 13 [1,6,9,12,0,8,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step157691 : Forces 14 118 14 [1,6,9,0,12,8,10,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157692 : Forces 14 118 14 [1,6,9,13,12,8,10,11,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step172319 : Forces 14 118 15 [1,6,9,0,12,8,10,11,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172320 : Forces 14 118 15 [1,6,9,14,12,8,10,11,13,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step172321 : Forces 14 118 15 [1,6,9,0,12,8,10,11,13,4,14,3,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step157693 : Forces 14 118 14 [1,6,9,0,12,8,10,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157694 : Forces 14 118 14 [1,6,9,0,12,8,10,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126614 : Forces 14 118 13 [1,6,9,0,12,8,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157693⟩, True.intro⟩, step157694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126615 : Forces 14 118 13 [1,6,9,0,0,8,10,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126616 : Forces 14 118 13 [1,6,9,0,0,8,10,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78507 : Forces 14 118 12 [1,6,9,0,0,8,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126613⟩, step126614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126615⟩, True.intro⟩, step126616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78508 : Forces 14 118 12 [1,6,9,0,0,8,10,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78509 : Forces 14 118 12 [1,6,9,0,0,8,10,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40824 : Forces 14 118 11 [1,6,9,0,0,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78505⟩, step78506⟩, True.intro⟩, True.intro⟩, step78507⟩, step78508⟩, True.intro⟩, step78509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78510 : Forces 14 118 12 [1,6,9,0,0,8,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step126617 : Forces 14 118 13 [1,6,9,11,0,8,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step126618 : Forces 14 118 13 [1,6,9,11,12,8,0,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step126619 : Forces 14 118 13 [1,6,9,11,0,8,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step126620 : Forces 14 118 13 [1,6,9,11,0,8,0,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126621 : Forces 14 118 13 [1,6,9,11,0,8,0,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78511 : Forces 14 118 12 [1,6,9,11,0,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126618⟩, True.intro⟩, step126619⟩, True.intro⟩, step126620⟩, True.intro⟩, step126621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126622 : Forces 14 118 13 [1,6,9,0,11,8,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126623 : Forces 14 118 13 [1,6,9,12,11,8,0,10,0,4,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step157695 : Forces 14 118 14 [1,6,9,0,11,8,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157696 : Forces 14 118 14 [1,6,9,13,11,8,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step172322 : Forces 14 118 15 [1,6,9,0,11,8,12,10,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172323 : Forces 14 118 15 [1,6,9,14,11,8,12,10,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step172324 : Forces 14 118 15 [1,6,9,0,11,8,12,10,13,4,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step157697 : Forces 14 118 14 [1,6,9,0,11,8,12,10,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157698 : Forces 14 118 14 [1,6,9,0,11,8,12,10,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126624 : Forces 14 118 13 [1,6,9,0,11,8,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157697⟩, True.intro⟩, step157698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126625 : Forces 14 118 13 [1,6,9,0,11,8,0,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126626 : Forces 14 118 13 [1,6,9,0,11,8,0,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78512 : Forces 14 118 12 [1,6,9,0,11,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126623⟩, True.intro⟩, True.intro⟩, step126624⟩, True.intro⟩, step126625⟩, True.intro⟩, step126626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126627 : Forces 14 118 13 [1,6,9,0,0,8,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126628 : Forces 14 118 13 [1,6,9,12,0,8,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step157699 : Forces 14 118 14 [1,6,9,0,12,8,11,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157700 : Forces 14 118 14 [1,6,9,13,12,8,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step172325 : Forces 14 118 15 [1,6,9,0,12,8,11,10,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172326 : Forces 14 118 15 [1,6,9,14,12,8,11,10,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step172327 : Forces 14 118 15 [1,6,9,0,12,8,11,10,13,4,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step157701 : Forces 14 118 14 [1,6,9,0,12,8,11,10,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157702 : Forces 14 118 14 [1,6,9,0,12,8,11,10,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126629 : Forces 14 118 13 [1,6,9,0,12,8,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157701⟩, True.intro⟩, step157702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126630 : Forces 14 118 13 [1,6,9,0,0,8,11,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126631 : Forces 14 118 13 [1,6,9,0,0,8,11,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78513 : Forces 14 118 12 [1,6,9,0,0,8,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126628⟩, step126629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126630⟩, True.intro⟩, step126631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78514 : Forces 14 118 12 [1,6,9,0,0,8,0,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78515 : Forces 14 118 12 [1,6,9,0,0,8,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40825 : Forces 14 118 11 [1,6,9,0,0,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78511⟩, step78512⟩, True.intro⟩, step78513⟩, True.intro⟩, step78514⟩, True.intro⟩, step78515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78516 : Forces 14 118 12 [1,6,9,0,0,8,0,0,10,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step78517 : Forces 14 118 12 [1,6,9,11,0,8,0,0,10,4,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x366ad4356936a9473111ca40c51862883142),(303,p 0x366ad435692aa92730f1ca40c51852882942),(606,p 0xd9ab50d5a4aaa41cc3c62902946),(1363,p 0x44739c294a)] ?_
  decide +kernel

theorem step126632 : Forces 14 118 13 [1,6,9,0,11,8,0,0,10,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step126633 : Forces 14 118 13 [1,6,9,12,11,8,0,0,10,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad4356936b94730a39439c8),(53,p 0x366ad4356932b94730a39439c8),(9,p 0x366ad4356932a94730839439c8),(22,p 0x366ad435692ea94730839439c8),(468,p 0x366ad435692ea92730839439c8),(22,p 0x366ad435692aa92730839439c8),(9,p 0x1b356a1ab49554939841ca),(70,p 0x1b356a16b49554839841ca),(237,p 0xd9ab5154c839839ca),(343,p 0xd9ab51544839839ca),(57,p 0x89e39cc)] ?_
  decide +kernel

theorem step157703 : Forces 14 118 14 [1,6,9,0,11,8,12,0,10,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157704 : Forces 14 118 14 [1,6,9,13,11,8,12,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step186302 : Forces 14 118 18 [1,6,9,0,11,8,12,13,10,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186303 : Forces 14 118 18 [1,6,9,17,11,8,12,13,10,4,0,3,2] [] Required := by
  refine collision 1 5 5 9 43 ?_
  decide +kernel

theorem step186304 : Forces 14 118 18 [1,6,9,0,11,8,12,13,10,4,17,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step184565 : Forces 14 118 17 [1,6,9,0,11,8,12,13,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step186302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180178 : Forces 14 118 16 [1,6,9,0,11,8,12,13,10,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184565
  decide +kernel

theorem step172328 : Forces 14 118 15 [1,6,9,0,11,8,12,13,10,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step180178
  decide +kernel

theorem step157705 : Forces 14 118 14 [1,6,9,0,11,8,12,13,10,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step172328
  decide +kernel

theorem step157706 : Forces 14 118 14 [1,6,9,0,11,8,12,0,10,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126634 : Forces 14 118 13 [1,6,9,0,11,8,12,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step157703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157705⟩, True.intro⟩, True.intro⟩, step157706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157707 : Forces 14 118 14 [1,6,9,0,11,8,0,12,10,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step157708 : Forces 14 118 14 [1,6,9,13,11,8,0,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step186305 : Forces 14 118 18 [1,6,9,0,11,8,13,12,10,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186306 : Forces 14 118 18 [1,6,9,17,11,8,13,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step186307 : Forces 14 118 18 [1,6,9,0,11,8,13,12,10,4,17,3,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step184566 : Forces 14 118 17 [1,6,9,0,11,8,13,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step186305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180179 : Forces 14 118 16 [1,6,9,0,11,8,13,12,10,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184566
  decide +kernel

theorem step172329 : Forces 14 118 15 [1,6,9,0,11,8,13,12,10,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step180179
  decide +kernel

theorem step157709 : Forces 14 118 14 [1,6,9,0,11,8,13,12,10,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step172329
  decide +kernel

theorem step157710 : Forces 14 118 14 [1,6,9,0,11,8,0,12,10,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126635 : Forces 14 118 13 [1,6,9,0,11,8,0,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step157707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157708⟩, True.intro⟩, True.intro⟩, step157709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126636 : Forces 14 118 13 [1,6,9,0,11,8,0,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78518 : Forces 14 118 12 [1,6,9,0,11,8,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step126632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126633⟩, True.intro⟩, True.intro⟩, step126634⟩, step126635⟩, True.intro⟩, True.intro⟩, step126636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126637 : Forces 14 118 13 [1,6,9,0,0,8,11,0,10,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step126638 : Forces 14 118 13 [1,6,9,12,0,8,11,0,10,4,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab495290712830f18a40c51852882942),(555,p 0x6cd5a86ad254a41c420c3c62902946),(1667,p 0x8420294a)] ?_
  decide +kernel

theorem step157711 : Forces 14 118 14 [1,6,9,0,12,8,11,0,10,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157712 : Forces 14 118 14 [1,6,9,13,12,8,11,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step186308 : Forces 14 118 18 [1,6,9,0,12,8,11,13,10,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186309 : Forces 14 118 18 [1,6,9,17,12,8,11,13,10,4,0,3,2] [] Required := by
  refine collision 2 5 6 10 38 ?_
  decide +kernel

theorem step186310 : Forces 14 118 18 [1,6,9,0,12,8,11,13,10,4,17,3,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step184567 : Forces 14 118 17 [1,6,9,0,12,8,11,13,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step186308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180180 : Forces 14 118 16 [1,6,9,0,12,8,11,13,10,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184567
  decide +kernel

theorem step172330 : Forces 14 118 15 [1,6,9,0,12,8,11,13,10,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step180180
  decide +kernel

theorem step157713 : Forces 14 118 14 [1,6,9,0,12,8,11,13,10,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step172330
  decide +kernel

theorem step157714 : Forces 14 118 14 [1,6,9,0,12,8,11,0,10,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126639 : Forces 14 118 13 [1,6,9,0,12,8,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step157711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157713⟩, True.intro⟩, True.intro⟩, step157714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157715 : Forces 14 118 14 [1,6,9,0,0,8,11,12,10,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step157716 : Forces 14 118 14 [1,6,9,13,0,8,11,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step186311 : Forces 14 118 18 [1,6,9,0,13,8,11,12,10,4,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186312 : Forces 14 118 18 [1,6,9,17,13,8,11,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step186313 : Forces 14 118 18 [1,6,9,0,13,8,11,12,10,4,17,3,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step184568 : Forces 14 118 17 [1,6,9,0,13,8,11,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step186311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180181 : Forces 14 118 16 [1,6,9,0,13,8,11,12,10,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184568
  decide +kernel

theorem step172331 : Forces 14 118 15 [1,6,9,0,13,8,11,12,10,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step180181
  decide +kernel

theorem step157717 : Forces 14 118 14 [1,6,9,0,13,8,11,12,10,4,0,3,2] [] Required := by
  refine advance 8 10 ?_ step172331
  decide +kernel

theorem step157718 : Forces 14 118 14 [1,6,9,0,0,8,11,12,10,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126640 : Forces 14 118 13 [1,6,9,0,0,8,11,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step157715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157716⟩, step157717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126641 : Forces 14 118 13 [1,6,9,0,0,8,11,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78519 : Forces 14 118 12 [1,6,9,0,0,8,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step126637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126638⟩, step126639⟩, True.intro⟩, True.intro⟩, step126640⟩, True.intro⟩, True.intro⟩, step126641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126642 : Forces 14 118 13 [1,6,9,0,0,8,0,11,10,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step126643 : Forces 14 118 13 [1,6,9,12,0,8,0,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step157719 : Forces 14 118 14 [1,6,9,0,12,8,0,11,10,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step157720 : Forces 14 118 14 [1,6,9,13,12,8,0,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step157721 : Forces 14 118 14 [1,6,9,0,12,8,13,11,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step157722 : Forces 14 118 14 [1,6,9,0,12,8,0,11,10,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126644 : Forces 14 118 13 [1,6,9,0,12,8,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step157719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157720⟩, True.intro⟩, True.intro⟩, step157721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157723 : Forces 14 118 14 [1,6,9,0,0,8,12,11,10,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step157724 : Forces 14 118 14 [1,6,9,13,0,8,12,11,10,4,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x366ad4356916b4111ca40c51852882942),(257,p 0x6cd5a86ad23c62902946)] ?_
  decide +kernel

theorem step157725 : Forces 14 118 14 [1,6,9,0,13,8,12,11,10,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step157726 : Forces 14 118 14 [1,6,9,0,0,8,12,11,10,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126645 : Forces 14 118 13 [1,6,9,0,0,8,12,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step157723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157724⟩, step157725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126646 : Forces 14 118 13 [1,6,9,0,0,8,0,11,10,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78520 : Forces 14 118 12 [1,6,9,0,0,8,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step126642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126643⟩, step126644⟩, True.intro⟩, step126645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78521 : Forces 14 118 12 [1,6,9,0,0,8,0,0,10,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40826 : Forces 14 118 11 [1,6,9,0,0,8,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step78516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78517⟩, step78518⟩, True.intro⟩, step78519⟩, step78520⟩, True.intro⟩, True.intro⟩, step78521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40827 : Forces 14 118 11 [1,6,9,0,0,8,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21824 : Forces 14 118 10 [1,6,9,0,0,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40822⟩, step40823⟩, True.intro⟩, step40824⟩, step40825⟩, step40826⟩, True.intro⟩, step40827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40828 : Forces 14 118 11 [1,6,0,9,0,8,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step40829 : Forces 14 118 11 [1,6,10,9,0,8,0,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x6cd5a8daea9473111ca40c51862883142),(811,p 0x1b356a2eaa641cc3c62902946),(270,p 0x1b356a2aaa641cc3c62902946),(541,p 0x9a239ce)] ?_
  decide +kernel

theorem step78522 : Forces 14 118 12 [1,6,0,9,10,8,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step78523 : Forces 14 118 12 [1,6,11,9,10,8,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step78524 : Forces 14 118 12 [1,6,0,9,10,8,11,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step126647 : Forces 14 118 13 [1,6,0,9,10,8,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126648 : Forces 14 118 13 [1,6,12,9,10,8,0,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step157727 : Forces 14 118 14 [1,6,0,9,10,8,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157728 : Forces 14 118 14 [1,6,13,9,10,8,12,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step157729 : Forces 14 118 14 [1,6,0,9,10,8,12,11,13,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step157730 : Forces 14 118 14 [1,6,0,9,10,8,12,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step126649 : Forces 14 118 13 [1,6,0,9,10,8,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157729⟩, True.intro⟩, step157730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126650 : Forces 14 118 13 [1,6,0,9,10,8,0,11,12,4,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step126651 : Forces 14 118 13 [1,6,0,9,10,8,0,11,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step78525 : Forces 14 118 12 [1,6,0,9,10,8,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126649⟩, True.intro⟩, step126650⟩, True.intro⟩, step126651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78526 : Forces 14 118 12 [1,6,0,9,10,8,0,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step78527 : Forces 14 118 12 [1,6,0,9,10,8,0,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step40830 : Forces 14 118 11 [1,6,0,9,10,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78524⟩, step78525⟩, step78526⟩, True.intro⟩, step78527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78528 : Forces 14 118 12 [1,6,0,9,0,8,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78529 : Forces 14 118 12 [1,6,11,9,0,8,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step126652 : Forces 14 118 13 [1,6,0,9,11,8,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step126653 : Forces 14 118 13 [1,6,12,9,11,8,10,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157731 : Forces 14 118 14 [1,6,0,9,11,8,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157732 : Forces 14 118 14 [1,6,13,9,11,8,10,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step157733 : Forces 14 118 14 [1,6,0,9,11,8,10,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step157734 : Forces 14 118 14 [1,6,0,9,11,8,10,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126654 : Forces 14 118 13 [1,6,0,9,11,8,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157733⟩, True.intro⟩, step157734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126655 : Forces 14 118 13 [1,6,0,9,11,8,10,0,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126656 : Forces 14 118 13 [1,6,0,9,11,8,10,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step78530 : Forces 14 118 12 [1,6,0,9,11,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126654⟩, step126655⟩, True.intro⟩, step126656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126657 : Forces 14 118 13 [1,6,0,9,0,8,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126658 : Forces 14 118 13 [1,6,12,9,0,8,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126659 : Forces 14 118 13 [1,6,0,9,12,8,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126660 : Forces 14 118 13 [1,6,0,9,0,8,10,11,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126661 : Forces 14 118 13 [1,6,0,9,0,8,10,11,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step78531 : Forces 14 118 12 [1,6,0,9,0,8,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126658⟩, True.intro⟩, step126659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126660⟩, True.intro⟩, step126661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78532 : Forces 14 118 12 [1,6,0,9,0,8,10,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78533 : Forces 14 118 12 [1,6,0,9,0,8,10,0,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step40831 : Forces 14 118 11 [1,6,0,9,0,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78529⟩, True.intro⟩, step78530⟩, True.intro⟩, True.intro⟩, step78531⟩, step78532⟩, True.intro⟩, step78533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78534 : Forces 14 118 12 [1,6,0,9,0,8,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step126662 : Forces 14 118 13 [1,6,11,9,0,8,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step126663 : Forces 14 118 13 [1,6,11,9,12,8,0,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step126664 : Forces 14 118 13 [1,6,11,9,0,8,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step126665 : Forces 14 118 13 [1,6,11,9,0,8,0,10,12,4,0,3,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step126666 : Forces 14 118 13 [1,6,11,9,0,8,0,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78535 : Forces 14 118 12 [1,6,11,9,0,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126663⟩, True.intro⟩, step126664⟩, True.intro⟩, step126665⟩, True.intro⟩, step126666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126667 : Forces 14 118 13 [1,6,0,9,11,8,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126668 : Forces 14 118 13 [1,6,12,9,11,8,0,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step126669 : Forces 14 118 13 [1,6,0,9,11,8,12,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step126670 : Forces 14 118 13 [1,6,0,9,11,8,0,10,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step126671 : Forces 14 118 13 [1,6,0,9,11,8,0,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step78536 : Forces 14 118 12 [1,6,0,9,11,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126669⟩, True.intro⟩, step126670⟩, True.intro⟩, step126671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126672 : Forces 14 118 13 [1,6,0,9,0,8,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126673 : Forces 14 118 13 [1,6,12,9,0,8,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step126674 : Forces 14 118 13 [1,6,0,9,12,8,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step126675 : Forces 14 118 13 [1,6,0,9,0,8,11,10,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126676 : Forces 14 118 13 [1,6,0,9,0,8,11,10,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step78537 : Forces 14 118 12 [1,6,0,9,0,8,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126673⟩, True.intro⟩, step126674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126675⟩, True.intro⟩, step126676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78538 : Forces 14 118 12 [1,6,0,9,0,8,0,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41528e622394834518828c2)] ?_
  decide +kernel

theorem step78539 : Forces 14 118 12 [1,6,0,9,0,8,0,10,0,4,11,3,2] [] Required := by
  refine priced 10000 [(645,p 0xd94941320e61e314824418820c2),(323,p 0xa94941320e61e314824418820c2),(645,p 0xa94941120e61e314824418820c2),(322,p 0x29292239cc34529018c6)] ?_
  decide +kernel

theorem step40832 : Forces 14 118 11 [1,6,0,9,0,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78535⟩, True.intro⟩, step78536⟩, True.intro⟩, step78537⟩, True.intro⟩, step78538⟩, True.intro⟩, step78539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40833 : Forces 14 118 11 [1,6,0,9,0,8,0,0,10,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step40834 : Forces 14 118 11 [1,6,0,9,0,8,0,0,0,4,10,3,2] [] Required := by
  refine priced 10001 [(1053,p 0x1b55120e61e314824418820c2),(789,p 0x154511ce61a314824318818c2),(526,p 0x2a8a239cc34529018c6)] ?_
  decide +kernel

theorem step21825 : Forces 14 118 10 [1,6,0,9,0,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40829⟩, True.intro⟩, step40830⟩, True.intro⟩, step40831⟩, step40832⟩, step40833⟩, True.intro⟩, step40834⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
