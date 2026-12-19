import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38618 : Forces 14 118 11 [1,6,9,0,0,4,0,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step73407 : Forces 14 118 12 [1,6,9,10,0,4,0,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea9273111ca40c51852882942),(2,p 0xd9ab51555320e61e3148),(2,p 0x6ad64d3447398314a)] ?_
  decide +kernel

theorem step73408 : Forces 14 118 12 [1,6,9,10,11,4,0,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73409 : Forces 14 118 12 [1,6,9,10,0,4,11,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120567 : Forces 14 118 13 [1,6,9,10,0,4,0,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120568 : Forces 14 118 13 [1,6,9,10,12,4,0,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120569 : Forces 14 118 13 [1,6,9,10,0,4,12,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step154403 : Forces 14 118 14 [1,6,9,10,0,4,0,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154404 : Forces 14 118 14 [1,6,9,10,13,4,0,11,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step170493 : Forces 14 118 15 [1,6,9,10,0,4,13,11,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step170494 : Forces 14 118 15 [1,6,9,10,14,4,13,11,12,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step170495 : Forces 14 118 15 [1,6,9,10,0,4,13,11,12,8,14,3,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step154405 : Forces 14 118 14 [1,6,9,10,0,4,13,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154406 : Forces 14 118 14 [1,6,9,10,0,4,0,11,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120570 : Forces 14 118 13 [1,6,9,10,0,4,0,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154404⟩, True.intro⟩, step154405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120571 : Forces 14 118 13 [1,6,9,10,0,4,0,11,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73410 : Forces 14 118 12 [1,6,9,10,0,4,0,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120568⟩, True.intro⟩, step120569⟩, True.intro⟩, step120570⟩, True.intro⟩, step120571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73411 : Forces 14 118 12 [1,6,9,10,0,4,0,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step73412 : Forces 14 118 12 [1,6,9,10,0,4,0,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38619 : Forces 14 118 11 [1,6,9,10,0,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73408⟩, True.intro⟩, step73409⟩, step73410⟩, step73411⟩, True.intro⟩, step73412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73413 : Forces 14 118 12 [1,6,9,0,10,4,0,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step73414 : Forces 14 118 12 [1,6,9,11,10,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step73415 : Forces 14 118 12 [1,6,9,0,10,4,11,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120572 : Forces 14 118 13 [1,6,9,0,10,4,0,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120573 : Forces 14 118 13 [1,6,9,12,10,4,0,11,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120574 : Forces 14 118 13 [1,6,9,0,10,4,12,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step154407 : Forces 14 118 14 [1,6,9,0,10,4,0,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154408 : Forces 14 118 14 [1,6,9,13,10,4,0,11,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step186639 : Forces 14 118 19 [1,6,9,0,10,4,13,11,12,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186640 : Forces 14 118 19 [1,6,9,18,10,4,13,11,12,8,0,3,2] [] Required := by
  refine collision 0 5 6 10 44 ?_
  decide +kernel

theorem step186641 : Forces 14 118 19 [1,6,9,0,10,4,13,11,12,8,18,3,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step186037 : Forces 14 118 18 [1,6,9,0,10,4,13,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step186639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184050 : Forces 14 118 17 [1,6,9,0,10,4,13,11,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186037
  decide +kernel

theorem step179074 : Forces 14 118 16 [1,6,9,0,10,4,13,11,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184050
  decide +kernel

theorem step170496 : Forces 14 118 15 [1,6,9,0,10,4,13,11,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179074
  decide +kernel

theorem step154409 : Forces 14 118 14 [1,6,9,0,10,4,13,11,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170496
  decide +kernel

theorem step154410 : Forces 14 118 14 [1,6,9,0,10,4,0,11,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120575 : Forces 14 118 13 [1,6,9,0,10,4,0,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154408⟩, True.intro⟩, True.intro⟩, step154409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120576 : Forces 14 118 13 [1,6,9,0,10,4,0,11,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73416 : Forces 14 118 12 [1,6,9,0,10,4,0,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120573⟩, True.intro⟩, True.intro⟩, step120574⟩, True.intro⟩, step120575⟩, True.intro⟩, step120576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120577 : Forces 14 118 13 [1,6,9,0,10,4,0,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step120578 : Forces 14 118 13 [1,6,9,12,10,4,0,0,11,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step120579 : Forces 14 118 13 [1,6,9,0,10,4,12,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step154411 : Forces 14 118 14 [1,6,9,0,10,4,0,12,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154412 : Forces 14 118 14 [1,6,9,13,10,4,0,12,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step186642 : Forces 14 118 19 [1,6,9,0,10,4,13,12,11,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186643 : Forces 14 118 19 [1,6,9,18,10,4,13,12,11,8,0,3,2] [] Required := by
  refine collision 0 5 6 10 44 ?_
  decide +kernel

theorem step186644 : Forces 14 118 19 [1,6,9,0,10,4,13,12,11,8,18,3,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step186038 : Forces 14 118 18 [1,6,9,0,10,4,13,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step186642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184051 : Forces 14 118 17 [1,6,9,0,10,4,13,12,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186038
  decide +kernel

theorem step179075 : Forces 14 118 16 [1,6,9,0,10,4,13,12,11,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184051
  decide +kernel

theorem step170497 : Forces 14 118 15 [1,6,9,0,10,4,13,12,11,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179075
  decide +kernel

theorem step154413 : Forces 14 118 14 [1,6,9,0,10,4,13,12,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170497
  decide +kernel

theorem step154414 : Forces 14 118 14 [1,6,9,0,10,4,0,12,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120580 : Forces 14 118 13 [1,6,9,0,10,4,0,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step154411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154412⟩, True.intro⟩, True.intro⟩, step154413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120581 : Forces 14 118 13 [1,6,9,0,10,4,0,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73417 : Forces 14 118 12 [1,6,9,0,10,4,0,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120578⟩, True.intro⟩, True.intro⟩, step120579⟩, step120580⟩, True.intro⟩, True.intro⟩, step120581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73418 : Forces 14 118 12 [1,6,9,0,10,4,0,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38620 : Forces 14 118 11 [1,6,9,0,10,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73414⟩, True.intro⟩, True.intro⟩, step73415⟩, step73416⟩, step73417⟩, True.intro⟩, step73418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73419 : Forces 14 118 12 [1,6,9,0,0,4,10,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step120582 : Forces 14 118 13 [1,6,9,11,0,4,10,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step120583 : Forces 14 118 13 [1,6,9,11,12,4,10,0,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step120584 : Forces 14 118 13 [1,6,9,11,0,4,10,12,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step120585 : Forces 14 118 13 [1,6,9,11,0,4,10,0,12,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120586 : Forces 14 118 13 [1,6,9,11,0,4,10,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73420 : Forces 14 118 12 [1,6,9,11,0,4,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120583⟩, True.intro⟩, True.intro⟩, step120584⟩, step120585⟩, True.intro⟩, step120586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73421 : Forces 14 118 12 [1,6,9,0,11,4,10,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step120587 : Forces 14 118 13 [1,6,9,0,0,4,10,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step120588 : Forces 14 118 13 [1,6,9,12,0,4,10,11,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step120589 : Forces 14 118 13 [1,6,9,0,12,4,10,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step154415 : Forces 14 118 14 [1,6,9,0,0,4,10,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step186039 : Forces 14 118 18 [1,6,9,13,0,4,10,11,12,8,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step186040 : Forces 14 118 18 [1,6,9,13,17,4,10,11,12,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step186041 : Forces 14 118 18 [1,6,9,13,0,4,10,11,12,8,17,3,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step184052 : Forces 14 118 17 [1,6,9,13,0,4,10,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step186039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179076 : Forces 14 118 16 [1,6,9,13,0,4,10,11,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184052
  decide +kernel

theorem step170498 : Forces 14 118 15 [1,6,9,13,0,4,10,11,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179076
  decide +kernel

theorem step154416 : Forces 14 118 14 [1,6,9,13,0,4,10,11,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170498
  decide +kernel

theorem step186645 : Forces 14 118 19 [1,6,9,0,13,4,10,11,12,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186646 : Forces 14 118 19 [1,6,9,18,13,4,10,11,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 10 31 ?_
  decide +kernel

theorem step186647 : Forces 14 118 19 [1,6,9,0,13,4,10,11,12,8,18,3,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step186042 : Forces 14 118 18 [1,6,9,0,13,4,10,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step186645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184053 : Forces 14 118 17 [1,6,9,0,13,4,10,11,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186042
  decide +kernel

theorem step179077 : Forces 14 118 16 [1,6,9,0,13,4,10,11,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184053
  decide +kernel

theorem step170499 : Forces 14 118 15 [1,6,9,0,13,4,10,11,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179077
  decide +kernel

theorem step154417 : Forces 14 118 14 [1,6,9,0,13,4,10,11,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170499
  decide +kernel

theorem step154418 : Forces 14 118 14 [1,6,9,0,0,4,10,11,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120590 : Forces 14 118 13 [1,6,9,0,0,4,10,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154416⟩, step154417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120591 : Forces 14 118 13 [1,6,9,0,0,4,10,11,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73422 : Forces 14 118 12 [1,6,9,0,0,4,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120588⟩, step120589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120590⟩, True.intro⟩, step120591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120592 : Forces 14 118 13 [1,6,9,0,0,4,10,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step154419 : Forces 14 118 14 [1,6,9,12,0,4,10,0,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154420 : Forces 14 118 14 [1,6,9,12,13,4,10,0,11,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step154421 : Forces 14 118 14 [1,6,9,12,0,4,10,13,11,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step154422 : Forces 14 118 14 [1,6,9,12,0,4,10,0,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120593 : Forces 14 118 13 [1,6,9,12,0,4,10,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step154419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154420⟩, True.intro⟩, True.intro⟩, step154421⟩, True.intro⟩, True.intro⟩, step154422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120594 : Forces 14 118 13 [1,6,9,0,12,4,10,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step154423 : Forces 14 118 14 [1,6,9,0,0,4,10,12,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154424 : Forces 14 118 14 [1,6,9,13,0,4,10,12,11,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step186648 : Forces 14 118 19 [1,6,9,0,13,4,10,12,11,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186649 : Forces 14 118 19 [1,6,9,18,13,4,10,12,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 10 31 ?_
  decide +kernel

theorem step186650 : Forces 14 118 19 [1,6,9,0,13,4,10,12,11,8,18,3,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step186043 : Forces 14 118 18 [1,6,9,0,13,4,10,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step186648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184054 : Forces 14 118 17 [1,6,9,0,13,4,10,12,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186043
  decide +kernel

theorem step179078 : Forces 14 118 16 [1,6,9,0,13,4,10,12,11,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184054
  decide +kernel

theorem step170500 : Forces 14 118 15 [1,6,9,0,13,4,10,12,11,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179078
  decide +kernel

theorem step154425 : Forces 14 118 14 [1,6,9,0,13,4,10,12,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170500
  decide +kernel

theorem step154426 : Forces 14 118 14 [1,6,9,0,0,4,10,12,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120595 : Forces 14 118 13 [1,6,9,0,0,4,10,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step154423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154424⟩, step154425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120596 : Forces 14 118 13 [1,6,9,0,0,4,10,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73423 : Forces 14 118 12 [1,6,9,0,0,4,10,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120593⟩, step120594⟩, True.intro⟩, True.intro⟩, step120595⟩, True.intro⟩, True.intro⟩, step120596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73424 : Forces 14 118 12 [1,6,9,0,0,4,10,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38621 : Forces 14 118 11 [1,6,9,0,0,4,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73420⟩, step73421⟩, True.intro⟩, True.intro⟩, step73422⟩, step73423⟩, True.intro⟩, step73424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73425 : Forces 14 118 12 [1,6,9,0,0,4,0,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step120597 : Forces 14 118 13 [1,6,9,11,0,4,0,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120598 : Forces 14 118 13 [1,6,9,11,12,4,0,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120599 : Forces 14 118 13 [1,6,9,11,0,4,12,10,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step120600 : Forces 14 118 13 [1,6,9,11,0,4,0,10,12,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120601 : Forces 14 118 13 [1,6,9,11,0,4,0,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73426 : Forces 14 118 12 [1,6,9,11,0,4,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120598⟩, True.intro⟩, step120599⟩, True.intro⟩, step120600⟩, True.intro⟩, step120601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73427 : Forces 14 118 12 [1,6,9,0,11,4,0,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73428 : Forces 14 118 12 [1,6,9,0,0,4,11,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120602 : Forces 14 118 13 [1,6,9,0,0,4,0,10,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step120603 : Forces 14 118 13 [1,6,9,12,0,4,0,10,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step120604 : Forces 14 118 13 [1,6,9,0,12,4,0,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120605 : Forces 14 118 13 [1,6,9,0,0,4,12,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120606 : Forces 14 118 13 [1,6,9,0,0,4,0,10,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73429 : Forces 14 118 12 [1,6,9,0,0,4,0,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120603⟩, step120604⟩, True.intro⟩, step120605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73430 : Forces 14 118 12 [1,6,9,0,0,4,0,10,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38622 : Forces 14 118 11 [1,6,9,0,0,4,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73426⟩, step73427⟩, True.intro⟩, step73428⟩, True.intro⟩, step73429⟩, True.intro⟩, step73430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73431 : Forces 14 118 12 [1,6,9,0,0,4,0,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step120607 : Forces 14 118 13 [1,6,9,11,0,4,0,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step120608 : Forces 14 118 13 [1,6,9,11,12,4,0,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120609 : Forces 14 118 13 [1,6,9,11,0,4,12,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step154427 : Forces 14 118 14 [1,6,9,11,0,4,0,12,10,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154428 : Forces 14 118 14 [1,6,9,11,13,4,0,12,10,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step170501 : Forces 14 118 15 [1,6,9,11,0,4,13,12,10,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step170502 : Forces 14 118 15 [1,6,9,11,14,4,13,12,10,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step170503 : Forces 14 118 15 [1,6,9,11,0,4,13,12,10,8,14,3,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step154429 : Forces 14 118 14 [1,6,9,11,0,4,13,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step170501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154430 : Forces 14 118 14 [1,6,9,11,0,4,0,12,10,8,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step120610 : Forces 14 118 13 [1,6,9,11,0,4,0,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step154427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154428⟩, True.intro⟩, step154429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120611 : Forces 14 118 13 [1,6,9,11,0,4,0,0,10,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73432 : Forces 14 118 12 [1,6,9,11,0,4,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120608⟩, True.intro⟩, step120609⟩, step120610⟩, True.intro⟩, True.intro⟩, step120611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73433 : Forces 14 118 12 [1,6,9,0,11,4,0,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73434 : Forces 14 118 12 [1,6,9,0,0,4,11,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step120612 : Forces 14 118 13 [1,6,9,0,0,4,0,11,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step120613 : Forces 14 118 13 [1,6,9,12,0,4,0,11,10,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step120614 : Forces 14 118 13 [1,6,9,0,12,4,0,11,10,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step120615 : Forces 14 118 13 [1,6,9,0,0,4,12,11,10,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step120616 : Forces 14 118 13 [1,6,9,0,0,4,0,11,10,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73435 : Forces 14 118 12 [1,6,9,0,0,4,0,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120613⟩, step120614⟩, True.intro⟩, step120615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73436 : Forces 14 118 12 [1,6,9,0,0,4,0,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38623 : Forces 14 118 11 [1,6,9,0,0,4,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step73431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73432⟩, step73433⟩, True.intro⟩, step73434⟩, step73435⟩, True.intro⟩, True.intro⟩, step73436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38624 : Forces 14 118 11 [1,6,9,0,0,4,0,0,0,8,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20746 : Forces 14 118 10 [1,6,9,0,0,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38619⟩, step38620⟩, True.intro⟩, step38621⟩, step38622⟩, step38623⟩, True.intro⟩, step38624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38625 : Forces 14 118 11 [1,6,0,9,0,4,0,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step73437 : Forces 14 118 12 [1,6,10,9,0,4,0,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea9273111ca40c51852882942),(2,p 0xd9ab51555320e61e3148),(2,p 0x6ad64d3447398314a)] ?_
  decide +kernel

theorem step73438 : Forces 14 118 12 [1,6,10,9,11,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step73439 : Forces 14 118 12 [1,6,10,9,0,4,11,0,0,8,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x366ad46d529071483111ca40c51862883142),(3,p 0x6cd5a8aaa4a0e21061e3148),(1,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step120617 : Forces 14 118 13 [1,6,10,9,0,4,0,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120618 : Forces 14 118 13 [1,6,10,9,12,4,0,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120619 : Forces 14 118 13 [1,6,10,9,0,4,12,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step154431 : Forces 14 118 14 [1,6,10,9,0,4,0,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154432 : Forces 14 118 14 [1,6,10,9,13,4,0,11,12,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step154433 : Forces 14 118 14 [1,6,10,9,0,4,13,11,12,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step154434 : Forces 14 118 14 [1,6,10,9,0,4,0,11,12,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120620 : Forces 14 118 13 [1,6,10,9,0,4,0,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154432⟩, True.intro⟩, step154433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120621 : Forces 14 118 13 [1,6,10,9,0,4,0,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73440 : Forces 14 118 12 [1,6,10,9,0,4,0,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120618⟩, True.intro⟩, step120619⟩, True.intro⟩, step120620⟩, True.intro⟩, step120621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73441 : Forces 14 118 12 [1,6,10,9,0,4,0,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step73442 : Forces 14 118 12 [1,6,10,9,0,4,0,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38626 : Forces 14 118 11 [1,6,10,9,0,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73438⟩, True.intro⟩, step73439⟩, step73440⟩, step73441⟩, True.intro⟩, step73442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38627 : Forces 14 118 11 [1,6,0,9,10,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd5a8db6a94730939441c834618830c2),(278,p 0x6cd5a8daea92730839441c834618830c2),(185,p 0x6cd5a8daa992730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2),(185,p 0x366ad455344739839ca24318818c2)] ?_
  decide +kernel

theorem step73443 : Forces 14 118 12 [1,6,0,9,0,4,10,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120622 : Forces 14 118 13 [1,6,11,9,0,4,10,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step120623 : Forces 14 118 13 [1,6,11,9,12,4,10,0,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step120624 : Forces 14 118 13 [1,6,11,9,0,4,10,12,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step120625 : Forces 14 118 13 [1,6,11,9,0,4,10,0,12,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120626 : Forces 14 118 13 [1,6,11,9,0,4,10,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73444 : Forces 14 118 12 [1,6,11,9,0,4,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120623⟩, True.intro⟩, True.intro⟩, step120624⟩, step120625⟩, True.intro⟩, step120626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73445 : Forces 14 118 12 [1,6,0,9,11,4,10,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step120627 : Forces 14 118 13 [1,6,0,9,0,4,10,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120628 : Forces 14 118 13 [1,6,12,9,0,4,10,11,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step120629 : Forces 14 118 13 [1,6,0,9,12,4,10,11,0,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step154435 : Forces 14 118 14 [1,6,0,9,0,4,10,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154436 : Forces 14 118 14 [1,6,13,9,0,4,10,11,12,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154437 : Forces 14 118 14 [1,6,0,9,13,4,10,11,12,8,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xd9ab50d5a45ad03c618830c2),(469,p 0x6cd5a86ad234518828c2),(469,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step154438 : Forces 14 118 14 [1,6,0,9,0,4,10,11,12,8,13,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step120630 : Forces 14 118 13 [1,6,0,9,0,4,10,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154436⟩, True.intro⟩, step154437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120631 : Forces 14 118 13 [1,6,0,9,0,4,10,11,0,8,12,3,2] [] Required := by
  refine collision 5 8 9 13 25 ?_
  decide +kernel

theorem step73446 : Forces 14 118 12 [1,6,0,9,0,4,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120628⟩, True.intro⟩, step120629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120630⟩, True.intro⟩, step120631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120632 : Forces 14 118 13 [1,6,0,9,0,4,10,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120633 : Forces 14 118 13 [1,6,12,9,0,4,10,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120634 : Forces 14 118 13 [1,6,0,9,12,4,10,0,11,8,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154439 : Forces 14 118 14 [1,6,0,9,0,4,10,12,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154440 : Forces 14 118 14 [1,6,13,9,0,4,10,12,11,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154441 : Forces 14 118 14 [1,6,0,9,13,4,10,12,11,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step154442 : Forces 14 118 14 [1,6,0,9,0,4,10,12,11,8,13,3,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step120635 : Forces 14 118 13 [1,6,0,9,0,4,10,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step154439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154440⟩, True.intro⟩, step154441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120636 : Forces 14 118 13 [1,6,0,9,0,4,10,0,11,8,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73447 : Forces 14 118 12 [1,6,0,9,0,4,10,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120633⟩, True.intro⟩, step120634⟩, True.intro⟩, True.intro⟩, step120635⟩, True.intro⟩, True.intro⟩, step120636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73448 : Forces 14 118 12 [1,6,0,9,0,4,10,0,0,8,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38628 : Forces 14 118 11 [1,6,0,9,0,4,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73444⟩, True.intro⟩, step73445⟩, True.intro⟩, True.intro⟩, step73446⟩, step73447⟩, True.intro⟩, step73448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73449 : Forces 14 118 12 [1,6,0,9,0,4,0,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step120637 : Forces 14 118 13 [1,6,11,9,0,4,0,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120638 : Forces 14 118 13 [1,6,11,9,12,4,0,10,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120639 : Forces 14 118 13 [1,6,11,9,0,4,12,10,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step120640 : Forces 14 118 13 [1,6,11,9,0,4,0,10,12,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120641 : Forces 14 118 13 [1,6,11,9,0,4,0,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73450 : Forces 14 118 12 [1,6,11,9,0,4,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120638⟩, True.intro⟩, step120639⟩, True.intro⟩, step120640⟩, True.intro⟩, step120641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73451 : Forces 14 118 12 [1,6,0,9,11,4,0,10,0,8,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step120642 : Forces 14 118 13 [1,6,0,9,0,4,11,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120643 : Forces 14 118 13 [1,6,12,9,0,4,11,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step120644 : Forces 14 118 13 [1,6,0,9,12,4,11,10,0,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step154443 : Forces 14 118 14 [1,6,0,9,0,4,11,10,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154444 : Forces 14 118 14 [1,6,13,9,0,4,11,10,12,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154445 : Forces 14 118 14 [1,6,0,9,13,4,11,10,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step154446 : Forces 14 118 14 [1,6,0,9,0,4,11,10,12,8,13,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step120645 : Forces 14 118 13 [1,6,0,9,0,4,11,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154444⟩, True.intro⟩, step154445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120646 : Forces 14 118 13 [1,6,0,9,0,4,11,10,0,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73452 : Forces 14 118 12 [1,6,0,9,0,4,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120643⟩, True.intro⟩, step120644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120645⟩, True.intro⟩, step120646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120647 : Forces 14 118 13 [1,6,0,9,0,4,0,10,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120648 : Forces 14 118 13 [1,6,12,9,0,4,0,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120649 : Forces 14 118 13 [1,6,0,9,12,4,0,10,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step154447 : Forces 14 118 14 [1,6,0,9,0,4,12,10,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154448 : Forces 14 118 14 [1,6,13,9,0,4,12,10,11,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154449 : Forces 14 118 14 [1,6,0,9,13,4,12,10,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step154450 : Forces 14 118 14 [1,6,0,9,0,4,12,10,11,8,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120650 : Forces 14 118 13 [1,6,0,9,0,4,12,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step154447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154448⟩, True.intro⟩, step154449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120651 : Forces 14 118 13 [1,6,0,9,0,4,0,10,11,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73453 : Forces 14 118 12 [1,6,0,9,0,4,0,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120648⟩, True.intro⟩, step120649⟩, True.intro⟩, step120650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73454 : Forces 14 118 12 [1,6,0,9,0,4,0,10,0,8,11,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38629 : Forces 14 118 11 [1,6,0,9,0,4,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73450⟩, True.intro⟩, step73451⟩, True.intro⟩, step73452⟩, True.intro⟩, step73453⟩, True.intro⟩, step73454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73455 : Forces 14 118 12 [1,6,0,9,0,4,0,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step73456 : Forces 14 118 12 [1,6,11,9,0,4,0,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step73457 : Forces 14 118 12 [1,6,0,9,11,4,0,0,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step120652 : Forces 14 118 13 [1,6,0,9,0,4,11,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120653 : Forces 14 118 13 [1,6,12,9,0,4,11,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120654 : Forces 14 118 13 [1,6,0,9,12,4,11,0,10,8,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154451 : Forces 14 118 14 [1,6,0,9,0,4,11,12,10,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154452 : Forces 14 118 14 [1,6,13,9,0,4,11,12,10,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step154453 : Forces 14 118 14 [1,6,0,9,13,4,11,12,10,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step154454 : Forces 14 118 14 [1,6,0,9,0,4,11,12,10,8,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step120655 : Forces 14 118 13 [1,6,0,9,0,4,11,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step154451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154452⟩, True.intro⟩, step154453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120656 : Forces 14 118 13 [1,6,0,9,0,4,11,0,10,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73458 : Forces 14 118 12 [1,6,0,9,0,4,11,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120653⟩, True.intro⟩, step120654⟩, True.intro⟩, True.intro⟩, step120655⟩, True.intro⟩, True.intro⟩, step120656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120657 : Forces 14 118 13 [1,6,0,9,0,4,0,11,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120658 : Forces 14 118 13 [1,6,12,9,0,4,0,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120659 : Forces 14 118 13 [1,6,0,9,12,4,0,11,10,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step154455 : Forces 14 118 14 [1,6,0,9,0,4,12,11,10,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154456 : Forces 14 118 14 [1,6,13,9,0,4,12,11,10,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step154457 : Forces 14 118 14 [1,6,0,9,13,4,12,11,10,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step154458 : Forces 14 118 14 [1,6,0,9,0,4,12,11,10,8,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step120660 : Forces 14 118 13 [1,6,0,9,0,4,12,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step154455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154456⟩, True.intro⟩, step154457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120661 : Forces 14 118 13 [1,6,0,9,0,4,0,11,10,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73459 : Forces 14 118 12 [1,6,0,9,0,4,0,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120658⟩, True.intro⟩, step120659⟩, True.intro⟩, step120660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73460 : Forces 14 118 12 [1,6,0,9,0,4,0,0,10,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step38630 : Forces 14 118 11 [1,6,0,9,0,4,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step73455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73456⟩, True.intro⟩, step73457⟩, True.intro⟩, step73458⟩, step73459⟩, True.intro⟩, True.intro⟩, step73460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38631 : Forces 14 118 11 [1,6,0,9,0,4,0,0,0,8,10,3,2] [] Required := by
  refine priced 10000 [(385,p 0x1b55120e61e394824418820c2),(384,p 0x1b55120e61e314824418820c2),(385,p 0x174d120e61e314824418820c2),(769,p 0x154d11ce61a314824318818c2),(769,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step20747 : Forces 14 118 10 [1,6,0,9,0,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38626⟩, True.intro⟩, step38627⟩, True.intro⟩, step38628⟩, step38629⟩, step38630⟩, True.intro⟩, step38631⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
