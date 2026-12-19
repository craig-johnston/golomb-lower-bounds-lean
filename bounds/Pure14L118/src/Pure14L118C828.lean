import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38646 : Forces 14 118 11 [1,6,0,0,0,4,0,9,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step73515 : Forces 14 118 12 [1,6,10,0,0,4,0,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step120782 : Forces 14 118 13 [1,6,10,11,0,4,0,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120783 : Forces 14 118 13 [1,6,10,11,12,4,0,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120784 : Forces 14 118 13 [1,6,10,11,0,4,12,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step120785 : Forces 14 118 13 [1,6,10,11,0,4,0,9,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step120786 : Forces 14 118 13 [1,6,10,11,0,4,0,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73516 : Forces 14 118 12 [1,6,10,11,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120783⟩, True.intro⟩, step120784⟩, True.intro⟩, step120785⟩, True.intro⟩, step120786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120787 : Forces 14 118 13 [1,6,10,0,11,4,0,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120788 : Forces 14 118 13 [1,6,10,12,11,4,0,9,0,8,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step120789 : Forces 14 118 13 [1,6,10,0,11,4,12,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step154482 : Forces 14 118 14 [1,6,10,0,11,4,0,9,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154483 : Forces 14 118 14 [1,6,10,13,11,4,0,9,12,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step154484 : Forces 14 118 14 [1,6,10,0,11,4,13,9,12,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step154485 : Forces 14 118 14 [1,6,10,0,11,4,0,9,12,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120790 : Forces 14 118 13 [1,6,10,0,11,4,0,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154483⟩, True.intro⟩, True.intro⟩, step154484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120791 : Forces 14 118 13 [1,6,10,0,11,4,0,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73517 : Forces 14 118 12 [1,6,10,0,11,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120788⟩, True.intro⟩, True.intro⟩, step120789⟩, True.intro⟩, step120790⟩, True.intro⟩, step120791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120792 : Forces 14 118 13 [1,6,10,0,0,4,11,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step154486 : Forces 14 118 14 [1,6,10,12,0,4,11,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step154487 : Forces 14 118 14 [1,6,10,12,13,4,11,9,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step154488 : Forces 14 118 14 [1,6,10,12,0,4,11,9,13,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step154489 : Forces 14 118 14 [1,6,10,12,0,4,11,9,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120793 : Forces 14 118 13 [1,6,10,12,0,4,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step154486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154488⟩, True.intro⟩, step154489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120794 : Forces 14 118 13 [1,6,10,0,12,4,11,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120795 : Forces 14 118 13 [1,6,10,0,0,4,11,9,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120796 : Forces 14 118 13 [1,6,10,0,0,4,11,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73518 : Forces 14 118 12 [1,6,10,0,0,4,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120793⟩, step120794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120795⟩, True.intro⟩, step120796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120797 : Forces 14 118 13 [1,6,10,0,0,4,0,9,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step120798 : Forces 14 118 13 [1,6,10,12,0,4,0,9,11,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step120799 : Forces 14 118 13 [1,6,10,0,12,4,0,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120800 : Forces 14 118 13 [1,6,10,0,0,4,12,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step120801 : Forces 14 118 13 [1,6,10,0,0,4,0,9,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73519 : Forces 14 118 12 [1,6,10,0,0,4,0,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120798⟩, step120799⟩, True.intro⟩, step120800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73520 : Forces 14 118 12 [1,6,10,0,0,4,0,9,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38647 : Forces 14 118 11 [1,6,10,0,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73516⟩, step73517⟩, True.intro⟩, step73518⟩, True.intro⟩, step73519⟩, True.intro⟩, step73520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73521 : Forces 14 118 12 [1,6,0,10,0,4,0,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step120802 : Forces 14 118 13 [1,6,11,10,0,4,0,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120803 : Forces 14 118 13 [1,6,11,10,12,4,0,9,0,8,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step120804 : Forces 14 118 13 [1,6,11,10,0,4,12,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step120805 : Forces 14 118 13 [1,6,11,10,0,4,0,9,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step120806 : Forces 14 118 13 [1,6,11,10,0,4,0,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73522 : Forces 14 118 12 [1,6,11,10,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120803⟩, True.intro⟩, step120804⟩, True.intro⟩, step120805⟩, True.intro⟩, step120806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73523 : Forces 14 118 12 [1,6,0,10,11,4,0,9,0,8,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step120807 : Forces 14 118 13 [1,6,0,10,0,4,11,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step154490 : Forces 14 118 14 [1,6,12,10,0,4,11,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step154491 : Forces 14 118 14 [1,6,12,10,13,4,11,9,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step154492 : Forces 14 118 14 [1,6,12,10,0,4,11,9,13,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step154493 : Forces 14 118 14 [1,6,12,10,0,4,11,9,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120808 : Forces 14 118 13 [1,6,12,10,0,4,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step154490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154492⟩, True.intro⟩, step154493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120809 : Forces 14 118 13 [1,6,0,10,12,4,11,9,0,8,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120810 : Forces 14 118 13 [1,6,0,10,0,4,11,9,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120811 : Forces 14 118 13 [1,6,0,10,0,4,11,9,0,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73524 : Forces 14 118 12 [1,6,0,10,0,4,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120808⟩, True.intro⟩, step120809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120810⟩, True.intro⟩, step120811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120812 : Forces 14 118 13 [1,6,0,10,0,4,0,9,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120813 : Forces 14 118 13 [1,6,12,10,0,4,0,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120814 : Forces 14 118 13 [1,6,0,10,12,4,0,9,11,8,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step154494 : Forces 14 118 14 [1,6,0,10,0,4,12,9,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154495 : Forces 14 118 14 [1,6,13,10,0,4,12,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154496 : Forces 14 118 14 [1,6,0,10,13,4,12,9,11,8,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xd9ab50d5a45ad03c618830c2),(469,p 0x6cd5a86ad234518828c2),(469,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step154497 : Forces 14 118 14 [1,6,0,10,0,4,12,9,11,8,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120815 : Forces 14 118 13 [1,6,0,10,0,4,12,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step154494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154495⟩, True.intro⟩, step154496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120816 : Forces 14 118 13 [1,6,0,10,0,4,0,9,11,8,12,3,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step73525 : Forces 14 118 12 [1,6,0,10,0,4,0,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step120812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120813⟩, True.intro⟩, step120814⟩, True.intro⟩, step120815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73526 : Forces 14 118 12 [1,6,0,10,0,4,0,9,0,8,11,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38648 : Forces 14 118 11 [1,6,0,10,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73522⟩, True.intro⟩, step73523⟩, True.intro⟩, step73524⟩, True.intro⟩, step73525⟩, True.intro⟩, step73526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73527 : Forces 14 118 12 [1,6,0,0,10,4,0,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step120817 : Forces 14 118 13 [1,6,11,0,10,4,0,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120818 : Forces 14 118 13 [1,6,11,12,10,4,0,9,0,8,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step154498 : Forces 14 118 14 [1,6,11,0,10,4,12,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154499 : Forces 14 118 14 [1,6,11,13,10,4,12,9,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step154500 : Forces 14 118 14 [1,6,11,0,10,4,12,9,13,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step154501 : Forces 14 118 14 [1,6,11,0,10,4,12,9,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120819 : Forces 14 118 13 [1,6,11,0,10,4,12,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step154498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154500⟩, True.intro⟩, step154501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154502 : Forces 14 118 14 [1,6,11,0,10,4,0,9,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154503 : Forces 14 118 14 [1,6,11,13,10,4,0,9,12,8,0,3,2] [] Required := by
  refine priced 10002 [(755,p 0x1b356a1ab48d5a0a94730939439c8),(188,p 0x1b2d6a2239cc),(189,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step154504 : Forces 14 118 14 [1,6,11,0,10,4,13,9,12,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step154505 : Forces 14 118 14 [1,6,11,0,10,4,0,9,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120820 : Forces 14 118 13 [1,6,11,0,10,4,0,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154503⟩, True.intro⟩, True.intro⟩, step154504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120821 : Forces 14 118 13 [1,6,11,0,10,4,0,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73528 : Forces 14 118 12 [1,6,11,0,10,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120818⟩, True.intro⟩, True.intro⟩, step120819⟩, True.intro⟩, step120820⟩, True.intro⟩, step120821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73529 : Forces 14 118 12 [1,6,0,11,10,4,0,9,0,8,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step120822 : Forces 14 118 13 [1,6,0,0,10,4,11,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step154506 : Forces 14 118 14 [1,6,12,0,10,4,11,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154507 : Forces 14 118 14 [1,6,12,13,10,4,11,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step184065 : Forces 14 118 17 [1,6,12,0,10,4,11,9,13,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184066 : Forces 14 118 17 [1,6,12,16,10,4,11,9,13,8,0,3,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step184067 : Forces 14 118 17 [1,6,12,0,10,4,11,9,13,8,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step179122 : Forces 14 118 16 [1,6,12,0,10,4,11,9,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step184065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170578 : Forces 14 118 15 [1,6,12,0,10,4,11,9,13,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179122
  decide +kernel

theorem step154508 : Forces 14 118 14 [1,6,12,0,10,4,11,9,13,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170578
  decide +kernel

theorem step154509 : Forces 14 118 14 [1,6,12,0,10,4,11,9,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120823 : Forces 14 118 13 [1,6,12,0,10,4,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step154506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154508⟩, True.intro⟩, step154509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120824 : Forces 14 118 13 [1,6,0,12,10,4,11,9,0,8,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120825 : Forces 14 118 13 [1,6,0,0,10,4,11,9,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120826 : Forces 14 118 13 [1,6,0,0,10,4,11,9,0,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73530 : Forces 14 118 12 [1,6,0,0,10,4,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120823⟩, step120824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120825⟩, True.intro⟩, step120826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73531 : Forces 14 118 12 [1,6,0,0,10,4,0,9,11,8,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step73532 : Forces 14 118 12 [1,6,0,0,10,4,0,9,0,8,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38649 : Forces 14 118 11 [1,6,0,0,10,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73528⟩, step73529⟩, True.intro⟩, True.intro⟩, step73530⟩, True.intro⟩, step73531⟩, True.intro⟩, step73532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73533 : Forces 14 118 12 [1,6,0,0,0,4,10,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step120827 : Forces 14 118 13 [1,6,11,0,0,4,10,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step120828 : Forces 14 118 13 [1,6,11,12,0,4,10,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step154510 : Forces 14 118 14 [1,6,11,0,12,4,10,9,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154511 : Forces 14 118 14 [1,6,11,13,12,4,10,9,0,8,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a),(1000,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step179123 : Forces 14 118 16 [1,6,11,0,12,4,10,9,13,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179124 : Forces 14 118 16 [1,6,11,15,12,4,10,9,13,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step179125 : Forces 14 118 16 [1,6,11,0,12,4,10,9,13,8,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170579 : Forces 14 118 15 [1,6,11,0,12,4,10,9,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step179123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154512 : Forces 14 118 14 [1,6,11,0,12,4,10,9,13,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170579
  decide +kernel

theorem step154513 : Forces 14 118 14 [1,6,11,0,12,4,10,9,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120829 : Forces 14 118 13 [1,6,11,0,12,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step154510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154512⟩, True.intro⟩, step154513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154514 : Forces 14 118 14 [1,6,11,0,0,4,10,9,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154515 : Forces 14 118 14 [1,6,11,13,0,4,10,9,12,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step154516 : Forces 14 118 14 [1,6,11,0,13,4,10,9,12,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step154517 : Forces 14 118 14 [1,6,11,0,0,4,10,9,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120830 : Forces 14 118 13 [1,6,11,0,0,4,10,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154515⟩, step154516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120831 : Forces 14 118 13 [1,6,11,0,0,4,10,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73534 : Forces 14 118 12 [1,6,11,0,0,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120828⟩, step120829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120830⟩, True.intro⟩, step120831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120832 : Forces 14 118 13 [1,6,0,11,0,4,10,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120833 : Forces 14 118 13 [1,6,12,11,0,4,10,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120834 : Forces 14 118 13 [1,6,0,11,12,4,10,9,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step120835 : Forces 14 118 13 [1,6,0,11,0,4,10,9,12,8,0,3,2] [] Required := by
  refine priced 10001 [(267,p 0x6cd5a86ad235682641483c618830c2),(133,p 0x366ad435692239482c418820c2),(933,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120836 : Forces 14 118 13 [1,6,0,11,0,4,10,9,0,8,12,3,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step73535 : Forces 14 118 12 [1,6,0,11,0,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120833⟩, True.intro⟩, step120834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120835⟩, True.intro⟩, step120836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120837 : Forces 14 118 13 [1,6,0,0,11,4,10,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step120838 : Forces 14 118 13 [1,6,12,0,11,4,10,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120839 : Forces 14 118 13 [1,6,0,12,11,4,10,9,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step120840 : Forces 14 118 13 [1,6,0,0,11,4,10,9,12,8,0,3,2] [] Required := by
  refine priced 10004 [(492,p 0x366ad435691ab4113c618830c2),(656,p 0xd9ab50d24318818c2),(163,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step120841 : Forces 14 118 13 [1,6,0,0,11,4,10,9,0,8,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73536 : Forces 14 118 12 [1,6,0,0,11,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step120837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120838⟩, step120839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120840⟩, True.intro⟩, step120841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73537 : Forces 14 118 12 [1,6,0,0,0,4,10,9,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step73538 : Forces 14 118 12 [1,6,0,0,0,4,10,9,0,8,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38650 : Forces 14 118 11 [1,6,0,0,0,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73534⟩, step73535⟩, step73536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73537⟩, True.intro⟩, step73538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73539 : Forces 14 118 12 [1,6,0,0,0,4,0,9,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73540 : Forces 14 118 12 [1,6,11,0,0,4,0,9,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step120842 : Forces 14 118 13 [1,6,0,11,0,4,0,9,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120843 : Forces 14 118 13 [1,6,12,11,0,4,0,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120844 : Forces 14 118 13 [1,6,0,11,12,4,0,9,10,8,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step154518 : Forces 14 118 14 [1,6,0,11,0,4,12,9,10,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154519 : Forces 14 118 14 [1,6,13,11,0,4,12,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step154520 : Forces 14 118 14 [1,6,0,11,13,4,12,9,10,8,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xd9ab50d5a45ad03c618830c2),(469,p 0x6cd5a86ad234518828c2),(469,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step154521 : Forces 14 118 14 [1,6,0,11,0,4,12,9,10,8,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step120845 : Forces 14 118 13 [1,6,0,11,0,4,12,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step154518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154519⟩, True.intro⟩, step154520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120846 : Forces 14 118 13 [1,6,0,11,0,4,0,9,10,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73541 : Forces 14 118 12 [1,6,0,11,0,4,0,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120843⟩, True.intro⟩, step120844⟩, True.intro⟩, step120845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73542 : Forces 14 118 12 [1,6,0,0,11,4,0,9,10,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step120847 : Forces 14 118 13 [1,6,0,0,0,4,11,9,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step120848 : Forces 14 118 13 [1,6,12,0,0,4,11,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step120849 : Forces 14 118 13 [1,6,0,12,0,4,11,9,10,8,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120850 : Forces 14 118 13 [1,6,0,0,12,4,11,9,10,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step120851 : Forces 14 118 13 [1,6,0,0,0,4,11,9,10,8,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73543 : Forces 14 118 12 [1,6,0,0,0,4,11,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step120847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120848⟩, step120849⟩, step120850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73544 : Forces 14 118 12 [1,6,0,0,0,4,0,9,10,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step38651 : Forces 14 118 11 [1,6,0,0,0,4,0,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step73539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73540⟩, step73541⟩, step73542⟩, True.intro⟩, step73543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38652 : Forces 14 118 11 [1,6,0,0,0,4,0,9,0,8,10,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step20750 : Forces 14 118 10 [1,6,0,0,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38647⟩, step38648⟩, step38649⟩, True.intro⟩, step38650⟩, True.intro⟩, step38651⟩, True.intro⟩, step38652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38653 : Forces 14 118 11 [1,6,0,0,0,4,0,0,9,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step38654 : Forces 14 118 11 [1,6,10,0,0,4,0,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step73545 : Forces 14 118 12 [1,6,0,10,0,4,0,0,9,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step73546 : Forces 14 118 12 [1,6,11,10,0,4,0,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step73547 : Forces 14 118 12 [1,6,0,10,11,4,0,0,9,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step120852 : Forces 14 118 13 [1,6,0,10,0,4,11,0,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154522 : Forces 14 118 14 [1,6,12,10,0,4,11,0,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154523 : Forces 14 118 14 [1,6,12,10,13,4,11,0,9,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154524 : Forces 14 118 14 [1,6,12,10,0,4,11,13,9,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step154525 : Forces 14 118 14 [1,6,12,10,0,4,11,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120853 : Forces 14 118 13 [1,6,12,10,0,4,11,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step154522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154523⟩, True.intro⟩, True.intro⟩, step154524⟩, True.intro⟩, True.intro⟩, step154525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120854 : Forces 14 118 13 [1,6,0,10,12,4,11,0,9,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step154526 : Forces 14 118 14 [1,6,0,10,0,4,11,12,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154527 : Forces 14 118 14 [1,6,13,10,0,4,11,12,9,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step154528 : Forces 14 118 14 [1,6,0,10,13,4,11,12,9,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154529 : Forces 14 118 14 [1,6,0,10,0,4,11,12,9,8,13,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step120855 : Forces 14 118 13 [1,6,0,10,0,4,11,12,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step154526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154527⟩, True.intro⟩, step154528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120856 : Forces 14 118 13 [1,6,0,10,0,4,11,0,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73548 : Forces 14 118 12 [1,6,0,10,0,4,11,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step120852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120853⟩, True.intro⟩, step120854⟩, True.intro⟩, True.intro⟩, step120855⟩, True.intro⟩, True.intro⟩, step120856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120857 : Forces 14 118 13 [1,6,0,10,0,4,0,11,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120858 : Forces 14 118 13 [1,6,12,10,0,4,0,11,9,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step120859 : Forces 14 118 13 [1,6,0,10,12,4,0,11,9,8,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step154530 : Forces 14 118 14 [1,6,0,10,0,4,12,11,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154531 : Forces 14 118 14 [1,6,13,10,0,4,12,11,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step154532 : Forces 14 118 14 [1,6,0,10,13,4,12,11,9,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154533 : Forces 14 118 14 [1,6,0,10,0,4,12,11,9,8,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120860 : Forces 14 118 13 [1,6,0,10,0,4,12,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step154530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154531⟩, True.intro⟩, step154532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120861 : Forces 14 118 13 [1,6,0,10,0,4,0,11,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73549 : Forces 14 118 12 [1,6,0,10,0,4,0,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step120857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120858⟩, True.intro⟩, step120859⟩, True.intro⟩, step120860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73550 : Forces 14 118 12 [1,6,0,10,0,4,0,0,9,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step38655 : Forces 14 118 11 [1,6,0,10,0,4,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step73545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73546⟩, True.intro⟩, step73547⟩, True.intro⟩, step73548⟩, step73549⟩, True.intro⟩, True.intro⟩, step73550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73551 : Forces 14 118 12 [1,6,0,0,10,4,0,0,9,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step73552 : Forces 14 118 12 [1,6,11,0,10,4,0,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step73553 : Forces 14 118 12 [1,6,0,11,10,4,0,0,9,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step120862 : Forces 14 118 13 [1,6,0,0,10,4,11,0,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154534 : Forces 14 118 14 [1,6,12,0,10,4,11,0,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154535 : Forces 14 118 14 [1,6,12,13,10,4,11,0,9,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step184068 : Forces 14 118 17 [1,6,12,0,10,4,11,13,9,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184069 : Forces 14 118 17 [1,6,12,16,10,4,11,13,9,8,0,3,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step184070 : Forces 14 118 17 [1,6,12,0,10,4,11,13,9,8,16,3,2] [] Required := by
  refine collision 0 3 10 12 19 ?_
  decide +kernel

theorem step179126 : Forces 14 118 16 [1,6,12,0,10,4,11,13,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step184068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170580 : Forces 14 118 15 [1,6,12,0,10,4,11,13,9,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179126
  decide +kernel

theorem step154536 : Forces 14 118 14 [1,6,12,0,10,4,11,13,9,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170580
  decide +kernel

theorem step154537 : Forces 14 118 14 [1,6,12,0,10,4,11,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120863 : Forces 14 118 13 [1,6,12,0,10,4,11,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step154534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154536⟩, True.intro⟩, True.intro⟩, step154537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120864 : Forces 14 118 13 [1,6,0,12,10,4,11,0,9,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step120865 : Forces 14 118 13 [1,6,0,0,10,4,11,12,9,8,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab40f34618830c2),(416,p 0x366ad435691ab40f34518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step120866 : Forces 14 118 13 [1,6,0,0,10,4,11,0,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73554 : Forces 14 118 12 [1,6,0,0,10,4,11,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step120862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120863⟩, step120864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120865⟩, True.intro⟩, True.intro⟩, step120866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73555 : Forces 14 118 12 [1,6,0,0,10,4,0,11,9,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73556 : Forces 14 118 12 [1,6,0,0,10,4,0,0,9,8,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38656 : Forces 14 118 11 [1,6,0,0,10,4,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step73551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73552⟩, step73553⟩, True.intro⟩, True.intro⟩, step73554⟩, step73555⟩, True.intro⟩, True.intro⟩, step73556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73557 : Forces 14 118 12 [1,6,0,0,0,4,10,0,9,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step73558 : Forces 14 118 12 [1,6,11,0,0,4,10,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step120867 : Forces 14 118 13 [1,6,0,11,0,4,10,0,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154538 : Forces 14 118 14 [1,6,12,11,0,4,10,0,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154539 : Forces 14 118 14 [1,6,12,11,13,4,10,0,9,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154540 : Forces 14 118 14 [1,6,12,11,0,4,10,13,9,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step154541 : Forces 14 118 14 [1,6,12,11,0,4,10,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120868 : Forces 14 118 13 [1,6,12,11,0,4,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step154538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154539⟩, True.intro⟩, True.intro⟩, step154540⟩, True.intro⟩, True.intro⟩, step154541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120869 : Forces 14 118 13 [1,6,0,11,12,4,10,0,9,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step120870 : Forces 14 118 13 [1,6,0,11,0,4,10,12,9,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step120871 : Forces 14 118 13 [1,6,0,11,0,4,10,0,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73559 : Forces 14 118 12 [1,6,0,11,0,4,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step120867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120868⟩, True.intro⟩, step120869⟩, True.intro⟩, True.intro⟩, step120870⟩, True.intro⟩, True.intro⟩, step120871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120872 : Forces 14 118 13 [1,6,0,0,11,4,10,0,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154542 : Forces 14 118 14 [1,6,12,0,11,4,10,0,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step154543 : Forces 14 118 14 [1,6,12,13,11,4,10,0,9,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step184071 : Forces 14 118 17 [1,6,12,0,11,4,10,13,9,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184072 : Forces 14 118 17 [1,6,12,16,11,4,10,13,9,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step184073 : Forces 14 118 17 [1,6,12,0,11,4,10,13,9,8,16,3,2] [] Required := by
  refine collision 0 3 10 12 19 ?_
  decide +kernel

theorem step179127 : Forces 14 118 16 [1,6,12,0,11,4,10,13,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step184071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170581 : Forces 14 118 15 [1,6,12,0,11,4,10,13,9,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179127
  decide +kernel

theorem step154544 : Forces 14 118 14 [1,6,12,0,11,4,10,13,9,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170581
  decide +kernel

theorem step154545 : Forces 14 118 14 [1,6,12,0,11,4,10,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step120873 : Forces 14 118 13 [1,6,12,0,11,4,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step154542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154544⟩, True.intro⟩, True.intro⟩, step154545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120874 : Forces 14 118 13 [1,6,0,12,11,4,10,0,9,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step120875 : Forces 14 118 13 [1,6,0,0,11,4,10,12,9,8,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab40f34618830c2),(416,p 0x366ad435691ab40f34518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step120876 : Forces 14 118 13 [1,6,0,0,11,4,10,0,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73560 : Forces 14 118 12 [1,6,0,0,11,4,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step120872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120873⟩, step120874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120875⟩, True.intro⟩, True.intro⟩, step120876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73561 : Forces 14 118 12 [1,6,0,0,0,4,10,11,9,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244f34418820c2)] ?_
  decide +kernel

theorem step73562 : Forces 14 118 12 [1,6,0,0,0,4,10,0,9,8,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38657 : Forces 14 118 11 [1,6,0,0,0,4,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step73557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73558⟩, step73559⟩, step73560⟩, True.intro⟩, True.intro⟩, step73561⟩, True.intro⟩, True.intro⟩, step73562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73563 : Forces 14 118 12 [1,6,0,0,0,4,0,10,9,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73564 : Forces 14 118 12 [1,6,11,0,0,4,0,10,9,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step120877 : Forces 14 118 13 [1,6,0,11,0,4,0,10,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120878 : Forces 14 118 13 [1,6,12,11,0,4,0,10,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step120879 : Forces 14 118 13 [1,6,0,11,12,4,0,10,9,8,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step154546 : Forces 14 118 14 [1,6,0,11,0,4,12,10,9,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154547 : Forces 14 118 14 [1,6,13,11,0,4,12,10,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step154548 : Forces 14 118 14 [1,6,0,11,13,4,12,10,9,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154549 : Forces 14 118 14 [1,6,0,11,0,4,12,10,9,8,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120880 : Forces 14 118 13 [1,6,0,11,0,4,12,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step154546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154547⟩, True.intro⟩, step154548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120881 : Forces 14 118 13 [1,6,0,11,0,4,0,10,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73565 : Forces 14 118 12 [1,6,0,11,0,4,0,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step120877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120878⟩, True.intro⟩, step120879⟩, True.intro⟩, step120880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73566 : Forces 14 118 12 [1,6,0,0,11,4,0,10,9,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step120882 : Forces 14 118 13 [1,6,0,0,0,4,11,10,9,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step120883 : Forces 14 118 13 [1,6,12,0,0,4,11,10,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step120884 : Forces 14 118 13 [1,6,0,12,0,4,11,10,9,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step120885 : Forces 14 118 13 [1,6,0,0,12,4,11,10,9,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step120886 : Forces 14 118 13 [1,6,0,0,0,4,11,10,9,8,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73567 : Forces 14 118 12 [1,6,0,0,0,4,11,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step120882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120883⟩, step120884⟩, step120885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73568 : Forces 14 118 12 [1,6,0,0,0,4,0,10,9,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step38658 : Forces 14 118 11 [1,6,0,0,0,4,0,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step73563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73564⟩, step73565⟩, step73566⟩, True.intro⟩, step73567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38659 : Forces 14 118 11 [1,6,0,0,0,4,0,0,9,8,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step20751 : Forces 14 118 10 [1,6,0,0,0,4,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step38653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38654⟩, step38655⟩, step38656⟩, True.intro⟩, step38657⟩, step38658⟩, True.intro⟩, True.intro⟩, step38659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20752 : Forces 14 118 10 [1,6,0,0,0,4,0,0,0,8,9,3,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
