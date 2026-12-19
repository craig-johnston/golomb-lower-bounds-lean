import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31602 : Forces 14 118 11 [1,3,0,6,0,0,0,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step31603 : Forces 14 118 11 [1,3,10,6,0,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a2a52504d13c62902946),(1,p 0x1ab59525282279a2948)] ?_
  decide +kernel

theorem step58146 : Forces 14 118 12 [1,3,0,6,10,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58147 : Forces 14 118 12 [1,3,11,6,10,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step99626 : Forces 14 118 13 [1,3,0,6,10,11,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99627 : Forces 14 118 13 [1,3,12,6,10,11,0,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step140500 : Forces 14 118 14 [1,3,0,6,10,11,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140501 : Forces 14 118 14 [1,3,13,6,10,11,12,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step140502 : Forces 14 118 14 [1,3,0,6,10,11,12,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140503 : Forces 14 118 14 [1,3,0,6,10,11,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99628 : Forces 14 118 13 [1,3,0,6,10,11,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140502⟩, True.intro⟩, step140503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99629 : Forces 14 118 13 [1,3,0,6,10,11,0,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99630 : Forces 14 118 13 [1,3,0,6,10,11,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step58148 : Forces 14 118 12 [1,3,0,6,10,11,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99628⟩, True.intro⟩, step99629⟩, True.intro⟩, step99630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99631 : Forces 14 118 13 [1,3,0,6,10,0,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99632 : Forces 14 118 13 [1,3,12,6,10,0,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step140504 : Forces 14 118 14 [1,3,0,6,10,12,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140505 : Forces 14 118 14 [1,3,13,6,10,12,11,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140506 : Forces 14 118 14 [1,3,0,6,10,12,11,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step140507 : Forces 14 118 14 [1,3,0,6,10,12,11,8,0,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step99633 : Forces 14 118 13 [1,3,0,6,10,12,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140506⟩, True.intro⟩, step140507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140508 : Forces 14 118 14 [1,3,0,6,10,0,11,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140509 : Forces 14 118 14 [1,3,13,6,10,0,11,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step140510 : Forces 14 118 14 [1,3,0,6,10,13,11,8,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step140511 : Forces 14 118 14 [1,3,0,6,10,0,11,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step99634 : Forces 14 118 13 [1,3,0,6,10,0,11,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step140508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140509⟩, True.intro⟩, True.intro⟩, step140510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99635 : Forces 14 118 13 [1,3,0,6,10,0,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58149 : Forces 14 118 12 [1,3,0,6,10,0,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99632⟩, True.intro⟩, True.intro⟩, step99633⟩, True.intro⟩, True.intro⟩, step99634⟩, True.intro⟩, step99635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58150 : Forces 14 118 12 [1,3,0,6,10,0,0,8,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58151 : Forces 14 118 12 [1,3,0,6,10,0,0,8,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31604 : Forces 14 118 11 [1,3,0,6,10,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58147⟩, True.intro⟩, True.intro⟩, step58148⟩, step58149⟩, True.intro⟩, step58150⟩, True.intro⟩, step58151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58152 : Forces 14 118 12 [1,3,0,6,0,10,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step58153 : Forces 14 118 12 [1,3,11,6,0,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step99636 : Forces 14 118 13 [1,3,0,6,11,10,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99637 : Forces 14 118 13 [1,3,12,6,11,10,0,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step140512 : Forces 14 118 14 [1,3,0,6,11,10,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140513 : Forces 14 118 14 [1,3,13,6,11,10,12,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step140514 : Forces 14 118 14 [1,3,0,6,11,10,12,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step140515 : Forces 14 118 14 [1,3,0,6,11,10,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99638 : Forces 14 118 13 [1,3,0,6,11,10,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140514⟩, True.intro⟩, step140515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99639 : Forces 14 118 13 [1,3,0,6,11,10,0,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99640 : Forces 14 118 13 [1,3,0,6,11,10,0,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58154 : Forces 14 118 12 [1,3,0,6,11,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99638⟩, True.intro⟩, step99639⟩, True.intro⟩, step99640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99641 : Forces 14 118 13 [1,3,0,6,0,10,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99642 : Forces 14 118 13 [1,3,12,6,0,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step140516 : Forces 14 118 14 [1,3,0,6,12,10,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140517 : Forces 14 118 14 [1,3,13,6,12,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140518 : Forces 14 118 14 [1,3,0,6,12,10,11,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step140519 : Forces 14 118 14 [1,3,0,6,12,10,11,8,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step99643 : Forces 14 118 13 [1,3,0,6,12,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140518⟩, True.intro⟩, step140519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99644 : Forces 14 118 13 [1,3,0,6,0,10,11,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99645 : Forces 14 118 13 [1,3,0,6,0,10,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58155 : Forces 14 118 12 [1,3,0,6,0,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99642⟩, True.intro⟩, step99643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99644⟩, True.intro⟩, step99645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99646 : Forces 14 118 13 [1,3,0,6,0,10,0,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99647 : Forces 14 118 13 [1,3,12,6,0,10,0,8,11,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5131ce61a3148)] ?_
  decide +kernel

theorem step99648 : Forces 14 118 13 [1,3,0,6,12,10,0,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step99649 : Forces 14 118 13 [1,3,0,6,0,10,12,8,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step99650 : Forces 14 118 13 [1,3,0,6,0,10,0,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58156 : Forces 14 118 12 [1,3,0,6,0,10,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step99646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99647⟩, True.intro⟩, step99648⟩, True.intro⟩, step99649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99651 : Forces 14 118 13 [1,3,0,6,0,10,0,8,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99652 : Forces 14 118 13 [1,3,12,6,0,10,0,8,0,9,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99653 : Forces 14 118 13 [1,3,0,6,12,10,0,8,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step99654 : Forces 14 118 13 [1,3,0,6,0,10,12,8,0,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step99655 : Forces 14 118 13 [1,3,0,6,0,10,0,8,12,9,11,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58157 : Forces 14 118 12 [1,3,0,6,0,10,0,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step99651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99652⟩, True.intro⟩, step99653⟩, True.intro⟩, step99654⟩, True.intro⟩, step99655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31605 : Forces 14 118 11 [1,3,0,6,0,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58153⟩, True.intro⟩, step58154⟩, True.intro⟩, step58155⟩, True.intro⟩, step58156⟩, True.intro⟩, step58157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58158 : Forces 14 118 12 [1,3,0,6,0,0,10,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58159 : Forces 14 118 12 [1,3,11,6,0,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step99656 : Forces 14 118 13 [1,3,0,6,11,0,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99657 : Forces 14 118 13 [1,3,12,6,11,0,10,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step140520 : Forces 14 118 14 [1,3,0,6,11,12,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140521 : Forces 14 118 14 [1,3,13,6,11,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step140522 : Forces 14 118 14 [1,3,0,6,11,12,10,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step140523 : Forces 14 118 14 [1,3,0,6,11,12,10,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step99658 : Forces 14 118 13 [1,3,0,6,11,12,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140522⟩, True.intro⟩, step140523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140524 : Forces 14 118 14 [1,3,0,6,11,0,10,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140525 : Forces 14 118 14 [1,3,13,6,11,0,10,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step140526 : Forces 14 118 14 [1,3,0,6,11,13,10,8,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140527 : Forces 14 118 14 [1,3,0,6,11,0,10,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step99659 : Forces 14 118 13 [1,3,0,6,11,0,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step140524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140525⟩, True.intro⟩, True.intro⟩, step140526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99660 : Forces 14 118 13 [1,3,0,6,11,0,10,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58160 : Forces 14 118 12 [1,3,0,6,11,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99657⟩, True.intro⟩, True.intro⟩, step99658⟩, True.intro⟩, True.intro⟩, step99659⟩, True.intro⟩, step99660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99661 : Forces 14 118 13 [1,3,0,6,0,11,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99662 : Forces 14 118 13 [1,3,12,6,0,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99663 : Forces 14 118 13 [1,3,0,6,12,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step99664 : Forces 14 118 13 [1,3,0,6,0,11,10,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99665 : Forces 14 118 13 [1,3,0,6,0,11,10,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step58161 : Forces 14 118 12 [1,3,0,6,0,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99662⟩, True.intro⟩, step99663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99664⟩, True.intro⟩, step99665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99666 : Forces 14 118 13 [1,3,0,6,0,0,10,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99667 : Forces 14 118 13 [1,3,12,6,0,0,10,8,11,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99668 : Forces 14 118 13 [1,3,0,6,12,0,10,8,11,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140528 : Forces 14 118 14 [1,3,0,6,0,12,10,8,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140529 : Forces 14 118 14 [1,3,13,6,0,12,10,8,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step140530 : Forces 14 118 14 [1,3,0,6,13,12,10,8,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140531 : Forces 14 118 14 [1,3,0,6,0,12,10,8,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step99669 : Forces 14 118 13 [1,3,0,6,0,12,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step140528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140529⟩, True.intro⟩, step140530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99670 : Forces 14 118 13 [1,3,0,6,0,0,10,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58162 : Forces 14 118 12 [1,3,0,6,0,0,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step99666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99667⟩, True.intro⟩, step99668⟩, step99669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58163 : Forces 14 118 12 [1,3,0,6,0,0,10,8,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31606 : Forces 14 118 11 [1,3,0,6,0,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58159⟩, True.intro⟩, step58160⟩, step58161⟩, True.intro⟩, True.intro⟩, step58162⟩, True.intro⟩, step58163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58164 : Forces 14 118 12 [1,3,0,6,0,0,0,8,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step58165 : Forces 14 118 12 [1,3,11,6,0,0,0,8,10,9,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x316b226962948)] ?_
  decide +kernel

theorem step58166 : Forces 14 118 12 [1,3,0,6,11,0,0,8,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step99671 : Forces 14 118 13 [1,3,0,6,0,11,0,8,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99672 : Forces 14 118 13 [1,3,12,6,0,11,0,8,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99673 : Forces 14 118 13 [1,3,0,6,12,11,0,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140532 : Forces 14 118 14 [1,3,0,6,0,11,12,8,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140533 : Forces 14 118 14 [1,3,13,6,0,11,12,8,10,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step140534 : Forces 14 118 14 [1,3,0,6,13,11,12,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step140535 : Forces 14 118 14 [1,3,0,6,0,11,12,8,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99674 : Forces 14 118 13 [1,3,0,6,0,11,12,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step140532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140533⟩, True.intro⟩, step140534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99675 : Forces 14 118 13 [1,3,0,6,0,11,0,8,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58167 : Forces 14 118 12 [1,3,0,6,0,11,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step99671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99672⟩, True.intro⟩, step99673⟩, True.intro⟩, step99674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58168 : Forces 14 118 12 [1,3,0,6,0,0,11,8,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58169 : Forces 14 118 12 [1,3,0,6,0,0,0,8,10,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31607 : Forces 14 118 11 [1,3,0,6,0,0,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step58164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58165⟩, True.intro⟩, step58166⟩, step58167⟩, step58168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58170 : Forces 14 118 12 [1,3,0,6,0,0,0,8,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step58171 : Forces 14 118 12 [1,3,11,6,0,0,0,8,0,9,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step58172 : Forces 14 118 12 [1,3,0,6,11,0,0,8,0,9,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step99676 : Forces 14 118 13 [1,3,0,6,0,11,0,8,0,9,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99677 : Forces 14 118 13 [1,3,12,6,0,11,0,8,0,9,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140536 : Forces 14 118 14 [1,3,0,6,12,11,0,8,0,9,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step140537 : Forces 14 118 14 [1,3,13,6,12,11,0,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140538 : Forces 14 118 14 [1,3,0,6,12,11,13,8,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step140539 : Forces 14 118 14 [1,3,0,6,12,11,0,8,13,9,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step99678 : Forces 14 118 13 [1,3,0,6,12,11,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step140536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140538⟩, True.intro⟩, step140539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99679 : Forces 14 118 13 [1,3,0,6,0,11,12,8,0,9,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step99680 : Forces 14 118 13 [1,3,0,6,0,11,0,8,12,9,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step58173 : Forces 14 118 12 [1,3,0,6,0,11,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step99676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99677⟩, True.intro⟩, step99678⟩, True.intro⟩, step99679⟩, True.intro⟩, step99680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58174 : Forces 14 118 12 [1,3,0,6,0,0,11,8,0,9,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step58175 : Forces 14 118 12 [1,3,0,6,0,0,0,8,11,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31608 : Forces 14 118 11 [1,3,0,6,0,0,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step58170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58171⟩, True.intro⟩, step58172⟩, step58173⟩, step58174⟩, True.intro⟩, step58175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17286 : Forces 14 118 10 [1,3,0,6,0,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31603⟩, True.intro⟩, step31604⟩, step31605⟩, step31606⟩, True.intro⟩, step31607⟩, True.intro⟩, step31608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31609 : Forces 14 118 11 [1,3,0,6,0,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step31610 : Forces 14 118 11 [1,3,10,6,0,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step31611 : Forces 14 118 11 [1,3,0,6,10,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step58176 : Forces 14 118 12 [1,3,0,6,0,10,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step58177 : Forces 14 118 12 [1,3,11,6,0,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99681 : Forces 14 118 13 [1,3,0,6,11,10,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99682 : Forces 14 118 13 [1,3,12,6,11,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140540 : Forces 14 118 14 [1,3,0,6,11,10,12,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140541 : Forces 14 118 14 [1,3,13,6,11,10,12,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140542 : Forces 14 118 14 [1,3,0,6,11,10,12,8,13,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140543 : Forces 14 118 14 [1,3,0,6,11,10,12,8,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step99683 : Forces 14 118 13 [1,3,0,6,11,10,12,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step140540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140542⟩, step140543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140544 : Forces 14 118 14 [1,3,0,6,11,10,0,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140545 : Forces 14 118 14 [1,3,13,6,11,10,0,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140546 : Forces 14 118 14 [1,3,0,6,11,10,13,8,12,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step140547 : Forces 14 118 14 [1,3,0,6,11,10,0,8,12,13,9,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step99684 : Forces 14 118 13 [1,3,0,6,11,10,0,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140546⟩, True.intro⟩, True.intro⟩, step140547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99685 : Forces 14 118 13 [1,3,0,6,11,10,0,8,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step58178 : Forces 14 118 12 [1,3,0,6,11,10,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99683⟩, True.intro⟩, step99684⟩, step99685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99686 : Forces 14 118 13 [1,3,0,6,0,10,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99687 : Forces 14 118 13 [1,3,12,6,0,10,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140548 : Forces 14 118 14 [1,3,0,6,12,10,11,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140549 : Forces 14 118 14 [1,3,13,6,12,10,11,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140550 : Forces 14 118 14 [1,3,0,6,12,10,11,8,13,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140551 : Forces 14 118 14 [1,3,0,6,12,10,11,8,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step99688 : Forces 14 118 13 [1,3,0,6,12,10,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step140548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140550⟩, step140551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140552 : Forces 14 118 14 [1,3,0,6,0,10,11,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140553 : Forces 14 118 14 [1,3,13,6,0,10,11,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140554 : Forces 14 118 14 [1,3,0,6,13,10,11,8,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step140555 : Forces 14 118 14 [1,3,0,6,0,10,11,8,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step99689 : Forces 14 118 13 [1,3,0,6,0,10,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140553⟩, True.intro⟩, step140554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99690 : Forces 14 118 13 [1,3,0,6,0,10,11,8,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step58179 : Forces 14 118 12 [1,3,0,6,0,10,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99687⟩, True.intro⟩, step99688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99689⟩, step99690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99691 : Forces 14 118 13 [1,3,0,6,0,10,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99692 : Forces 14 118 13 [1,3,12,6,0,10,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140556 : Forces 14 118 14 [1,3,0,6,12,10,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140557 : Forces 14 118 14 [1,3,13,6,12,10,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175844 : Forces 14 118 16 [1,3,0,6,12,10,13,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175845 : Forces 14 118 16 [1,3,15,6,12,10,13,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175846 : Forces 14 118 16 [1,3,0,6,12,10,13,8,11,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step165246 : Forces 14 118 15 [1,3,0,6,12,10,13,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step175844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140558 : Forces 14 118 14 [1,3,0,6,12,10,13,8,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165246
  decide +kernel

theorem step140559 : Forces 14 118 14 [1,3,0,6,12,10,0,8,11,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step99693 : Forces 14 118 13 [1,3,0,6,12,10,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step140556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140558⟩, True.intro⟩, True.intro⟩, step140559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140560 : Forces 14 118 14 [1,3,0,6,0,10,12,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140561 : Forces 14 118 14 [1,3,13,6,0,10,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140562 : Forces 14 118 14 [1,3,0,6,13,10,12,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140563 : Forces 14 118 14 [1,3,0,6,0,10,12,8,11,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step99694 : Forces 14 118 13 [1,3,0,6,0,10,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step140560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140561⟩, True.intro⟩, step140562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99695 : Forces 14 118 13 [1,3,0,6,0,10,0,8,11,12,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58180 : Forces 14 118 12 [1,3,0,6,0,10,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step99691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99692⟩, True.intro⟩, step99693⟩, True.intro⟩, step99694⟩, True.intro⟩, True.intro⟩, step99695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99696 : Forces 14 118 13 [1,3,0,6,0,10,0,8,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99697 : Forces 14 118 13 [1,3,12,6,0,10,0,8,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140564 : Forces 14 118 14 [1,3,0,6,12,10,0,8,0,11,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step140565 : Forces 14 118 14 [1,3,13,6,12,10,0,8,0,11,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175847 : Forces 14 118 16 [1,3,0,6,12,10,13,8,0,11,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step175848 : Forces 14 118 16 [1,3,15,6,12,10,13,8,0,11,9,5,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step175849 : Forces 14 118 16 [1,3,0,6,12,10,13,8,15,11,9,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step165247 : Forces 14 118 15 [1,3,0,6,12,10,13,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step175847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140566 : Forces 14 118 14 [1,3,0,6,12,10,13,8,0,11,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165247
  decide +kernel

theorem step175850 : Forces 14 118 16 [1,3,0,6,12,10,0,8,13,11,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step175851 : Forces 14 118 16 [1,3,15,6,12,10,0,8,13,11,9,5,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step175852 : Forces 14 118 16 [1,3,0,6,12,10,15,8,13,11,9,5,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step165248 : Forces 14 118 15 [1,3,0,6,12,10,0,8,13,11,9,5,2] [] Required := by
  refine splitGap ?_ step175850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140567 : Forces 14 118 14 [1,3,0,6,12,10,0,8,13,11,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165248
  decide +kernel

theorem step99698 : Forces 14 118 13 [1,3,0,6,12,10,0,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step140564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140566⟩, True.intro⟩, step140567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99699 : Forces 14 118 13 [1,3,0,6,0,10,12,8,0,11,9,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step99700 : Forces 14 118 13 [1,3,0,6,0,10,0,8,12,11,9,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58181 : Forces 14 118 12 [1,3,0,6,0,10,0,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step99696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99697⟩, True.intro⟩, step99698⟩, True.intro⟩, step99699⟩, True.intro⟩, step99700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31612 : Forces 14 118 11 [1,3,0,6,0,10,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step58176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58177⟩, True.intro⟩, step58178⟩, True.intro⟩, step58179⟩, True.intro⟩, step58180⟩, step58181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58182 : Forces 14 118 12 [1,3,0,6,0,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58183 : Forces 14 118 12 [1,3,11,6,0,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99701 : Forces 14 118 13 [1,3,0,6,11,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99702 : Forces 14 118 13 [1,3,12,6,11,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140568 : Forces 14 118 14 [1,3,0,6,11,12,10,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140569 : Forces 14 118 14 [1,3,13,6,11,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175853 : Forces 14 118 16 [1,3,0,6,11,12,10,8,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175854 : Forces 14 118 16 [1,3,15,6,11,12,10,8,13,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step175855 : Forces 14 118 16 [1,3,0,6,11,12,10,8,13,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step165249 : Forces 14 118 15 [1,3,0,6,11,12,10,8,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step175853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140570 : Forces 14 118 14 [1,3,0,6,11,12,10,8,13,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165249
  decide +kernel

theorem step140571 : Forces 14 118 14 [1,3,0,6,11,12,10,8,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step99703 : Forces 14 118 13 [1,3,0,6,11,12,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step140568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140570⟩, step140571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140572 : Forces 14 118 14 [1,3,0,6,11,0,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140573 : Forces 14 118 14 [1,3,13,6,11,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140574 : Forces 14 118 14 [1,3,0,6,11,13,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140575 : Forces 14 118 14 [1,3,0,6,11,0,10,8,12,13,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99704 : Forces 14 118 13 [1,3,0,6,11,0,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140573⟩, True.intro⟩, True.intro⟩, step140574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140576 : Forces 14 118 14 [1,3,0,6,11,0,10,8,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140577 : Forces 14 118 14 [1,3,13,6,11,0,10,8,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175856 : Forces 14 118 16 [1,3,0,6,11,13,10,8,0,12,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step175857 : Forces 14 118 16 [1,3,15,6,11,13,10,8,0,12,9,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step175858 : Forces 14 118 16 [1,3,0,6,11,13,10,8,15,12,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165250 : Forces 14 118 15 [1,3,0,6,11,13,10,8,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step175856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140578 : Forces 14 118 14 [1,3,0,6,11,13,10,8,0,12,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165250
  decide +kernel

theorem step140579 : Forces 14 118 14 [1,3,0,6,11,0,10,8,13,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step99705 : Forces 14 118 13 [1,3,0,6,11,0,10,8,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step140576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140577⟩, True.intro⟩, True.intro⟩, step140578⟩, True.intro⟩, True.intro⟩, step140579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58184 : Forces 14 118 12 [1,3,0,6,11,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99702⟩, True.intro⟩, True.intro⟩, step99703⟩, True.intro⟩, True.intro⟩, step99704⟩, step99705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99706 : Forces 14 118 13 [1,3,0,6,0,11,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99707 : Forces 14 118 13 [1,3,12,6,0,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99708 : Forces 14 118 13 [1,3,0,6,12,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140580 : Forces 14 118 14 [1,3,0,6,0,11,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140581 : Forces 14 118 14 [1,3,13,6,0,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140582 : Forces 14 118 14 [1,3,0,6,13,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140583 : Forces 14 118 14 [1,3,0,6,0,11,10,8,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step99709 : Forces 14 118 13 [1,3,0,6,0,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140581⟩, True.intro⟩, step140582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99710 : Forces 14 118 13 [1,3,0,6,0,11,10,8,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step58185 : Forces 14 118 12 [1,3,0,6,0,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99707⟩, True.intro⟩, step99708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99709⟩, step99710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99711 : Forces 14 118 13 [1,3,0,6,0,0,10,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99712 : Forces 14 118 13 [1,3,12,6,0,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99713 : Forces 14 118 13 [1,3,0,6,12,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140584 : Forces 14 118 14 [1,3,0,6,0,12,10,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140585 : Forces 14 118 14 [1,3,13,6,0,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140586 : Forces 14 118 14 [1,3,0,6,13,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140587 : Forces 14 118 14 [1,3,0,6,0,12,10,8,11,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step99714 : Forces 14 118 13 [1,3,0,6,0,12,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step140584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140585⟩, True.intro⟩, step140586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99715 : Forces 14 118 13 [1,3,0,6,0,0,10,8,11,12,9,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step58186 : Forces 14 118 12 [1,3,0,6,0,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step99711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99712⟩, True.intro⟩, step99713⟩, step99714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99716 : Forces 14 118 13 [1,3,0,6,0,0,10,8,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step99717 : Forces 14 118 13 [1,3,12,6,0,0,10,8,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99718 : Forces 14 118 13 [1,3,0,6,12,0,10,8,0,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140588 : Forces 14 118 14 [1,3,0,6,0,12,10,8,0,11,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step140589 : Forces 14 118 14 [1,3,13,6,0,12,10,8,0,11,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140590 : Forces 14 118 14 [1,3,0,6,13,12,10,8,0,11,9,5,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step140591 : Forces 14 118 14 [1,3,0,6,0,12,10,8,13,11,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step99719 : Forces 14 118 13 [1,3,0,6,0,12,10,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step140588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140589⟩, True.intro⟩, step140590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99720 : Forces 14 118 13 [1,3,0,6,0,0,10,8,12,11,9,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58187 : Forces 14 118 12 [1,3,0,6,0,0,10,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step99716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99717⟩, True.intro⟩, step99718⟩, step99719⟩, True.intro⟩, True.intro⟩, step99720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31613 : Forces 14 118 11 [1,3,0,6,0,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step58182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58183⟩, True.intro⟩, step58184⟩, step58185⟩, True.intro⟩, True.intro⟩, step58186⟩, step58187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58188 : Forces 14 118 12 [1,3,0,6,0,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step58189 : Forces 14 118 12 [1,3,11,6,0,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99721 : Forces 14 118 13 [1,3,0,6,11,0,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step99722 : Forces 14 118 13 [1,3,12,6,11,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140592 : Forces 14 118 14 [1,3,0,6,11,12,0,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140593 : Forces 14 118 14 [1,3,13,6,11,12,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175859 : Forces 14 118 16 [1,3,0,6,11,12,13,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175860 : Forces 14 118 16 [1,3,15,6,11,12,13,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step175861 : Forces 14 118 16 [1,3,0,6,11,12,13,8,10,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step165251 : Forces 14 118 15 [1,3,0,6,11,12,13,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step175859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140594 : Forces 14 118 14 [1,3,0,6,11,12,13,8,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165251
  decide +kernel

theorem step140595 : Forces 14 118 14 [1,3,0,6,11,12,0,8,10,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step99723 : Forces 14 118 13 [1,3,0,6,11,12,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140594⟩, True.intro⟩, True.intro⟩, step140595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140596 : Forces 14 118 14 [1,3,0,6,11,0,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140597 : Forces 14 118 14 [1,3,13,6,11,0,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140598 : Forces 14 118 14 [1,3,0,6,11,13,12,8,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140599 : Forces 14 118 14 [1,3,0,6,11,0,12,8,10,13,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99724 : Forces 14 118 13 [1,3,0,6,11,0,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140597⟩, True.intro⟩, True.intro⟩, step140598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99725 : Forces 14 118 13 [1,3,0,6,11,0,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step58190 : Forces 14 118 12 [1,3,0,6,11,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99722⟩, True.intro⟩, True.intro⟩, step99723⟩, step99724⟩, True.intro⟩, True.intro⟩, step99725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99726 : Forces 14 118 13 [1,3,0,6,0,11,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99727 : Forces 14 118 13 [1,3,12,6,0,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99728 : Forces 14 118 13 [1,3,0,6,12,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140600 : Forces 14 118 14 [1,3,0,6,0,11,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140601 : Forces 14 118 14 [1,3,13,6,0,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140602 : Forces 14 118 14 [1,3,0,6,13,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140603 : Forces 14 118 14 [1,3,0,6,0,11,12,8,10,13,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step99729 : Forces 14 118 13 [1,3,0,6,0,11,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140601⟩, True.intro⟩, step140602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99730 : Forces 14 118 13 [1,3,0,6,0,11,0,8,10,12,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58191 : Forces 14 118 12 [1,3,0,6,0,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99727⟩, True.intro⟩, step99728⟩, True.intro⟩, step99729⟩, True.intro⟩, True.intro⟩, step99730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99731 : Forces 14 118 13 [1,3,0,6,0,0,11,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99732 : Forces 14 118 13 [1,3,12,6,0,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99733 : Forces 14 118 13 [1,3,0,6,12,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140604 : Forces 14 118 14 [1,3,0,6,0,12,11,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140605 : Forces 14 118 14 [1,3,13,6,0,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140606 : Forces 14 118 14 [1,3,0,6,13,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step140607 : Forces 14 118 14 [1,3,0,6,0,12,11,8,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step99734 : Forces 14 118 13 [1,3,0,6,0,12,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140605⟩, True.intro⟩, step140606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99735 : Forces 14 118 13 [1,3,0,6,0,0,11,8,10,12,9,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step58192 : Forces 14 118 12 [1,3,0,6,0,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99732⟩, True.intro⟩, step99733⟩, step99734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58193 : Forces 14 118 12 [1,3,0,6,0,0,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step31614 : Forces 14 118 11 [1,3,0,6,0,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step58188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58189⟩, True.intro⟩, step58190⟩, step58191⟩, step58192⟩, True.intro⟩, True.intro⟩, step58193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58194 : Forces 14 118 12 [1,3,0,6,0,0,0,8,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step58195 : Forces 14 118 12 [1,3,11,6,0,0,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99736 : Forces 14 118 13 [1,3,0,6,11,0,0,8,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step99737 : Forces 14 118 13 [1,3,12,6,11,0,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140608 : Forces 14 118 14 [1,3,0,6,11,12,0,8,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step140609 : Forces 14 118 14 [1,3,13,6,11,12,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175862 : Forces 14 118 16 [1,3,0,6,11,12,13,8,0,10,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step175863 : Forces 14 118 16 [1,3,15,6,11,12,13,8,0,10,9,5,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step175864 : Forces 14 118 16 [1,3,0,6,11,12,13,8,15,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165252 : Forces 14 118 15 [1,3,0,6,11,12,13,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step175862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140610 : Forces 14 118 14 [1,3,0,6,11,12,13,8,0,10,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165252
  decide +kernel

theorem step140611 : Forces 14 118 14 [1,3,0,6,11,12,0,8,13,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step99738 : Forces 14 118 13 [1,3,0,6,11,12,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step140608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140610⟩, True.intro⟩, step140611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140612 : Forces 14 118 14 [1,3,0,6,11,0,12,8,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140613 : Forces 14 118 14 [1,3,13,6,11,0,12,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140614 : Forces 14 118 14 [1,3,0,6,11,13,12,8,0,10,9,5,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step140615 : Forces 14 118 14 [1,3,0,6,11,0,12,8,13,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step99739 : Forces 14 118 13 [1,3,0,6,11,0,12,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step140612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140613⟩, True.intro⟩, True.intro⟩, step140614⟩, True.intro⟩, True.intro⟩, step140615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99740 : Forces 14 118 13 [1,3,0,6,11,0,0,8,12,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step58196 : Forces 14 118 12 [1,3,0,6,11,0,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step99736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99737⟩, True.intro⟩, True.intro⟩, step99738⟩, step99739⟩, True.intro⟩, step99740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99741 : Forces 14 118 13 [1,3,0,6,0,11,0,8,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99742 : Forces 14 118 13 [1,3,12,6,0,11,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140616 : Forces 14 118 14 [1,3,0,6,12,11,0,8,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step140617 : Forces 14 118 14 [1,3,13,6,12,11,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140618 : Forces 14 118 14 [1,3,0,6,12,11,13,8,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step140619 : Forces 14 118 14 [1,3,0,6,12,11,0,8,13,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step99743 : Forces 14 118 13 [1,3,0,6,12,11,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step140616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140618⟩, True.intro⟩, step140619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99744 : Forces 14 118 13 [1,3,0,6,0,11,12,8,0,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step99745 : Forces 14 118 13 [1,3,0,6,0,11,0,8,12,10,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58197 : Forces 14 118 12 [1,3,0,6,0,11,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step99741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99742⟩, True.intro⟩, step99743⟩, True.intro⟩, step99744⟩, True.intro⟩, step99745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58198 : Forces 14 118 12 [1,3,0,6,0,0,11,8,0,10,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step58199 : Forces 14 118 12 [1,3,0,6,0,0,0,8,11,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31615 : Forces 14 118 11 [1,3,0,6,0,0,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step58194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58195⟩, True.intro⟩, step58196⟩, step58197⟩, step58198⟩, True.intro⟩, step58199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17287 : Forces 14 118 10 [1,3,0,6,0,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step31609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31610⟩, True.intro⟩, step31611⟩, step31612⟩, step31613⟩, True.intro⟩, step31614⟩, step31615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
