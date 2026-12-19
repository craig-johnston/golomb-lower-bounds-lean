import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32547 : Forces 14 118 11 [1,3,0,8,0,0,0,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step32548 : Forces 14 118 11 [1,3,10,8,0,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a2a52504d13c62902946),(1,p 0x1ab59525282279a2948)] ?_
  decide +kernel

theorem step61356 : Forces 14 118 12 [1,3,0,8,10,0,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step61357 : Forces 14 118 12 [1,3,11,8,10,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step106086 : Forces 14 118 13 [1,3,0,8,10,11,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106087 : Forces 14 118 13 [1,3,12,8,10,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106088 : Forces 14 118 13 [1,3,0,8,10,11,12,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106089 : Forces 14 118 13 [1,3,0,8,10,11,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step106090 : Forces 14 118 13 [1,3,0,8,10,11,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step61358 : Forces 14 118 12 [1,3,0,8,10,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106088⟩, True.intro⟩, step106089⟩, True.intro⟩, step106090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106091 : Forces 14 118 13 [1,3,0,8,10,0,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106092 : Forces 14 118 13 [1,3,12,8,10,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step145723 : Forces 14 118 14 [1,3,0,8,10,12,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145724 : Forces 14 118 14 [1,3,13,8,10,12,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145725 : Forces 14 118 14 [1,3,0,8,10,12,11,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step145726 : Forces 14 118 14 [1,3,0,8,10,12,11,6,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step106093 : Forces 14 118 13 [1,3,0,8,10,12,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145725⟩, True.intro⟩, step145726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106094 : Forces 14 118 13 [1,3,0,8,10,0,11,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step106095 : Forces 14 118 13 [1,3,0,8,10,0,11,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61359 : Forces 14 118 12 [1,3,0,8,10,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106092⟩, True.intro⟩, True.intro⟩, step106093⟩, True.intro⟩, True.intro⟩, step106094⟩, True.intro⟩, step106095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106096 : Forces 14 118 13 [1,3,0,8,10,0,0,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c8314398834518828c2),(2,p 0xd9ab513447314318824418820c2),(2,p 0xd5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step106097 : Forces 14 118 13 [1,3,12,8,10,0,0,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step106098 : Forces 14 118 13 [1,3,0,8,10,12,0,6,11,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106099 : Forces 14 118 13 [1,3,0,8,10,0,12,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106100 : Forces 14 118 13 [1,3,0,8,10,0,0,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61360 : Forces 14 118 12 [1,3,0,8,10,0,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106097⟩, True.intro⟩, True.intro⟩, step106098⟩, step106099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61361 : Forces 14 118 12 [1,3,0,8,10,0,0,6,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32549 : Forces 14 118 11 [1,3,0,8,10,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61357⟩, True.intro⟩, True.intro⟩, step61358⟩, step61359⟩, True.intro⟩, step61360⟩, True.intro⟩, step61361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61362 : Forces 14 118 12 [1,3,0,8,0,10,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step61363 : Forces 14 118 12 [1,3,11,8,0,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad454a4a0990730d18a40a51852882942),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step106101 : Forces 14 118 13 [1,3,0,8,11,10,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106102 : Forces 14 118 13 [1,3,12,8,11,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step145727 : Forces 14 118 14 [1,3,0,8,11,10,12,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145728 : Forces 14 118 14 [1,3,13,8,11,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step145729 : Forces 14 118 14 [1,3,0,8,11,10,12,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145730 : Forces 14 118 14 [1,3,0,8,11,10,12,6,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106103 : Forces 14 118 13 [1,3,0,8,11,10,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145729⟩, True.intro⟩, step145730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106104 : Forces 14 118 13 [1,3,0,8,11,10,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step106105 : Forces 14 118 13 [1,3,0,8,11,10,0,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61364 : Forces 14 118 12 [1,3,0,8,11,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106103⟩, True.intro⟩, step106104⟩, True.intro⟩, step106105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106106 : Forces 14 118 13 [1,3,0,8,0,10,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106107 : Forces 14 118 13 [1,3,12,8,0,10,11,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a2a5250292712930f18a40a51852882942),(937,p 0x366ad454a4a04a4e3c62902946),(625,p 0x1b2d6a2a525025271a2948)] ?_
  decide +kernel

theorem step145731 : Forces 14 118 14 [1,3,0,8,12,10,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145732 : Forces 14 118 14 [1,3,13,8,12,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145733 : Forces 14 118 14 [1,3,0,8,12,10,11,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step145734 : Forces 14 118 14 [1,3,0,8,12,10,11,6,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106108 : Forces 14 118 13 [1,3,0,8,12,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145733⟩, True.intro⟩, step145734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106109 : Forces 14 118 13 [1,3,0,8,0,10,11,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106110 : Forces 14 118 13 [1,3,0,8,0,10,11,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61365 : Forces 14 118 12 [1,3,0,8,0,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106107⟩, True.intro⟩, step106108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106109⟩, True.intro⟩, step106110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106111 : Forces 14 118 13 [1,3,0,8,0,10,0,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106112 : Forces 14 118 13 [1,3,12,8,0,10,0,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step106113 : Forces 14 118 13 [1,3,0,8,12,10,0,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step145735 : Forces 14 118 14 [1,3,0,8,0,10,12,6,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145736 : Forces 14 118 14 [1,3,13,8,0,10,12,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145737 : Forces 14 118 14 [1,3,0,8,13,10,12,6,11,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145738 : Forces 14 118 14 [1,3,0,8,0,10,12,6,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step106114 : Forces 14 118 13 [1,3,0,8,0,10,12,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step145735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145736⟩, True.intro⟩, step145737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106115 : Forces 14 118 13 [1,3,0,8,0,10,0,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61366 : Forces 14 118 12 [1,3,0,8,0,10,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106112⟩, True.intro⟩, step106113⟩, True.intro⟩, step106114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106116 : Forces 14 118 13 [1,3,0,8,0,10,0,6,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106117 : Forces 14 118 13 [1,3,12,8,0,10,0,6,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step106118 : Forces 14 118 13 [1,3,0,8,12,10,0,6,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step106119 : Forces 14 118 13 [1,3,0,8,0,10,12,6,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106120 : Forces 14 118 13 [1,3,0,8,0,10,0,6,12,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61367 : Forces 14 118 12 [1,3,0,8,0,10,0,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step106116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106117⟩, True.intro⟩, step106118⟩, True.intro⟩, step106119⟩, True.intro⟩, step106120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32550 : Forces 14 118 11 [1,3,0,8,0,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61363⟩, True.intro⟩, step61364⟩, True.intro⟩, step61365⟩, True.intro⟩, step61366⟩, True.intro⟩, step61367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61368 : Forces 14 118 12 [1,3,0,8,0,0,10,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step61369 : Forces 14 118 12 [1,3,11,8,0,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(833,p 0x366ad45ca4a0524e44f18a40a51852882942),(417,p 0x6cd5a8a94940949c89e3148),(417,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step106121 : Forces 14 118 13 [1,3,0,8,11,0,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106122 : Forces 14 118 13 [1,3,12,8,11,0,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145739 : Forces 14 118 14 [1,3,0,8,11,12,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145740 : Forces 14 118 14 [1,3,13,8,11,12,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145741 : Forces 14 118 14 [1,3,0,8,11,12,10,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145742 : Forces 14 118 14 [1,3,0,8,11,12,10,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step106123 : Forces 14 118 13 [1,3,0,8,11,12,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145741⟩, True.intro⟩, step145742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145743 : Forces 14 118 14 [1,3,0,8,11,0,10,6,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145744 : Forces 14 118 14 [1,3,13,8,11,0,10,6,12,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step166588 : Forces 14 118 15 [1,3,0,8,11,13,10,6,12,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166589 : Forces 14 118 15 [1,3,14,8,11,13,10,6,12,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step166590 : Forces 14 118 15 [1,3,0,8,11,13,10,6,12,9,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step145745 : Forces 14 118 14 [1,3,0,8,11,13,10,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step166588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145746 : Forces 14 118 14 [1,3,0,8,11,0,10,6,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106124 : Forces 14 118 13 [1,3,0,8,11,0,10,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step145743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145744⟩, True.intro⟩, True.intro⟩, step145745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106125 : Forces 14 118 13 [1,3,0,8,11,0,10,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61370 : Forces 14 118 12 [1,3,0,8,11,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106122⟩, True.intro⟩, True.intro⟩, step106123⟩, True.intro⟩, True.intro⟩, step106124⟩, True.intro⟩, step106125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106126 : Forces 14 118 13 [1,3,0,8,0,11,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106127 : Forces 14 118 13 [1,3,12,8,0,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145747 : Forces 14 118 14 [1,3,0,8,12,11,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145748 : Forces 14 118 14 [1,3,13,8,12,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step166591 : Forces 14 118 15 [1,3,0,8,12,11,10,6,13,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166592 : Forces 14 118 15 [1,3,14,8,12,11,10,6,13,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step166593 : Forces 14 118 15 [1,3,0,8,12,11,10,6,13,9,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step145749 : Forces 14 118 14 [1,3,0,8,12,11,10,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step166591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145750 : Forces 14 118 14 [1,3,0,8,12,11,10,6,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106128 : Forces 14 118 13 [1,3,0,8,12,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145749⟩, True.intro⟩, step145750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106129 : Forces 14 118 13 [1,3,0,8,0,11,10,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106130 : Forces 14 118 13 [1,3,0,8,0,11,10,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step61371 : Forces 14 118 12 [1,3,0,8,0,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106127⟩, True.intro⟩, step106128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106129⟩, True.intro⟩, step106130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106131 : Forces 14 118 13 [1,3,0,8,0,0,10,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step106132 : Forces 14 118 13 [1,3,12,8,0,0,10,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step106133 : Forces 14 118 13 [1,3,0,8,12,0,10,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step145751 : Forces 14 118 14 [1,3,0,8,0,12,10,6,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145752 : Forces 14 118 14 [1,3,13,8,0,12,10,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step166594 : Forces 14 118 15 [1,3,0,8,13,12,10,6,11,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166595 : Forces 14 118 15 [1,3,14,8,13,12,10,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step166596 : Forces 14 118 15 [1,3,0,8,13,12,10,6,11,9,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step145753 : Forces 14 118 14 [1,3,0,8,13,12,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step166594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145754 : Forces 14 118 14 [1,3,0,8,0,12,10,6,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step106134 : Forces 14 118 13 [1,3,0,8,0,12,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step145751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145752⟩, True.intro⟩, step145753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106135 : Forces 14 118 13 [1,3,0,8,0,0,10,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61372 : Forces 14 118 12 [1,3,0,8,0,0,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106132⟩, True.intro⟩, step106133⟩, step106134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61373 : Forces 14 118 12 [1,3,0,8,0,0,10,6,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32551 : Forces 14 118 11 [1,3,0,8,0,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61369⟩, True.intro⟩, step61370⟩, step61371⟩, True.intro⟩, True.intro⟩, step61372⟩, True.intro⟩, step61373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61374 : Forces 14 118 12 [1,3,0,8,0,0,0,6,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step61375 : Forces 14 118 12 [1,3,11,8,0,0,0,6,10,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step61376 : Forces 14 118 12 [1,3,0,8,11,0,0,6,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step106136 : Forces 14 118 13 [1,3,0,8,0,11,0,6,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106137 : Forces 14 118 13 [1,3,12,8,0,11,0,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106138 : Forces 14 118 13 [1,3,0,8,12,11,0,6,10,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step145755 : Forces 14 118 14 [1,3,0,8,0,11,12,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145756 : Forces 14 118 14 [1,3,13,8,0,11,12,6,10,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step145757 : Forces 14 118 14 [1,3,0,8,13,11,12,6,10,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145758 : Forces 14 118 14 [1,3,0,8,0,11,12,6,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106139 : Forces 14 118 13 [1,3,0,8,0,11,12,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step145755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145756⟩, True.intro⟩, step145757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106140 : Forces 14 118 13 [1,3,0,8,0,11,0,6,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61377 : Forces 14 118 12 [1,3,0,8,0,11,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step106136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106137⟩, True.intro⟩, step106138⟩, True.intro⟩, step106139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106141 : Forces 14 118 13 [1,3,0,8,0,0,11,6,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step106142 : Forces 14 118 13 [1,3,12,8,0,0,11,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step145759 : Forces 14 118 14 [1,3,0,8,12,0,11,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145760 : Forces 14 118 14 [1,3,13,8,12,0,11,6,10,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step145761 : Forces 14 118 14 [1,3,0,8,12,13,11,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step145762 : Forces 14 118 14 [1,3,0,8,12,0,11,6,10,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106143 : Forces 14 118 13 [1,3,0,8,12,0,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step145759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145760⟩, True.intro⟩, True.intro⟩, step145761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145763 : Forces 14 118 14 [1,3,0,8,0,12,11,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145764 : Forces 14 118 14 [1,3,13,8,0,12,11,6,10,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step145765 : Forces 14 118 14 [1,3,0,8,13,12,11,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step145766 : Forces 14 118 14 [1,3,0,8,0,12,11,6,10,9,13,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step106144 : Forces 14 118 13 [1,3,0,8,0,12,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step145763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145764⟩, True.intro⟩, step145765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106145 : Forces 14 118 13 [1,3,0,8,0,0,11,6,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61378 : Forces 14 118 12 [1,3,0,8,0,0,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step106141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106142⟩, True.intro⟩, step106143⟩, step106144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61379 : Forces 14 118 12 [1,3,0,8,0,0,0,6,10,9,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32552 : Forces 14 118 11 [1,3,0,8,0,0,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step61374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61375⟩, True.intro⟩, step61376⟩, step61377⟩, step61378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61380 : Forces 14 118 12 [1,3,0,8,0,0,0,6,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step61381 : Forces 14 118 12 [1,3,11,8,0,0,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step61382 : Forces 14 118 12 [1,3,0,8,11,0,0,6,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step106146 : Forces 14 118 13 [1,3,0,8,0,11,0,6,0,9,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106147 : Forces 14 118 13 [1,3,12,8,0,11,0,6,0,9,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step145767 : Forces 14 118 14 [1,3,0,8,12,11,0,6,0,9,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145768 : Forces 14 118 14 [1,3,13,8,12,11,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step145769 : Forces 14 118 14 [1,3,0,8,12,11,13,6,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step145770 : Forces 14 118 14 [1,3,0,8,12,11,0,6,13,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step106148 : Forces 14 118 13 [1,3,0,8,12,11,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step145767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145769⟩, True.intro⟩, step145770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106149 : Forces 14 118 13 [1,3,0,8,0,11,12,6,0,9,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step106150 : Forces 14 118 13 [1,3,0,8,0,11,0,6,12,9,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61383 : Forces 14 118 12 [1,3,0,8,0,11,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step106146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106147⟩, True.intro⟩, step106148⟩, True.intro⟩, step106149⟩, True.intro⟩, step106150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61384 : Forces 14 118 12 [1,3,0,8,0,0,11,6,0,9,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61385 : Forces 14 118 12 [1,3,0,8,0,0,0,6,11,9,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step32553 : Forces 14 118 11 [1,3,0,8,0,0,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step61380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61381⟩, True.intro⟩, step61382⟩, step61383⟩, step61384⟩, True.intro⟩, step61385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17486 : Forces 14 118 10 [1,3,0,8,0,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32548⟩, True.intro⟩, step32549⟩, step32550⟩, step32551⟩, True.intro⟩, step32552⟩, True.intro⟩, step32553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32554 : Forces 14 118 11 [1,3,0,8,0,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step32555 : Forces 14 118 11 [1,3,10,8,0,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step61386 : Forces 14 118 12 [1,3,0,8,10,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step61387 : Forces 14 118 12 [1,3,11,8,10,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step106151 : Forces 14 118 13 [1,3,0,8,10,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106152 : Forces 14 118 13 [1,3,12,8,10,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step106153 : Forces 14 118 13 [1,3,0,8,10,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106154 : Forces 14 118 13 [1,3,0,8,10,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step106155 : Forces 14 118 13 [1,3,0,8,10,11,0,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step61388 : Forces 14 118 12 [1,3,0,8,10,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106153⟩, True.intro⟩, step106154⟩, step106155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106156 : Forces 14 118 13 [1,3,0,8,10,0,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106157 : Forces 14 118 13 [1,3,12,8,10,0,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145771 : Forces 14 118 14 [1,3,0,8,10,12,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step145772 : Forces 14 118 14 [1,3,13,8,10,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145773 : Forces 14 118 14 [1,3,0,8,10,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step145774 : Forces 14 118 14 [1,3,0,8,10,12,11,6,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step106158 : Forces 14 118 13 [1,3,0,8,10,12,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step145771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145773⟩, step145774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106159 : Forces 14 118 13 [1,3,0,8,10,0,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step145775 : Forces 14 118 14 [1,3,0,8,10,0,11,6,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145776 : Forces 14 118 14 [1,3,13,8,10,0,11,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176693 : Forces 14 118 16 [1,3,0,8,10,13,11,6,0,12,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step176694 : Forces 14 118 16 [1,3,15,8,10,13,11,6,0,12,9,5,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step176695 : Forces 14 118 16 [1,3,0,8,10,13,11,6,15,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step166597 : Forces 14 118 15 [1,3,0,8,10,13,11,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step176693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145777 : Forces 14 118 14 [1,3,0,8,10,13,11,6,0,12,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166597
  decide +kernel

theorem step145778 : Forces 14 118 14 [1,3,0,8,10,0,11,6,13,12,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step106160 : Forces 14 118 13 [1,3,0,8,10,0,11,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step145775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145776⟩, True.intro⟩, True.intro⟩, step145777⟩, True.intro⟩, True.intro⟩, step145778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61389 : Forces 14 118 12 [1,3,0,8,10,0,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106157⟩, True.intro⟩, True.intro⟩, step106158⟩, True.intro⟩, True.intro⟩, step106159⟩, step106160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106161 : Forces 14 118 13 [1,3,0,8,10,0,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step106162 : Forces 14 118 13 [1,3,12,8,10,0,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145779 : Forces 14 118 14 [1,3,0,8,10,12,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step145780 : Forces 14 118 14 [1,3,13,8,10,12,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145781 : Forces 14 118 14 [1,3,0,8,10,12,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step145782 : Forces 14 118 14 [1,3,0,8,10,12,0,6,11,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step106163 : Forces 14 118 13 [1,3,0,8,10,12,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step145779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145781⟩, True.intro⟩, True.intro⟩, step145782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106164 : Forces 14 118 13 [1,3,0,8,10,0,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106165 : Forces 14 118 13 [1,3,0,8,10,0,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step61390 : Forces 14 118 12 [1,3,0,8,10,0,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step106161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106162⟩, True.intro⟩, True.intro⟩, step106163⟩, step106164⟩, True.intro⟩, True.intro⟩, step106165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106166 : Forces 14 118 13 [1,3,0,8,10,0,0,6,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106167 : Forces 14 118 13 [1,3,12,8,10,0,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145783 : Forces 14 118 14 [1,3,0,8,10,12,0,6,0,11,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145784 : Forces 14 118 14 [1,3,13,8,10,12,0,6,0,11,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145785 : Forces 14 118 14 [1,3,0,8,10,12,13,6,0,11,9,5,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step145786 : Forces 14 118 14 [1,3,0,8,10,12,0,6,13,11,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step106168 : Forces 14 118 13 [1,3,0,8,10,12,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step145783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145785⟩, True.intro⟩, step145786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106169 : Forces 14 118 13 [1,3,0,8,10,0,12,6,0,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106170 : Forces 14 118 13 [1,3,0,8,10,0,0,6,12,11,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step61391 : Forces 14 118 12 [1,3,0,8,10,0,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step106166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106167⟩, True.intro⟩, True.intro⟩, step106168⟩, step106169⟩, True.intro⟩, step106170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32556 : Forces 14 118 11 [1,3,0,8,10,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step61386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61387⟩, True.intro⟩, True.intro⟩, step61388⟩, step61389⟩, True.intro⟩, step61390⟩, step61391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61392 : Forces 14 118 12 [1,3,0,8,0,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step61393 : Forces 14 118 12 [1,3,11,8,0,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step106171 : Forces 14 118 13 [1,3,0,8,11,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106172 : Forces 14 118 13 [1,3,12,8,11,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145787 : Forces 14 118 14 [1,3,0,8,11,10,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step145788 : Forces 14 118 14 [1,3,13,8,11,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145789 : Forces 14 118 14 [1,3,0,8,11,10,12,6,13,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step145790 : Forces 14 118 14 [1,3,0,8,11,10,12,6,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step106173 : Forces 14 118 13 [1,3,0,8,11,10,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step145787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145789⟩, step145790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145791 : Forces 14 118 14 [1,3,0,8,11,10,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step145792 : Forces 14 118 14 [1,3,13,8,11,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145793 : Forces 14 118 14 [1,3,0,8,11,10,13,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step145794 : Forces 14 118 14 [1,3,0,8,11,10,0,6,12,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step106174 : Forces 14 118 13 [1,3,0,8,11,10,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step145791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145793⟩, True.intro⟩, True.intro⟩, step145794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106175 : Forces 14 118 13 [1,3,0,8,11,10,0,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step61394 : Forces 14 118 12 [1,3,0,8,11,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106173⟩, True.intro⟩, step106174⟩, step106175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106176 : Forces 14 118 13 [1,3,0,8,0,10,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106177 : Forces 14 118 13 [1,3,12,8,0,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145795 : Forces 14 118 14 [1,3,0,8,12,10,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step145796 : Forces 14 118 14 [1,3,13,8,12,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145797 : Forces 14 118 14 [1,3,0,8,12,10,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step145798 : Forces 14 118 14 [1,3,0,8,12,10,11,6,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step106178 : Forces 14 118 13 [1,3,0,8,12,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step145795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145797⟩, step145798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145799 : Forces 14 118 14 [1,3,0,8,0,10,11,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step145800 : Forces 14 118 14 [1,3,13,8,0,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145801 : Forces 14 118 14 [1,3,0,8,13,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step145802 : Forces 14 118 14 [1,3,0,8,0,10,11,6,12,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step106179 : Forces 14 118 13 [1,3,0,8,0,10,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step145799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145800⟩, True.intro⟩, step145801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106180 : Forces 14 118 13 [1,3,0,8,0,10,11,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step61395 : Forces 14 118 12 [1,3,0,8,0,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106177⟩, True.intro⟩, step106178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106179⟩, step106180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106181 : Forces 14 118 13 [1,3,0,8,0,10,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step106182 : Forces 14 118 13 [1,3,12,8,0,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145803 : Forces 14 118 14 [1,3,0,8,12,10,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step145804 : Forces 14 118 14 [1,3,13,8,12,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145805 : Forces 14 118 14 [1,3,0,8,12,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step145806 : Forces 14 118 14 [1,3,0,8,12,10,0,6,11,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step106183 : Forces 14 118 13 [1,3,0,8,12,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step145803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145805⟩, True.intro⟩, True.intro⟩, step145806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145807 : Forces 14 118 14 [1,3,0,8,0,10,12,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step145808 : Forces 14 118 14 [1,3,13,8,0,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176696 : Forces 14 118 16 [1,3,0,8,13,10,12,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176697 : Forces 14 118 16 [1,3,15,8,13,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step176698 : Forces 14 118 16 [1,3,0,8,13,10,12,6,11,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step166598 : Forces 14 118 15 [1,3,0,8,13,10,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step176696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145809 : Forces 14 118 14 [1,3,0,8,13,10,12,6,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166598
  decide +kernel

theorem step145810 : Forces 14 118 14 [1,3,0,8,0,10,12,6,11,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step106184 : Forces 14 118 13 [1,3,0,8,0,10,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step145807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145808⟩, True.intro⟩, step145809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106185 : Forces 14 118 13 [1,3,0,8,0,10,0,6,11,12,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61396 : Forces 14 118 12 [1,3,0,8,0,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step106181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106182⟩, True.intro⟩, step106183⟩, True.intro⟩, step106184⟩, True.intro⟩, True.intro⟩, step106185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106186 : Forces 14 118 13 [1,3,0,8,0,10,0,6,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106187 : Forces 14 118 13 [1,3,12,8,0,10,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step106188 : Forces 14 118 13 [1,3,0,8,12,10,0,6,0,11,9,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step145811 : Forces 14 118 14 [1,3,0,8,0,10,12,6,0,11,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step145812 : Forces 14 118 14 [1,3,13,8,0,10,12,6,0,11,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176699 : Forces 14 118 16 [1,3,0,8,13,10,12,6,0,11,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step176700 : Forces 14 118 16 [1,3,15,8,13,10,12,6,0,11,9,5,2] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step176701 : Forces 14 118 16 [1,3,0,8,13,10,12,6,15,11,9,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step166599 : Forces 14 118 15 [1,3,0,8,13,10,12,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step176699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145813 : Forces 14 118 14 [1,3,0,8,13,10,12,6,0,11,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166599
  decide +kernel

theorem step145814 : Forces 14 118 14 [1,3,0,8,0,10,12,6,13,11,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step106189 : Forces 14 118 13 [1,3,0,8,0,10,12,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step145811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145812⟩, True.intro⟩, step145813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106190 : Forces 14 118 13 [1,3,0,8,0,10,0,6,12,11,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61397 : Forces 14 118 12 [1,3,0,8,0,10,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step106186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106187⟩, True.intro⟩, step106188⟩, True.intro⟩, step106189⟩, True.intro⟩, step106190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32557 : Forces 14 118 11 [1,3,0,8,0,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step61392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61393⟩, True.intro⟩, step61394⟩, True.intro⟩, step61395⟩, True.intro⟩, step61396⟩, step61397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32558 : Forces 14 118 11 [1,3,0,8,0,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step32559 : Forces 14 118 11 [1,3,0,8,0,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step61398 : Forces 14 118 12 [1,3,0,8,0,0,0,6,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step61399 : Forces 14 118 12 [1,3,11,8,0,0,0,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step61400 : Forces 14 118 12 [1,3,0,8,11,0,0,6,0,10,9,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step106191 : Forces 14 118 13 [1,3,0,8,0,11,0,6,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106192 : Forces 14 118 13 [1,3,12,8,0,11,0,6,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145815 : Forces 14 118 14 [1,3,0,8,12,11,0,6,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145816 : Forces 14 118 14 [1,3,13,8,12,11,0,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145817 : Forces 14 118 14 [1,3,0,8,12,11,13,6,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step145818 : Forces 14 118 14 [1,3,0,8,12,11,0,6,13,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step106193 : Forces 14 118 13 [1,3,0,8,12,11,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step145815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145817⟩, True.intro⟩, step145818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106194 : Forces 14 118 13 [1,3,0,8,0,11,12,6,0,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step106195 : Forces 14 118 13 [1,3,0,8,0,11,0,6,12,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61401 : Forces 14 118 12 [1,3,0,8,0,11,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step106191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106192⟩, True.intro⟩, step106193⟩, True.intro⟩, step106194⟩, True.intro⟩, step106195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106196 : Forces 14 118 13 [1,3,0,8,0,0,11,6,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step106197 : Forces 14 118 13 [1,3,12,8,0,0,11,6,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145819 : Forces 14 118 14 [1,3,0,8,12,0,11,6,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145820 : Forces 14 118 14 [1,3,13,8,12,0,11,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145821 : Forces 14 118 14 [1,3,0,8,12,13,11,6,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step145822 : Forces 14 118 14 [1,3,0,8,12,0,11,6,13,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step106198 : Forces 14 118 13 [1,3,0,8,12,0,11,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step145819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145820⟩, True.intro⟩, True.intro⟩, step145821⟩, True.intro⟩, True.intro⟩, step145822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106199 : Forces 14 118 13 [1,3,0,8,0,12,11,6,0,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step106200 : Forces 14 118 13 [1,3,0,8,0,0,11,6,12,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step61402 : Forces 14 118 12 [1,3,0,8,0,0,11,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step106196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106197⟩, True.intro⟩, step106198⟩, step106199⟩, True.intro⟩, True.intro⟩, step106200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61403 : Forces 14 118 12 [1,3,0,8,0,0,0,6,11,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step32560 : Forces 14 118 11 [1,3,0,8,0,0,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step61398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61399⟩, True.intro⟩, step61400⟩, step61401⟩, step61402⟩, True.intro⟩, step61403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17487 : Forces 14 118 10 [1,3,0,8,0,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32555⟩, True.intro⟩, step32556⟩, step32557⟩, step32558⟩, True.intro⟩, step32559⟩, step32560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17488 : Forces 14 118 10 [1,3,0,0,8,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
