import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32736 : Forces 14 118 11 [1,3,0,9,0,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step32737 : Forces 14 118 11 [1,3,10,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8b94941544f18a40a51852882942),(322,p 0x6cd5a8a94941344d18a40a51852882942),(968,p 0xd9ab51529282289a2948),(2258,p 0x94a479a294a)] ?_
  decide +kernel

theorem step62022 : Forces 14 118 12 [1,3,0,9,10,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step62023 : Forces 14 118 12 [1,3,11,9,10,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step107487 : Forces 14 118 13 [1,3,0,9,10,11,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107488 : Forces 14 118 13 [1,3,12,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step146977 : Forces 14 118 14 [1,3,0,9,10,11,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146978 : Forces 14 118 14 [1,3,13,9,10,11,12,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step146979 : Forces 14 118 14 [1,3,0,9,10,11,12,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146980 : Forces 14 118 14 [1,3,0,9,10,11,12,6,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107489 : Forces 14 118 13 [1,3,0,9,10,11,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step146977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146979⟩, True.intro⟩, step146980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107490 : Forces 14 118 13 [1,3,0,9,10,11,0,6,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107491 : Forces 14 118 13 [1,3,0,9,10,11,0,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62024 : Forces 14 118 12 [1,3,0,9,10,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107489⟩, True.intro⟩, step107490⟩, True.intro⟩, step107491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107492 : Forces 14 118 13 [1,3,0,9,10,0,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107493 : Forces 14 118 13 [1,3,12,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step146981 : Forces 14 118 14 [1,3,0,9,10,12,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146982 : Forces 14 118 14 [1,3,13,9,10,12,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146983 : Forces 14 118 14 [1,3,0,9,10,12,11,6,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step166703 : Forces 14 118 15 [1,3,0,9,10,12,11,6,0,8,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166704 : Forces 14 118 15 [1,3,14,9,10,12,11,6,0,8,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166705 : Forces 14 118 15 [1,3,0,9,10,12,11,6,14,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step146984 : Forces 14 118 14 [1,3,0,9,10,12,11,6,0,8,13,5,2] [] Required := by
  refine splitGap ?_ step166703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107494 : Forces 14 118 13 [1,3,0,9,10,12,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step146981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146983⟩, True.intro⟩, step146984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146985 : Forces 14 118 14 [1,3,0,9,10,0,11,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146986 : Forces 14 118 14 [1,3,13,9,10,0,11,6,12,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step146987 : Forces 14 118 14 [1,3,0,9,10,13,11,6,12,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146988 : Forces 14 118 14 [1,3,0,9,10,0,11,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107495 : Forces 14 118 13 [1,3,0,9,10,0,11,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step146985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146986⟩, True.intro⟩, True.intro⟩, step146987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107496 : Forces 14 118 13 [1,3,0,9,10,0,11,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62025 : Forces 14 118 12 [1,3,0,9,10,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107493⟩, True.intro⟩, True.intro⟩, step107494⟩, True.intro⟩, True.intro⟩, step107495⟩, True.intro⟩, step107496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62026 : Forces 14 118 12 [1,3,0,9,10,0,0,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step62027 : Forces 14 118 12 [1,3,0,9,10,0,0,6,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32738 : Forces 14 118 11 [1,3,0,9,10,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62023⟩, True.intro⟩, True.intro⟩, step62024⟩, step62025⟩, True.intro⟩, step62026⟩, True.intro⟩, step62027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62028 : Forces 14 118 12 [1,3,0,9,0,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step62029 : Forces 14 118 12 [1,3,11,9,0,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x366ad454a4a0990730f18a40a51852882942),(833,p 0x6cb5a8a94941120e61a2948),(278,p 0x94a4294a)] ?_
  decide +kernel

theorem step107497 : Forces 14 118 13 [1,3,0,9,11,10,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107498 : Forces 14 118 13 [1,3,12,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step146989 : Forces 14 118 14 [1,3,0,9,11,10,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146990 : Forces 14 118 14 [1,3,13,9,11,10,12,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step146991 : Forces 14 118 14 [1,3,0,9,11,10,12,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146992 : Forces 14 118 14 [1,3,0,9,11,10,12,6,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107499 : Forces 14 118 13 [1,3,0,9,11,10,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step146989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146991⟩, True.intro⟩, step146992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107500 : Forces 14 118 13 [1,3,0,9,11,10,0,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step107501 : Forces 14 118 13 [1,3,0,9,11,10,0,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62030 : Forces 14 118 12 [1,3,0,9,11,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107499⟩, True.intro⟩, step107500⟩, True.intro⟩, step107501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107502 : Forces 14 118 13 [1,3,0,9,0,10,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107503 : Forces 14 118 13 [1,3,12,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step107504 : Forces 14 118 13 [1,3,0,9,12,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step146993 : Forces 14 118 14 [1,3,0,9,0,10,11,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146994 : Forces 14 118 14 [1,3,13,9,0,10,11,6,12,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step146995 : Forces 14 118 14 [1,3,0,9,13,10,11,6,12,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146996 : Forces 14 118 14 [1,3,0,9,0,10,11,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107505 : Forces 14 118 13 [1,3,0,9,0,10,11,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step146993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146994⟩, True.intro⟩, step146995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107506 : Forces 14 118 13 [1,3,0,9,0,10,11,6,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62031 : Forces 14 118 12 [1,3,0,9,0,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107503⟩, True.intro⟩, step107504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107505⟩, True.intro⟩, step107506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107507 : Forces 14 118 13 [1,3,0,9,0,10,0,6,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107508 : Forces 14 118 13 [1,3,12,9,0,10,0,6,11,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step107509 : Forces 14 118 13 [1,3,0,9,12,10,0,6,11,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step146997 : Forces 14 118 14 [1,3,0,9,0,10,12,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146998 : Forces 14 118 14 [1,3,13,9,0,10,12,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step146999 : Forces 14 118 14 [1,3,0,9,13,10,12,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step147000 : Forces 14 118 14 [1,3,0,9,0,10,12,6,11,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107510 : Forces 14 118 13 [1,3,0,9,0,10,12,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step146997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146998⟩, True.intro⟩, step146999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107511 : Forces 14 118 13 [1,3,0,9,0,10,0,6,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step62032 : Forces 14 118 12 [1,3,0,9,0,10,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step107507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107508⟩, True.intro⟩, step107509⟩, True.intro⟩, step107510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107512 : Forces 14 118 13 [1,3,0,9,0,10,0,6,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step107513 : Forces 14 118 13 [1,3,12,9,0,10,0,6,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147001 : Forces 14 118 14 [1,3,0,9,12,10,0,6,0,8,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step147002 : Forces 14 118 14 [1,3,13,9,12,10,0,6,0,8,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147003 : Forces 14 118 14 [1,3,0,9,12,10,13,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step147004 : Forces 14 118 14 [1,3,0,9,12,10,0,6,13,8,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step107514 : Forces 14 118 13 [1,3,0,9,12,10,0,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step147001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147003⟩, True.intro⟩, step147004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107515 : Forces 14 118 13 [1,3,0,9,0,10,12,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step107516 : Forces 14 118 13 [1,3,0,9,0,10,0,6,12,8,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step62033 : Forces 14 118 12 [1,3,0,9,0,10,0,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step107512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107513⟩, True.intro⟩, step107514⟩, True.intro⟩, step107515⟩, True.intro⟩, step107516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32739 : Forces 14 118 11 [1,3,0,9,0,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62029⟩, True.intro⟩, step62030⟩, True.intro⟩, step62031⟩, True.intro⟩, step62032⟩, True.intro⟩, step62033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62034 : Forces 14 118 12 [1,3,0,9,0,0,10,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step62035 : Forces 14 118 12 [1,3,11,9,0,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(833,p 0x366ad45ca4a0524e44f18a40a51852882942),(417,p 0x6cd5a8a94940949c89e3148),(417,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step107517 : Forces 14 118 13 [1,3,0,9,11,0,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107518 : Forces 14 118 13 [1,3,12,9,11,0,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step147005 : Forces 14 118 14 [1,3,0,9,11,12,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147006 : Forces 14 118 14 [1,3,13,9,11,12,10,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step166706 : Forces 14 118 15 [1,3,0,9,11,12,10,6,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166707 : Forces 14 118 15 [1,3,14,9,11,12,10,6,13,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step166708 : Forces 14 118 15 [1,3,0,9,11,12,10,6,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step147007 : Forces 14 118 14 [1,3,0,9,11,12,10,6,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step166706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147008 : Forces 14 118 14 [1,3,0,9,11,12,10,6,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107519 : Forces 14 118 13 [1,3,0,9,11,12,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147007⟩, True.intro⟩, step147008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107520 : Forces 14 118 13 [1,3,0,9,11,0,10,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step107521 : Forces 14 118 13 [1,3,0,9,11,0,10,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62036 : Forces 14 118 12 [1,3,0,9,11,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107518⟩, True.intro⟩, True.intro⟩, step107519⟩, True.intro⟩, True.intro⟩, step107520⟩, True.intro⟩, step107521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107522 : Forces 14 118 13 [1,3,0,9,0,11,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107523 : Forces 14 118 13 [1,3,12,9,0,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step107524 : Forces 14 118 13 [1,3,0,9,12,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147009 : Forces 14 118 14 [1,3,0,9,0,11,10,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147010 : Forces 14 118 14 [1,3,13,9,0,11,10,6,12,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step166709 : Forces 14 118 15 [1,3,0,9,13,11,10,6,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166710 : Forces 14 118 15 [1,3,14,9,13,11,10,6,12,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step166711 : Forces 14 118 15 [1,3,0,9,13,11,10,6,12,8,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step147011 : Forces 14 118 14 [1,3,0,9,13,11,10,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step166709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147012 : Forces 14 118 14 [1,3,0,9,0,11,10,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107525 : Forces 14 118 13 [1,3,0,9,0,11,10,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147010⟩, True.intro⟩, step147011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107526 : Forces 14 118 13 [1,3,0,9,0,11,10,6,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step62037 : Forces 14 118 12 [1,3,0,9,0,11,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107523⟩, True.intro⟩, step107524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107525⟩, True.intro⟩, step107526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107527 : Forces 14 118 13 [1,3,0,9,0,0,10,6,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107528 : Forces 14 118 13 [1,3,12,9,0,0,10,6,11,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step147013 : Forces 14 118 14 [1,3,0,9,12,0,10,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147014 : Forces 14 118 14 [1,3,13,9,12,0,10,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step147015 : Forces 14 118 14 [1,3,0,9,12,13,10,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step147016 : Forces 14 118 14 [1,3,0,9,12,0,10,6,11,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step107529 : Forces 14 118 13 [1,3,0,9,12,0,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147014⟩, True.intro⟩, True.intro⟩, step147015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147017 : Forces 14 118 14 [1,3,0,9,0,12,10,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147018 : Forces 14 118 14 [1,3,13,9,0,12,10,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step147019 : Forces 14 118 14 [1,3,0,9,13,12,10,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step147020 : Forces 14 118 14 [1,3,0,9,0,12,10,6,11,8,13,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step107530 : Forces 14 118 13 [1,3,0,9,0,12,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147018⟩, True.intro⟩, step147019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107531 : Forces 14 118 13 [1,3,0,9,0,0,10,6,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step62038 : Forces 14 118 12 [1,3,0,9,0,0,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step107527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107528⟩, True.intro⟩, step107529⟩, step107530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62039 : Forces 14 118 12 [1,3,0,9,0,0,10,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32740 : Forces 14 118 11 [1,3,0,9,0,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62035⟩, True.intro⟩, step62036⟩, step62037⟩, True.intro⟩, True.intro⟩, step62038⟩, True.intro⟩, step62039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62040 : Forces 14 118 12 [1,3,0,9,0,0,0,6,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step62041 : Forces 14 118 12 [1,3,11,9,0,0,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 24 ?_
  decide +kernel

theorem step107532 : Forces 14 118 13 [1,3,0,9,11,0,0,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c8314398834518828c2),(2,p 0xd9ab513447314318824418820c2),(2,p 0xd5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step107533 : Forces 14 118 13 [1,3,12,9,11,0,0,6,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 24 ?_
  decide +kernel

theorem step107534 : Forces 14 118 13 [1,3,0,9,11,12,0,6,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107535 : Forces 14 118 13 [1,3,0,9,11,0,12,6,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107536 : Forces 14 118 13 [1,3,0,9,11,0,0,6,10,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62042 : Forces 14 118 12 [1,3,0,9,11,0,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107533⟩, True.intro⟩, True.intro⟩, step107534⟩, step107535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107537 : Forces 14 118 13 [1,3,0,9,0,11,0,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107538 : Forces 14 118 13 [1,3,12,9,0,11,0,6,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 24 ?_
  decide +kernel

theorem step107539 : Forces 14 118 13 [1,3,0,9,12,11,0,6,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107540 : Forces 14 118 13 [1,3,0,9,0,11,12,6,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107541 : Forces 14 118 13 [1,3,0,9,0,11,0,6,10,8,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62043 : Forces 14 118 12 [1,3,0,9,0,11,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107538⟩, True.intro⟩, step107539⟩, True.intro⟩, step107540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107542 : Forces 14 118 13 [1,3,0,9,0,0,11,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107543 : Forces 14 118 13 [1,3,12,9,0,0,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 24 ?_
  decide +kernel

theorem step147021 : Forces 14 118 14 [1,3,0,9,12,0,11,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step147022 : Forces 14 118 14 [1,3,13,9,12,0,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147023 : Forces 14 118 14 [1,3,0,9,12,13,11,6,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 10 24 ?_
  decide +kernel

theorem step147024 : Forces 14 118 14 [1,3,0,9,12,0,11,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107544 : Forces 14 118 13 [1,3,0,9,12,0,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147022⟩, True.intro⟩, True.intro⟩, step147023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147025 : Forces 14 118 14 [1,3,0,9,0,12,11,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147026 : Forces 14 118 14 [1,3,13,9,0,12,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147027 : Forces 14 118 14 [1,3,0,9,13,12,11,6,10,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147028 : Forces 14 118 14 [1,3,0,9,0,12,11,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107545 : Forces 14 118 13 [1,3,0,9,0,12,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147026⟩, True.intro⟩, step147027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107546 : Forces 14 118 13 [1,3,0,9,0,0,11,6,10,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62044 : Forces 14 118 12 [1,3,0,9,0,0,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107543⟩, True.intro⟩, step107544⟩, step107545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62045 : Forces 14 118 12 [1,3,0,9,0,0,0,6,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32741 : Forces 14 118 11 [1,3,0,9,0,0,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step62040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62041⟩, True.intro⟩, step62042⟩, step62043⟩, step62044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62046 : Forces 14 118 12 [1,3,0,9,0,0,0,6,0,8,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step62047 : Forces 14 118 12 [1,3,11,9,0,0,0,6,0,8,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step107547 : Forces 14 118 13 [1,3,0,9,11,0,0,6,0,8,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step107548 : Forces 14 118 13 [1,3,12,9,11,0,0,6,0,8,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step107549 : Forces 14 118 13 [1,3,0,9,11,12,0,6,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step107550 : Forces 14 118 13 [1,3,0,9,11,0,12,6,0,8,10,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step107551 : Forces 14 118 13 [1,3,0,9,11,0,0,6,12,8,10,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step62048 : Forces 14 118 12 [1,3,0,9,11,0,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step107547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107548⟩, True.intro⟩, True.intro⟩, step107549⟩, step107550⟩, True.intro⟩, step107551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62049 : Forces 14 118 12 [1,3,0,9,0,11,0,6,0,8,10,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step62050 : Forces 14 118 12 [1,3,0,9,0,0,11,6,0,8,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step62051 : Forces 14 118 12 [1,3,0,9,0,0,0,6,11,8,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step32742 : Forces 14 118 11 [1,3,0,9,0,0,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step62046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62047⟩, True.intro⟩, step62048⟩, step62049⟩, step62050⟩, True.intro⟩, step62051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17522 : Forces 14 118 10 [1,3,0,9,0,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32737⟩, True.intro⟩, step32738⟩, step32739⟩, step32740⟩, True.intro⟩, step32741⟩, True.intro⟩, step32742⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
