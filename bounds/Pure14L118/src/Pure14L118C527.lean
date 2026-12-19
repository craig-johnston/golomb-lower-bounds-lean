import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33065 : Forces 14 118 11 [1,3,0,8,0,9,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step33066 : Forces 14 118 11 [1,3,10,8,0,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5154d11ce61a2948),(1,p 0x1344739c294a)] ?_
  decide +kernel

theorem step63084 : Forces 14 118 12 [1,3,0,8,10,9,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step63085 : Forces 14 118 12 [1,3,11,8,10,9,0,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step109578 : Forces 14 118 13 [1,3,0,8,10,9,11,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step109579 : Forces 14 118 13 [1,3,12,8,10,9,11,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step148523 : Forces 14 118 14 [1,3,0,8,10,9,11,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148524 : Forces 14 118 14 [1,3,13,8,10,9,11,12,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step148525 : Forces 14 118 14 [1,3,0,8,10,9,11,12,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148526 : Forces 14 118 14 [1,3,0,8,10,9,11,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109580 : Forces 14 118 13 [1,3,0,8,10,9,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148525⟩, True.intro⟩, step148526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109581 : Forces 14 118 13 [1,3,0,8,10,9,11,0,12,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step109582 : Forces 14 118 13 [1,3,0,8,10,9,11,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63086 : Forces 14 118 12 [1,3,0,8,10,9,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109580⟩, step109581⟩, True.intro⟩, step109582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109583 : Forces 14 118 13 [1,3,0,8,10,9,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109584 : Forces 14 118 13 [1,3,12,8,10,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148527 : Forces 14 118 14 [1,3,0,8,10,9,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148528 : Forces 14 118 14 [1,3,13,8,10,9,12,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step148529 : Forces 14 118 14 [1,3,0,8,10,9,12,11,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148530 : Forces 14 118 14 [1,3,0,8,10,9,12,11,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step109585 : Forces 14 118 13 [1,3,0,8,10,9,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148529⟩, True.intro⟩, step148530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109586 : Forces 14 118 13 [1,3,0,8,10,9,0,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step109587 : Forces 14 118 13 [1,3,0,8,10,9,0,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63087 : Forces 14 118 12 [1,3,0,8,10,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109585⟩, True.intro⟩, step109586⟩, True.intro⟩, step109587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63088 : Forces 14 118 12 [1,3,0,8,10,9,0,0,11,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step63089 : Forces 14 118 12 [1,3,0,8,10,9,0,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step33067 : Forces 14 118 11 [1,3,0,8,10,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63086⟩, step63087⟩, step63088⟩, True.intro⟩, step63089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63090 : Forces 14 118 12 [1,3,0,8,0,9,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step63091 : Forces 14 118 12 [1,3,11,8,0,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step63092 : Forces 14 118 12 [1,3,0,8,11,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step109588 : Forces 14 118 13 [1,3,0,8,0,9,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step148531 : Forces 14 118 14 [1,3,12,8,0,9,10,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step148532 : Forces 14 118 14 [1,3,12,8,13,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148533 : Forces 14 118 14 [1,3,12,8,0,9,10,11,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148534 : Forces 14 118 14 [1,3,12,8,0,9,10,11,0,6,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step109589 : Forces 14 118 13 [1,3,12,8,0,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148533⟩, True.intro⟩, step148534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109590 : Forces 14 118 13 [1,3,0,8,12,9,10,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148535 : Forces 14 118 14 [1,3,0,8,0,9,10,11,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148536 : Forces 14 118 14 [1,3,13,8,0,9,10,11,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step148537 : Forces 14 118 14 [1,3,0,8,13,9,10,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148538 : Forces 14 118 14 [1,3,0,8,0,9,10,11,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109591 : Forces 14 118 13 [1,3,0,8,0,9,10,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148536⟩, True.intro⟩, step148537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109592 : Forces 14 118 13 [1,3,0,8,0,9,10,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63093 : Forces 14 118 12 [1,3,0,8,0,9,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109589⟩, True.intro⟩, step109590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109591⟩, True.intro⟩, step109592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109593 : Forces 14 118 13 [1,3,0,8,0,9,10,0,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step148539 : Forces 14 118 14 [1,3,12,8,0,9,10,0,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step148540 : Forces 14 118 14 [1,3,12,8,13,9,10,0,11,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step148541 : Forces 14 118 14 [1,3,12,8,0,9,10,13,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 9 24 ?_
  decide +kernel

theorem step148542 : Forces 14 118 14 [1,3,12,8,0,9,10,0,11,6,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step109594 : Forces 14 118 13 [1,3,12,8,0,9,10,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148540⟩, True.intro⟩, True.intro⟩, step148541⟩, True.intro⟩, True.intro⟩, step148542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109595 : Forces 14 118 13 [1,3,0,8,12,9,10,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step148543 : Forces 14 118 14 [1,3,0,8,0,9,10,12,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148544 : Forces 14 118 14 [1,3,13,8,0,9,10,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148545 : Forces 14 118 14 [1,3,0,8,13,9,10,12,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step148546 : Forces 14 118 14 [1,3,0,8,0,9,10,12,11,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step109596 : Forces 14 118 13 [1,3,0,8,0,9,10,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148544⟩, True.intro⟩, step148545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109597 : Forces 14 118 13 [1,3,0,8,0,9,10,0,11,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63094 : Forces 14 118 12 [1,3,0,8,0,9,10,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109594⟩, True.intro⟩, step109595⟩, True.intro⟩, True.intro⟩, step109596⟩, True.intro⟩, True.intro⟩, step109597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63095 : Forces 14 118 12 [1,3,0,8,0,9,10,0,0,6,11,5,2] [] Required := by
  refine priced 10001 [(385,p 0xdaa4a0e21061e394824418820c2),(769,p 0xbaa4a0e21061e314824418820c2),(769,p 0xaa6420e21061e314824318818c2)] ?_
  decide +kernel

theorem step33068 : Forces 14 118 11 [1,3,0,8,0,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63091⟩, True.intro⟩, step63092⟩, True.intro⟩, True.intro⟩, step63093⟩, step63094⟩, True.intro⟩, step63095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63096 : Forces 14 118 12 [1,3,0,8,0,9,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step63097 : Forces 14 118 12 [1,3,11,8,0,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step109598 : Forces 14 118 13 [1,3,0,8,11,9,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109599 : Forces 14 118 13 [1,3,12,8,11,9,0,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step148547 : Forces 14 118 14 [1,3,0,8,11,9,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148548 : Forces 14 118 14 [1,3,13,8,11,9,12,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step148549 : Forces 14 118 14 [1,3,0,8,11,9,12,10,13,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step148550 : Forces 14 118 14 [1,3,0,8,11,9,12,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109600 : Forces 14 118 13 [1,3,0,8,11,9,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148549⟩, True.intro⟩, step148550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109601 : Forces 14 118 13 [1,3,0,8,11,9,0,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step109602 : Forces 14 118 13 [1,3,0,8,11,9,0,10,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step63098 : Forces 14 118 12 [1,3,0,8,11,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109600⟩, True.intro⟩, step109601⟩, True.intro⟩, step109602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109603 : Forces 14 118 13 [1,3,0,8,0,9,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109604 : Forces 14 118 13 [1,3,12,8,0,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step109605 : Forces 14 118 13 [1,3,0,8,12,9,11,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148551 : Forces 14 118 14 [1,3,0,8,0,9,11,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148552 : Forces 14 118 14 [1,3,13,8,0,9,11,10,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step148553 : Forces 14 118 14 [1,3,0,8,13,9,11,10,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step148554 : Forces 14 118 14 [1,3,0,8,0,9,11,10,12,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109606 : Forces 14 118 13 [1,3,0,8,0,9,11,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148552⟩, True.intro⟩, step148553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109607 : Forces 14 118 13 [1,3,0,8,0,9,11,10,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step63099 : Forces 14 118 12 [1,3,0,8,0,9,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109604⟩, True.intro⟩, step109605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109606⟩, True.intro⟩, step109607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109608 : Forces 14 118 13 [1,3,0,8,0,9,0,10,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step148555 : Forces 14 118 14 [1,3,12,8,0,9,0,10,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step148556 : Forces 14 118 14 [1,3,12,8,13,9,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step148557 : Forces 14 118 14 [1,3,12,8,0,9,13,10,11,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step148558 : Forces 14 118 14 [1,3,12,8,0,9,0,10,11,6,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step109609 : Forces 14 118 13 [1,3,12,8,0,9,0,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148556⟩, True.intro⟩, step148557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109610 : Forces 14 118 13 [1,3,0,8,12,9,0,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step109611 : Forces 14 118 13 [1,3,0,8,0,9,12,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109612 : Forces 14 118 13 [1,3,0,8,0,9,0,10,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63100 : Forces 14 118 12 [1,3,0,8,0,9,0,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109609⟩, True.intro⟩, step109610⟩, True.intro⟩, step109611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63101 : Forces 14 118 12 [1,3,0,8,0,9,0,10,0,6,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xb94941120e61e314824418820c2),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step33069 : Forces 14 118 11 [1,3,0,8,0,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63097⟩, True.intro⟩, step63098⟩, True.intro⟩, step63099⟩, True.intro⟩, step63100⟩, True.intro⟩, step63101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63102 : Forces 14 118 12 [1,3,0,8,0,9,0,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step63103 : Forces 14 118 12 [1,3,11,8,0,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692aa90730f18a40a51852882942),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step63104 : Forces 14 118 12 [1,3,0,8,11,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step109613 : Forces 14 118 13 [1,3,0,8,0,9,11,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109614 : Forces 14 118 13 [1,3,12,8,0,9,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109615 : Forces 14 118 13 [1,3,0,8,12,9,11,0,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step148559 : Forces 14 118 14 [1,3,0,8,0,9,11,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148560 : Forces 14 118 14 [1,3,13,8,0,9,11,12,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148561 : Forces 14 118 14 [1,3,0,8,13,9,11,12,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step148562 : Forces 14 118 14 [1,3,0,8,0,9,11,12,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109616 : Forces 14 118 13 [1,3,0,8,0,9,11,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148560⟩, True.intro⟩, step148561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109617 : Forces 14 118 13 [1,3,0,8,0,9,11,0,10,6,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step63105 : Forces 14 118 12 [1,3,0,8,0,9,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109614⟩, True.intro⟩, step109615⟩, True.intro⟩, True.intro⟩, step109616⟩, True.intro⟩, True.intro⟩, step109617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109618 : Forces 14 118 13 [1,3,0,8,0,9,0,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109619 : Forces 14 118 13 [1,3,12,8,0,9,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109620 : Forces 14 118 13 [1,3,0,8,12,9,0,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step109621 : Forces 14 118 13 [1,3,0,8,0,9,12,11,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109622 : Forces 14 118 13 [1,3,0,8,0,9,0,11,10,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63106 : Forces 14 118 12 [1,3,0,8,0,9,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109619⟩, True.intro⟩, step109620⟩, True.intro⟩, step109621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63107 : Forces 14 118 12 [1,3,0,8,0,9,0,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33070 : Forces 14 118 11 [1,3,0,8,0,9,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63103⟩, True.intro⟩, step63104⟩, True.intro⟩, step63105⟩, step63106⟩, True.intro⟩, True.intro⟩, step63107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33071 : Forces 14 118 11 [1,3,0,8,0,9,0,0,0,6,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17595 : Forces 14 118 10 [1,3,0,8,0,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33066⟩, True.intro⟩, step33067⟩, True.intro⟩, step33068⟩, step33069⟩, step33070⟩, True.intro⟩, step33071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33072 : Forces 14 118 11 [1,3,0,8,0,0,9,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33073 : Forces 14 118 11 [1,3,10,8,0,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step33074 : Forces 14 118 11 [1,3,0,8,10,0,9,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step63108 : Forces 14 118 12 [1,3,0,8,0,10,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step63109 : Forces 14 118 12 [1,3,11,8,0,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step63110 : Forces 14 118 12 [1,3,0,8,11,10,9,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step109623 : Forces 14 118 13 [1,3,0,8,0,10,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109624 : Forces 14 118 13 [1,3,12,8,0,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step109625 : Forces 14 118 13 [1,3,0,8,12,10,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step148563 : Forces 14 118 14 [1,3,0,8,0,10,9,11,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step167395 : Forces 14 118 15 [1,3,13,8,0,10,9,11,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step167396 : Forces 14 118 15 [1,3,13,8,14,10,9,11,12,6,0,5,2] [] Required := by
  refine collision 1 5 6 10 38 ?_
  decide +kernel

theorem step167397 : Forces 14 118 15 [1,3,13,8,0,10,9,11,12,6,14,5,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step148564 : Forces 14 118 14 [1,3,13,8,0,10,9,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148565 : Forces 14 118 14 [1,3,0,8,13,10,9,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step148566 : Forces 14 118 14 [1,3,0,8,0,10,9,11,12,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109626 : Forces 14 118 13 [1,3,0,8,0,10,9,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148564⟩, True.intro⟩, step148565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109627 : Forces 14 118 13 [1,3,0,8,0,10,9,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63111 : Forces 14 118 12 [1,3,0,8,0,10,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109624⟩, True.intro⟩, step109625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109626⟩, True.intro⟩, step109627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109628 : Forces 14 118 13 [1,3,0,8,0,10,9,0,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step148567 : Forces 14 118 14 [1,3,12,8,0,10,9,0,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step148568 : Forces 14 118 14 [1,3,12,8,13,10,9,0,11,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step148569 : Forces 14 118 14 [1,3,12,8,0,10,9,13,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 9 24 ?_
  decide +kernel

theorem step148570 : Forces 14 118 14 [1,3,12,8,0,10,9,0,11,6,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step109629 : Forces 14 118 13 [1,3,12,8,0,10,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148568⟩, True.intro⟩, True.intro⟩, step148569⟩, True.intro⟩, True.intro⟩, step148570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109630 : Forces 14 118 13 [1,3,0,8,12,10,9,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step148571 : Forces 14 118 14 [1,3,0,8,0,10,9,12,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148572 : Forces 14 118 14 [1,3,13,8,0,10,9,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148573 : Forces 14 118 14 [1,3,0,8,13,10,9,12,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step148574 : Forces 14 118 14 [1,3,0,8,0,10,9,12,11,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step109631 : Forces 14 118 13 [1,3,0,8,0,10,9,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148572⟩, True.intro⟩, step148573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109632 : Forces 14 118 13 [1,3,0,8,0,10,9,0,11,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63112 : Forces 14 118 12 [1,3,0,8,0,10,9,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109629⟩, True.intro⟩, step109630⟩, True.intro⟩, True.intro⟩, step109631⟩, True.intro⟩, True.intro⟩, step109632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63113 : Forces 14 118 12 [1,3,0,8,0,10,9,0,0,6,11,5,2] [] Required := by
  refine priced 10001 [(385,p 0xdaa4a0e21061e394824418820c2),(769,p 0xbaa4a0e21061e314824418820c2),(769,p 0xaa6420e21061e314824318818c2)] ?_
  decide +kernel

theorem step33075 : Forces 14 118 11 [1,3,0,8,0,10,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63109⟩, True.intro⟩, step63110⟩, True.intro⟩, True.intro⟩, step63111⟩, step63112⟩, True.intro⟩, step63113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63114 : Forces 14 118 12 [1,3,0,8,0,0,9,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step63115 : Forces 14 118 12 [1,3,11,8,0,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step63116 : Forces 14 118 12 [1,3,0,8,11,0,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step109633 : Forces 14 118 13 [1,3,0,8,0,11,9,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109634 : Forces 14 118 13 [1,3,12,8,0,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step109635 : Forces 14 118 13 [1,3,0,8,12,11,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step148575 : Forces 14 118 14 [1,3,0,8,0,11,9,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step167398 : Forces 14 118 15 [1,3,13,8,0,11,9,10,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step167399 : Forces 14 118 15 [1,3,13,8,14,11,9,10,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step167400 : Forces 14 118 15 [1,3,13,8,0,11,9,10,12,6,14,5,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step148576 : Forces 14 118 14 [1,3,13,8,0,11,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167401 : Forces 14 118 15 [1,3,0,8,13,11,9,10,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167402 : Forces 14 118 15 [1,3,14,8,13,11,9,10,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167403 : Forces 14 118 15 [1,3,0,8,13,11,9,10,12,6,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step148577 : Forces 14 118 14 [1,3,0,8,13,11,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148578 : Forces 14 118 14 [1,3,0,8,0,11,9,10,12,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109636 : Forces 14 118 13 [1,3,0,8,0,11,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148576⟩, True.intro⟩, step148577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109637 : Forces 14 118 13 [1,3,0,8,0,11,9,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63117 : Forces 14 118 12 [1,3,0,8,0,11,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109634⟩, True.intro⟩, step109635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109636⟩, True.intro⟩, step109637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109638 : Forces 14 118 13 [1,3,0,8,0,0,9,10,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step109639 : Forces 14 118 13 [1,3,12,8,0,0,9,10,11,6,0,5,2] [] Required := by
  refine priced 9998 [(263,p 0x6cd5a862d24cf1ca40a51852882942),(263,p 0x6cd5a85ad24cf1ca40a51852882942),(263,p 0x6cd5a85ad244f18a40a51852882942),(1053,p 0x6cb5a889a2948)] ?_
  decide +kernel

theorem step109640 : Forces 14 118 13 [1,3,0,8,12,0,9,10,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step109641 : Forces 14 118 13 [1,3,0,8,0,12,9,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109642 : Forces 14 118 13 [1,3,0,8,0,0,9,10,11,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63118 : Forces 14 118 12 [1,3,0,8,0,0,9,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109639⟩, True.intro⟩, step109640⟩, step109641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63119 : Forces 14 118 12 [1,3,0,8,0,0,9,10,0,6,11,5,2] [] Required := by
  refine priced 10002 [(833,p 0xc94940949c89e314824418820c2),(834,p 0x5ca4a089e314824418820c2)] ?_
  decide +kernel

theorem step33076 : Forces 14 118 11 [1,3,0,8,0,0,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63115⟩, True.intro⟩, step63116⟩, step63117⟩, True.intro⟩, True.intro⟩, step63118⟩, True.intro⟩, step63119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33077 : Forces 14 118 11 [1,3,0,8,0,0,9,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step33078 : Forces 14 118 11 [1,3,0,8,0,0,9,0,0,6,10,5,2] [] Required := by
  refine priced 40 [(1,p 0x1b54941c89e39482c518828c2),(1,p 0x1b54941c89e39482c418820c2),(4,p 0x1754941c89e314824418820c2),(2,p 0x21081a294a),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step17596 : Forces 14 118 10 [1,3,0,8,0,0,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33073⟩, True.intro⟩, step33074⟩, step33075⟩, True.intro⟩, step33076⟩, step33077⟩, True.intro⟩, step33078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33079 : Forces 14 118 11 [1,3,0,8,0,0,0,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step33080 : Forces 14 118 11 [1,3,10,8,0,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8b94941544f18a40a51852882942),(322,p 0x6cd5a8a94941344d18a40a51852882942),(968,p 0xd9ab51529282289a2948),(2258,p 0x94a479a294a)] ?_
  decide +kernel

theorem step63120 : Forces 14 118 12 [1,3,0,8,10,0,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step63121 : Forces 14 118 12 [1,3,11,8,10,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step109643 : Forces 14 118 13 [1,3,0,8,10,11,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109644 : Forces 14 118 13 [1,3,12,8,10,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step109645 : Forces 14 118 13 [1,3,0,8,10,11,12,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109646 : Forces 14 118 13 [1,3,0,8,10,11,0,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step109647 : Forces 14 118 13 [1,3,0,8,10,11,0,9,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step63122 : Forces 14 118 12 [1,3,0,8,10,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109645⟩, True.intro⟩, step109646⟩, True.intro⟩, step109647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109648 : Forces 14 118 13 [1,3,0,8,10,0,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step109649 : Forces 14 118 13 [1,3,12,8,10,0,11,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step148579 : Forces 14 118 14 [1,3,0,8,10,12,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148580 : Forces 14 118 14 [1,3,13,8,10,12,11,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step148581 : Forces 14 118 14 [1,3,0,8,10,12,11,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step148582 : Forces 14 118 14 [1,3,0,8,10,12,11,9,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109650 : Forces 14 118 13 [1,3,0,8,10,12,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148581⟩, True.intro⟩, step148582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109651 : Forces 14 118 13 [1,3,0,8,10,0,11,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step109652 : Forces 14 118 13 [1,3,0,8,10,0,11,9,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step63123 : Forces 14 118 12 [1,3,0,8,10,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109649⟩, True.intro⟩, True.intro⟩, step109650⟩, True.intro⟩, True.intro⟩, step109651⟩, True.intro⟩, step109652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63124 : Forces 14 118 12 [1,3,0,8,10,0,0,9,11,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step63125 : Forces 14 118 12 [1,3,0,8,10,0,0,9,0,6,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step33081 : Forces 14 118 11 [1,3,0,8,10,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63121⟩, True.intro⟩, True.intro⟩, step63122⟩, step63123⟩, True.intro⟩, step63124⟩, True.intro⟩, step63125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63126 : Forces 14 118 12 [1,3,0,8,0,10,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step63127 : Forces 14 118 12 [1,3,11,8,0,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step109653 : Forces 14 118 13 [1,3,0,8,11,10,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109654 : Forces 14 118 13 [1,3,12,8,11,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step109655 : Forces 14 118 13 [1,3,0,8,11,10,12,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109656 : Forces 14 118 13 [1,3,0,8,11,10,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step109657 : Forces 14 118 13 [1,3,0,8,11,10,0,9,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step63128 : Forces 14 118 12 [1,3,0,8,11,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109655⟩, True.intro⟩, step109656⟩, True.intro⟩, step109657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109658 : Forces 14 118 13 [1,3,0,8,0,10,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109659 : Forces 14 118 13 [1,3,12,8,0,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step109660 : Forces 14 118 13 [1,3,0,8,12,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109661 : Forces 14 118 13 [1,3,0,8,0,10,11,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109662 : Forces 14 118 13 [1,3,0,8,0,10,11,9,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step63129 : Forces 14 118 12 [1,3,0,8,0,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109659⟩, True.intro⟩, step109660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109661⟩, True.intro⟩, step109662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109663 : Forces 14 118 13 [1,3,0,8,0,10,0,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109664 : Forces 14 118 13 [1,3,12,8,0,10,0,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step109665 : Forces 14 118 13 [1,3,0,8,12,10,0,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step148583 : Forces 14 118 14 [1,3,0,8,0,10,12,9,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148584 : Forces 14 118 14 [1,3,13,8,0,10,12,9,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148585 : Forces 14 118 14 [1,3,0,8,13,10,12,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148586 : Forces 14 118 14 [1,3,0,8,0,10,12,9,11,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step109666 : Forces 14 118 13 [1,3,0,8,0,10,12,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148584⟩, True.intro⟩, step148585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109667 : Forces 14 118 13 [1,3,0,8,0,10,0,9,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63130 : Forces 14 118 12 [1,3,0,8,0,10,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109664⟩, True.intro⟩, step109665⟩, True.intro⟩, step109666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63131 : Forces 14 118 12 [1,3,0,8,0,10,0,9,0,6,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xb94941120e61e314824418820c2),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step33082 : Forces 14 118 11 [1,3,0,8,0,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63127⟩, True.intro⟩, step63128⟩, True.intro⟩, step63129⟩, True.intro⟩, step63130⟩, True.intro⟩, step63131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63132 : Forces 14 118 12 [1,3,0,8,0,0,10,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step63133 : Forces 14 118 12 [1,3,11,8,0,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step63134 : Forces 14 118 12 [1,3,0,8,11,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step109668 : Forces 14 118 13 [1,3,0,8,0,11,10,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109669 : Forces 14 118 13 [1,3,12,8,0,11,10,9,0,6,0,5,2] [] Required := by
  refine priced 9998 [(1111,p 0xd9ab517292814938f18a40a51852882942),(370,p 0x1b356a2a525025271a2948)] ?_
  decide +kernel

theorem step148587 : Forces 14 118 14 [1,3,0,8,12,11,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148588 : Forces 14 118 14 [1,3,13,8,12,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step148589 : Forces 14 118 14 [1,3,0,8,12,11,10,9,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148590 : Forces 14 118 14 [1,3,0,8,12,11,10,9,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step109670 : Forces 14 118 13 [1,3,0,8,12,11,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148589⟩, True.intro⟩, step148590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109671 : Forces 14 118 13 [1,3,0,8,0,11,10,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109672 : Forces 14 118 13 [1,3,0,8,0,11,10,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63135 : Forces 14 118 12 [1,3,0,8,0,11,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109669⟩, True.intro⟩, step109670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109671⟩, True.intro⟩, step109672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109673 : Forces 14 118 13 [1,3,0,8,0,0,10,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step109674 : Forces 14 118 13 [1,3,12,8,0,0,10,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step109675 : Forces 14 118 13 [1,3,0,8,12,0,10,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step148591 : Forces 14 118 14 [1,3,0,8,0,12,10,9,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148592 : Forces 14 118 14 [1,3,13,8,0,12,10,9,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step167404 : Forces 14 118 15 [1,3,0,8,13,12,10,9,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167405 : Forces 14 118 15 [1,3,14,8,13,12,10,9,11,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step167406 : Forces 14 118 15 [1,3,0,8,13,12,10,9,11,6,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step148593 : Forces 14 118 14 [1,3,0,8,13,12,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148594 : Forces 14 118 14 [1,3,0,8,0,12,10,9,11,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step109676 : Forces 14 118 13 [1,3,0,8,0,12,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148592⟩, True.intro⟩, step148593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109677 : Forces 14 118 13 [1,3,0,8,0,0,10,9,11,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63136 : Forces 14 118 12 [1,3,0,8,0,0,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109674⟩, True.intro⟩, step109675⟩, step109676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63137 : Forces 14 118 12 [1,3,0,8,0,0,10,9,0,6,11,5,2] [] Required := by
  refine priced 10002 [(833,p 0xc94940949c89e314824418820c2),(834,p 0x5ca4a089e314824418820c2)] ?_
  decide +kernel

theorem step33083 : Forces 14 118 11 [1,3,0,8,0,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63133⟩, True.intro⟩, step63134⟩, step63135⟩, True.intro⟩, True.intro⟩, step63136⟩, True.intro⟩, step63137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63138 : Forces 14 118 12 [1,3,0,8,0,0,0,9,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step63139 : Forces 14 118 12 [1,3,11,8,0,0,0,9,10,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step63140 : Forces 14 118 12 [1,3,0,8,11,0,0,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step109678 : Forces 14 118 13 [1,3,0,8,0,11,0,9,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109679 : Forces 14 118 13 [1,3,12,8,0,11,0,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109680 : Forces 14 118 13 [1,3,0,8,12,11,0,9,10,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148595 : Forces 14 118 14 [1,3,0,8,0,11,12,9,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148596 : Forces 14 118 14 [1,3,13,8,0,11,12,9,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148597 : Forces 14 118 14 [1,3,0,8,13,11,12,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148598 : Forces 14 118 14 [1,3,0,8,0,11,12,9,10,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step109681 : Forces 14 118 13 [1,3,0,8,0,11,12,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148596⟩, True.intro⟩, step148597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109682 : Forces 14 118 13 [1,3,0,8,0,11,0,9,10,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63141 : Forces 14 118 12 [1,3,0,8,0,11,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109679⟩, True.intro⟩, step109680⟩, True.intro⟩, step109681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109683 : Forces 14 118 13 [1,3,0,8,0,0,11,9,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step109684 : Forces 14 118 13 [1,3,12,8,0,0,11,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109685 : Forces 14 118 13 [1,3,0,8,12,0,11,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step148599 : Forces 14 118 14 [1,3,0,8,0,12,11,9,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148600 : Forces 14 118 14 [1,3,13,8,0,12,11,9,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148601 : Forces 14 118 14 [1,3,0,8,13,12,11,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step148602 : Forces 14 118 14 [1,3,0,8,0,12,11,9,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109686 : Forces 14 118 13 [1,3,0,8,0,12,11,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148600⟩, True.intro⟩, step148601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109687 : Forces 14 118 13 [1,3,0,8,0,0,11,9,10,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63142 : Forces 14 118 12 [1,3,0,8,0,0,11,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109684⟩, True.intro⟩, step109685⟩, step109686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63143 : Forces 14 118 12 [1,3,0,8,0,0,0,9,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33084 : Forces 14 118 11 [1,3,0,8,0,0,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63139⟩, True.intro⟩, step63140⟩, step63141⟩, step63142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33085 : Forces 14 118 11 [1,3,0,8,0,0,0,9,0,6,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x1b2d282a8a239482c518828c2),(238,p 0x1929282689e314824418820c2),(715,p 0x1729282289e314824418820c2),(476,p 0x79a294a)] ?_
  decide +kernel

theorem step17597 : Forces 14 118 10 [1,3,0,8,0,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33080⟩, True.intro⟩, step33081⟩, step33082⟩, step33083⟩, True.intro⟩, step33084⟩, True.intro⟩, step33085⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
