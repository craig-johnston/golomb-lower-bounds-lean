import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29539 : Forces 14 118 11 [1,3,0,9,0,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step29540 : Forces 14 118 11 [1,3,10,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step54478 : Forces 14 118 12 [1,3,0,9,10,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step54479 : Forces 14 118 12 [1,3,11,9,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54480 : Forces 14 118 12 [1,3,0,9,10,7,11,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(323,p 0x36db6625029271493094944a4834618830c2),(322,p 0xdb6a94940949c4a4c2c418820c2),(645,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step54481 : Forces 14 118 12 [1,3,0,9,10,7,0,5,11,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94432 : Forces 14 118 13 [1,3,0,9,10,7,0,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94433 : Forces 14 118 13 [1,3,12,9,10,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94434 : Forces 14 118 13 [1,3,0,9,10,7,12,5,0,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step94435 : Forces 14 118 13 [1,3,0,9,10,7,0,5,12,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step136874 : Forces 14 118 14 [1,3,0,9,10,7,0,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step136875 : Forces 14 118 14 [1,3,13,9,10,7,0,5,0,11,12,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step136876 : Forces 14 118 14 [1,3,0,9,10,7,13,5,0,11,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step136877 : Forces 14 118 14 [1,3,0,9,10,7,0,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94436 : Forces 14 118 13 [1,3,0,9,10,7,0,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136876⟩, True.intro⟩, step136877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54482 : Forces 14 118 12 [1,3,0,9,10,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94434⟩, True.intro⟩, step94435⟩, True.intro⟩, step94436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54483 : Forces 14 118 12 [1,3,0,9,10,7,0,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step29541 : Forces 14 118 11 [1,3,0,9,10,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54480⟩, True.intro⟩, step54481⟩, step54482⟩, step54483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29542 : Forces 14 118 11 [1,3,0,9,0,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step54484 : Forces 14 118 12 [1,3,0,9,0,7,0,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step54485 : Forces 14 118 12 [1,3,11,9,0,7,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step54486 : Forces 14 118 12 [1,3,0,9,11,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94437 : Forces 14 118 13 [1,3,0,9,0,7,11,5,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step94438 : Forces 14 118 13 [1,3,12,9,0,7,11,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94439 : Forces 14 118 13 [1,3,0,9,12,7,11,5,10,0,0,6,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step94440 : Forces 14 118 13 [1,3,0,9,0,7,11,5,10,12,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94441 : Forces 14 118 13 [1,3,0,9,0,7,11,5,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step54487 : Forces 14 118 12 [1,3,0,9,0,7,11,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step94437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94438⟩, True.intro⟩, step94439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94440⟩, step94441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94442 : Forces 14 118 13 [1,3,0,9,0,7,0,5,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step94443 : Forces 14 118 13 [1,3,12,9,0,7,0,5,10,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step94444 : Forces 14 118 13 [1,3,0,9,12,7,0,5,10,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step94445 : Forces 14 118 13 [1,3,0,9,0,7,12,5,10,11,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94446 : Forces 14 118 13 [1,3,0,9,0,7,0,5,10,11,12,6,2] [] Required := by
  refine priced 10001 [(19,p 0x1524e62649483c618830c2),(651,p 0x1524e622394834518828c2),(10,p 0x1324e61e39482c418820c2),(19,p 0x1324e61e314824418820c2),(349,p 0x1320e61e314824418820c2),(142,p 0x1320e61a314824418820c2),(19,p 0x1320e616294824418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step54488 : Forces 14 118 12 [1,3,0,9,0,7,0,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step94442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94443⟩, True.intro⟩, step94444⟩, True.intro⟩, step94445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94447 : Forces 14 118 13 [1,3,0,9,0,7,0,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94448 : Forces 14 118 13 [1,3,12,9,0,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94449 : Forces 14 118 13 [1,3,0,9,12,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94450 : Forces 14 118 13 [1,3,0,9,0,7,12,5,10,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step94451 : Forces 14 118 13 [1,3,0,9,0,7,0,5,10,12,11,6,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54489 : Forces 14 118 12 [1,3,0,9,0,7,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step94447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94448⟩, True.intro⟩, step94449⟩, True.intro⟩, step94450⟩, True.intro⟩, True.intro⟩, step94451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29543 : Forces 14 118 11 [1,3,0,9,0,7,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54485⟩, True.intro⟩, step54486⟩, True.intro⟩, step54487⟩, True.intro⟩, True.intro⟩, step54488⟩, step54489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54490 : Forces 14 118 12 [1,3,0,9,0,7,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54491 : Forces 14 118 12 [1,3,11,9,0,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step94452 : Forces 14 118 13 [1,3,0,9,11,7,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94453 : Forces 14 118 13 [1,3,12,9,11,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94454 : Forces 14 118 13 [1,3,0,9,11,7,12,5,0,10,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step94455 : Forces 14 118 13 [1,3,0,9,11,7,0,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step94456 : Forces 14 118 13 [1,3,0,9,11,7,0,5,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step54492 : Forces 14 118 12 [1,3,0,9,11,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94454⟩, True.intro⟩, step94455⟩, True.intro⟩, step94456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94457 : Forces 14 118 13 [1,3,0,9,0,7,11,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94458 : Forces 14 118 13 [1,3,12,9,0,7,11,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step94459 : Forces 14 118 13 [1,3,0,9,12,7,11,5,0,10,0,6,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step94460 : Forces 14 118 13 [1,3,0,9,0,7,11,5,12,10,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94461 : Forces 14 118 13 [1,3,0,9,0,7,11,5,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step54493 : Forces 14 118 12 [1,3,0,9,0,7,11,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94458⟩, True.intro⟩, step94459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94460⟩, True.intro⟩, step94461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94462 : Forces 14 118 13 [1,3,0,9,0,7,0,5,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step94463 : Forces 14 118 13 [1,3,12,9,0,7,0,5,11,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step94464 : Forces 14 118 13 [1,3,0,9,12,7,0,5,11,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step94465 : Forces 14 118 13 [1,3,0,9,0,7,12,5,11,10,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94466 : Forces 14 118 13 [1,3,0,9,0,7,0,5,11,10,12,6,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54494 : Forces 14 118 12 [1,3,0,9,0,7,0,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step94462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94463⟩, True.intro⟩, step94464⟩, True.intro⟩, step94465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94467 : Forces 14 118 13 [1,3,0,9,0,7,0,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94468 : Forces 14 118 13 [1,3,12,9,0,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step94469 : Forces 14 118 13 [1,3,0,9,12,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94470 : Forces 14 118 13 [1,3,0,9,0,7,12,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step94471 : Forces 14 118 13 [1,3,0,9,0,7,0,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54495 : Forces 14 118 12 [1,3,0,9,0,7,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step94467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94468⟩, True.intro⟩, step94469⟩, True.intro⟩, step94470⟩, True.intro⟩, step94471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29544 : Forces 14 118 11 [1,3,0,9,0,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54491⟩, True.intro⟩, step54492⟩, True.intro⟩, step54493⟩, True.intro⟩, step54494⟩, True.intro⟩, step54495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54496 : Forces 14 118 12 [1,3,0,9,0,7,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54497 : Forces 14 118 12 [1,3,11,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x36a94941320e61e3148),(1,p 0x2ea9294111ce61a3148)] ?_
  decide +kernel

theorem step54498 : Forces 14 118 12 [1,3,0,9,11,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step54499 : Forces 14 118 12 [1,3,0,9,0,7,11,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step54500 : Forces 14 118 12 [1,3,0,9,0,7,0,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step94472 : Forces 14 118 13 [1,3,0,9,0,7,0,5,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94473 : Forces 14 118 13 [1,3,12,9,0,7,0,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step94474 : Forces 14 118 13 [1,3,0,9,12,7,0,5,0,11,10,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step136878 : Forces 14 118 14 [1,3,0,9,0,7,12,5,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136879 : Forces 14 118 14 [1,3,13,9,0,7,12,5,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136880 : Forces 14 118 14 [1,3,0,9,13,7,12,5,0,11,10,6,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136881 : Forces 14 118 14 [1,3,0,9,0,7,12,5,13,11,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step94475 : Forces 14 118 13 [1,3,0,9,0,7,12,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step136878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136879⟩, True.intro⟩, step136880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94476 : Forces 14 118 13 [1,3,0,9,0,7,0,5,12,11,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54501 : Forces 14 118 12 [1,3,0,9,0,7,0,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step94472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94473⟩, True.intro⟩, step94474⟩, True.intro⟩, step94475⟩, True.intro⟩, step94476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29545 : Forces 14 118 11 [1,3,0,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step54496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54497⟩, True.intro⟩, step54498⟩, True.intro⟩, step54499⟩, True.intro⟩, step54500⟩, step54501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15912 : Forces 14 118 10 [1,3,0,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29540⟩, True.intro⟩, step29541⟩, True.intro⟩, step29542⟩, True.intro⟩, step29543⟩, step29544⟩, step29545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29546 : Forces 14 118 11 [1,3,0,0,9,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step54502 : Forces 14 118 12 [1,3,10,0,9,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step54503 : Forces 14 118 12 [1,3,10,11,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54504 : Forces 14 118 12 [1,3,10,0,9,7,11,5,0,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step54505 : Forces 14 118 12 [1,3,10,0,9,7,0,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step94477 : Forces 14 118 13 [1,3,10,0,9,7,0,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94478 : Forces 14 118 13 [1,3,10,12,9,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94479 : Forces 14 118 13 [1,3,10,0,9,7,12,5,0,11,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step94480 : Forces 14 118 13 [1,3,10,0,9,7,0,5,12,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step174697 : Forces 14 118 16 [1,3,10,0,9,7,0,5,0,11,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174698 : Forces 14 118 16 [1,3,10,15,9,7,0,5,0,11,12,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step174699 : Forces 14 118 16 [1,3,10,0,9,7,15,5,0,11,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step174700 : Forces 14 118 16 [1,3,10,0,9,7,0,5,15,11,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step163122 : Forces 14 118 15 [1,3,10,0,9,7,0,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step174697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174698⟩, True.intro⟩, True.intro⟩, step174699⟩, True.intro⟩, step174700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136882 : Forces 14 118 14 [1,3,10,0,9,7,0,5,0,11,12,6,2] [] Required := by
  refine advance 0 3 ?_ step163122
  decide +kernel

theorem step94481 : Forces 14 118 13 [1,3,10,0,9,7,0,5,0,11,12,6,2] [] Required := by
  refine advance 1 3 ?_ step136882
  decide +kernel

theorem step54506 : Forces 14 118 12 [1,3,10,0,9,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94478⟩, True.intro⟩, True.intro⟩, step94479⟩, True.intro⟩, step94480⟩, True.intro⟩, step94481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54507 : Forces 14 118 12 [1,3,10,0,9,7,0,5,0,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step29547 : Forces 14 118 11 [1,3,10,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54503⟩, True.intro⟩, True.intro⟩, step54504⟩, True.intro⟩, step54505⟩, step54506⟩, step54507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54508 : Forces 14 118 12 [1,3,0,10,9,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step54509 : Forces 14 118 12 [1,3,11,10,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54510 : Forces 14 118 12 [1,3,0,10,9,7,11,5,0,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step54511 : Forces 14 118 12 [1,3,0,10,9,7,0,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step94482 : Forces 14 118 13 [1,3,0,10,9,7,0,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94483 : Forces 14 118 13 [1,3,12,10,9,7,0,5,0,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step94484 : Forces 14 118 13 [1,3,0,10,9,7,12,5,0,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step94485 : Forces 14 118 13 [1,3,0,10,9,7,0,5,12,11,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0x1b356a1ab48d5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step136883 : Forces 14 118 14 [1,3,0,10,9,7,0,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step136884 : Forces 14 118 14 [1,3,13,10,9,7,0,5,0,11,12,6,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step136885 : Forces 14 118 14 [1,3,0,10,9,7,13,5,0,11,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step136886 : Forces 14 118 14 [1,3,0,10,9,7,0,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94486 : Forces 14 118 13 [1,3,0,10,9,7,0,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136885⟩, True.intro⟩, step136886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54512 : Forces 14 118 12 [1,3,0,10,9,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94484⟩, True.intro⟩, step94485⟩, True.intro⟩, step94486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54513 : Forces 14 118 12 [1,3,0,10,9,7,0,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step29548 : Forces 14 118 11 [1,3,0,10,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54510⟩, True.intro⟩, step54511⟩, step54512⟩, step54513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29549 : Forces 14 118 11 [1,3,0,0,9,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step54514 : Forces 14 118 12 [1,3,0,0,9,7,0,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step54515 : Forces 14 118 12 [1,3,11,0,9,7,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step54516 : Forces 14 118 12 [1,3,0,11,9,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step54517 : Forces 14 118 12 [1,3,0,0,9,7,11,5,10,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step54518 : Forces 14 118 12 [1,3,0,0,9,7,0,5,10,11,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step94487 : Forces 14 118 13 [1,3,0,0,9,7,0,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step94488 : Forces 14 118 13 [1,3,12,0,9,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94489 : Forces 14 118 13 [1,3,0,12,9,7,0,5,10,0,11,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step94490 : Forces 14 118 13 [1,3,0,0,9,7,12,5,10,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step94491 : Forces 14 118 13 [1,3,0,0,9,7,0,5,10,12,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x1524e612728d34518828c2)] ?_
  decide +kernel

theorem step54519 : Forces 14 118 12 [1,3,0,0,9,7,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step94487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94488⟩, step94489⟩, True.intro⟩, True.intro⟩, step94490⟩, True.intro⟩, True.intro⟩, step94491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29550 : Forces 14 118 11 [1,3,0,0,9,7,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54515⟩, step54516⟩, True.intro⟩, True.intro⟩, step54517⟩, True.intro⟩, True.intro⟩, step54518⟩, step54519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54520 : Forces 14 118 12 [1,3,0,0,9,7,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94492 : Forces 14 118 13 [1,3,11,0,9,7,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94493 : Forces 14 118 13 [1,3,11,12,9,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step136887 : Forces 14 118 14 [1,3,11,0,9,7,12,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step136888 : Forces 14 118 14 [1,3,11,13,9,7,12,5,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step136889 : Forces 14 118 14 [1,3,11,0,9,7,12,5,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step136890 : Forces 14 118 14 [1,3,11,0,9,7,12,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step94494 : Forces 14 118 13 [1,3,11,0,9,7,12,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136889⟩, True.intro⟩, step136890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136891 : Forces 14 118 14 [1,3,11,0,9,7,0,5,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step136892 : Forces 14 118 14 [1,3,11,13,9,7,0,5,12,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step136893 : Forces 14 118 14 [1,3,11,0,9,7,13,5,12,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step186489 : Forces 14 118 19 [1,3,11,0,9,7,0,5,12,10,13,6,2] [18] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step186490 : Forces 14 118 19 [1,3,11,18,9,7,0,5,12,10,13,6,2] [] Required := by
  refine collision 2 4 9 12 29 ?_
  decide +kernel

theorem step186491 : Forces 14 118 19 [1,3,11,0,9,7,18,5,12,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step185168 : Forces 14 118 18 [1,3,11,0,9,7,0,5,12,10,13,6,2] [] Required := by
  refine splitGap ?_ step186489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186490⟩, True.intro⟩, True.intro⟩, step186491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181351 : Forces 14 118 17 [1,3,11,0,9,7,0,5,12,10,13,6,2] [] Required := by
  refine advance 7 9 ?_ step185168
  decide +kernel

theorem step174701 : Forces 14 118 16 [1,3,11,0,9,7,0,5,12,10,13,6,2] [] Required := by
  refine advance 4 6 ?_ step181351
  decide +kernel

theorem step163123 : Forces 14 118 15 [1,3,11,0,9,7,0,5,12,10,13,6,2] [] Required := by
  refine advance 0 3 ?_ step174701
  decide +kernel

theorem step136894 : Forces 14 118 14 [1,3,11,0,9,7,0,5,12,10,13,6,2] [] Required := by
  refine advance 1 3 ?_ step163123
  decide +kernel

theorem step94495 : Forces 14 118 13 [1,3,11,0,9,7,0,5,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step136891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136892⟩, True.intro⟩, True.intro⟩, step136893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136895 : Forces 14 118 14 [1,3,11,0,9,7,0,5,0,10,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136896 : Forces 14 118 14 [1,3,11,13,9,7,0,5,0,10,12,6,2] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step136897 : Forces 14 118 14 [1,3,11,0,9,7,13,5,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step136898 : Forces 14 118 14 [1,3,11,0,9,7,0,5,13,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94496 : Forces 14 118 13 [1,3,11,0,9,7,0,5,0,10,12,6,2] [] Required := by
  refine splitGap ?_ step136895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136896⟩, True.intro⟩, True.intro⟩, step136897⟩, True.intro⟩, step136898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54521 : Forces 14 118 12 [1,3,11,0,9,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94493⟩, True.intro⟩, True.intro⟩, step94494⟩, True.intro⟩, step94495⟩, True.intro⟩, step94496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94497 : Forces 14 118 13 [1,3,0,11,9,7,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94498 : Forces 14 118 13 [1,3,12,11,9,7,0,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step94499 : Forces 14 118 13 [1,3,0,11,9,7,12,5,0,10,0,6,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step94500 : Forces 14 118 13 [1,3,0,11,9,7,0,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step94501 : Forces 14 118 13 [1,3,0,11,9,7,0,5,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step54522 : Forces 14 118 12 [1,3,0,11,9,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94499⟩, True.intro⟩, step94500⟩, True.intro⟩, step94501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54523 : Forces 14 118 12 [1,3,0,0,9,7,11,5,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step54524 : Forces 14 118 12 [1,3,0,0,9,7,0,5,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step94502 : Forces 14 118 13 [1,3,0,0,9,7,0,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94503 : Forces 14 118 13 [1,3,12,0,9,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step94504 : Forces 14 118 13 [1,3,0,12,9,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step94505 : Forces 14 118 13 [1,3,0,0,9,7,12,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step94506 : Forces 14 118 13 [1,3,0,0,9,7,0,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54525 : Forces 14 118 12 [1,3,0,0,9,7,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step94502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94503⟩, step94504⟩, True.intro⟩, True.intro⟩, step94505⟩, True.intro⟩, step94506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29551 : Forces 14 118 11 [1,3,0,0,9,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54521⟩, step54522⟩, True.intro⟩, True.intro⟩, step54523⟩, True.intro⟩, step54524⟩, True.intro⟩, step54525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29552 : Forces 14 118 11 [1,3,0,0,9,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step15913 : Forces 14 118 10 [1,3,0,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29547⟩, step29548⟩, True.intro⟩, True.intro⟩, step29549⟩, True.intro⟩, step29550⟩, step29551⟩, step29552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15914 : Forces 14 118 10 [1,3,0,0,0,7,9,5,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

end Pure14L118
