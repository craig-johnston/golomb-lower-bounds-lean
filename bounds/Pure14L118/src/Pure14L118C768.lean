import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37639 : Forces 14 118 11 [1,7,0,4,0,6,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step37640 : Forces 14 118 11 [1,7,10,4,0,6,0,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x1b6d729282641cc3462902946),(1034,p 0x1b5d529282641cc3462902946),(345,p 0x1b5d529282239cc3462902946),(690,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step37641 : Forces 14 118 11 [1,7,0,4,10,6,0,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step70912 : Forces 14 118 12 [1,7,0,4,0,6,10,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step70913 : Forces 14 118 12 [1,7,11,4,0,6,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step70914 : Forces 14 118 12 [1,7,0,4,11,6,10,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step117612 : Forces 14 118 13 [1,7,0,4,0,6,10,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117613 : Forces 14 118 13 [1,7,12,4,0,6,10,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step117614 : Forces 14 118 13 [1,7,0,4,12,6,10,9,11,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step152456 : Forces 14 118 14 [1,7,0,4,0,6,10,9,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152457 : Forces 14 118 14 [1,7,13,4,0,6,10,9,11,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step152458 : Forces 14 118 14 [1,7,0,4,13,6,10,9,11,12,0,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step152459 : Forces 14 118 14 [1,7,0,4,0,6,10,9,11,12,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step117615 : Forces 14 118 13 [1,7,0,4,0,6,10,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step152456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152457⟩, True.intro⟩, step152458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152460 : Forces 14 118 14 [1,7,0,4,0,6,10,9,11,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152461 : Forces 14 118 14 [1,7,13,4,0,6,10,9,11,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152462 : Forces 14 118 14 [1,7,0,4,13,6,10,9,11,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152463 : Forces 14 118 14 [1,7,0,4,0,6,10,9,11,13,12,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step117616 : Forces 14 118 13 [1,7,0,4,0,6,10,9,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step152460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152461⟩, True.intro⟩, step152462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70915 : Forces 14 118 12 [1,7,0,4,0,6,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117613⟩, True.intro⟩, step117614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117615⟩, step117616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117617 : Forces 14 118 13 [1,7,0,4,0,6,10,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117618 : Forces 14 118 13 [1,7,12,4,0,6,10,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step117619 : Forces 14 118 13 [1,7,0,4,12,6,10,9,0,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step152464 : Forces 14 118 14 [1,7,0,4,0,6,10,9,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152465 : Forces 14 118 14 [1,7,13,4,0,6,10,9,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step152466 : Forces 14 118 14 [1,7,0,4,13,6,10,9,12,11,0,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step152467 : Forces 14 118 14 [1,7,0,4,0,6,10,9,12,11,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step117620 : Forces 14 118 13 [1,7,0,4,0,6,10,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152465⟩, True.intro⟩, step152466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117621 : Forces 14 118 13 [1,7,0,4,0,6,10,9,0,11,12,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6ca4a04a4e25262241482c418820c2),(1053,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step70916 : Forces 14 118 12 [1,7,0,4,0,6,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step117617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117618⟩, True.intro⟩, step117619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117620⟩, True.intro⟩, step117621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70917 : Forces 14 118 12 [1,7,0,4,0,6,10,9,0,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step37642 : Forces 14 118 11 [1,7,0,4,0,6,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70913⟩, True.intro⟩, step70914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70915⟩, step70916⟩, step70917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70918 : Forces 14 118 12 [1,7,0,4,0,6,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70919 : Forces 14 118 12 [1,7,11,4,0,6,0,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step70920 : Forces 14 118 12 [1,7,0,4,11,6,0,9,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117622 : Forces 14 118 13 [1,7,0,4,0,6,11,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117623 : Forces 14 118 13 [1,7,12,4,0,6,11,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step117624 : Forces 14 118 13 [1,7,0,4,12,6,11,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step152468 : Forces 14 118 14 [1,7,0,4,0,6,11,9,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152469 : Forces 14 118 14 [1,7,13,4,0,6,11,9,10,12,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step152470 : Forces 14 118 14 [1,7,0,4,13,6,11,9,10,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step152471 : Forces 14 118 14 [1,7,0,4,0,6,11,9,10,12,13,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step117625 : Forces 14 118 13 [1,7,0,4,0,6,11,9,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step152468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152469⟩, True.intro⟩, step152470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117626 : Forces 14 118 13 [1,7,0,4,0,6,11,9,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70921 : Forces 14 118 12 [1,7,0,4,0,6,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117623⟩, True.intro⟩, step117624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117625⟩, step117626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70922 : Forces 14 118 12 [1,7,0,4,0,6,0,9,10,11,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step117627 : Forces 14 118 13 [1,7,0,4,0,6,0,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117628 : Forces 14 118 13 [1,7,12,4,0,6,0,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117629 : Forces 14 118 13 [1,7,0,4,12,6,0,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152472 : Forces 14 118 14 [1,7,0,4,0,6,12,9,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152473 : Forces 14 118 14 [1,7,13,4,0,6,12,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step152474 : Forces 14 118 14 [1,7,0,4,13,6,12,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step152475 : Forces 14 118 14 [1,7,0,4,0,6,12,9,10,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step117630 : Forces 14 118 13 [1,7,0,4,0,6,12,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152473⟩, True.intro⟩, step152474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117631 : Forces 14 118 13 [1,7,0,4,0,6,0,9,10,12,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step70923 : Forces 14 118 12 [1,7,0,4,0,6,0,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117628⟩, True.intro⟩, step117629⟩, True.intro⟩, step117630⟩, True.intro⟩, True.intro⟩, step117631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37643 : Forces 14 118 11 [1,7,0,4,0,6,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70919⟩, True.intro⟩, step70920⟩, True.intro⟩, step70921⟩, True.intro⟩, True.intro⟩, step70922⟩, step70923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37644 : Forces 14 118 11 [1,7,0,4,0,6,0,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step70924 : Forces 14 118 12 [1,7,0,4,0,6,0,9,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70925 : Forces 14 118 12 [1,7,11,4,0,6,0,9,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70926 : Forces 14 118 12 [1,7,0,4,11,6,0,9,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117632 : Forces 14 118 13 [1,7,0,4,0,6,11,9,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117633 : Forces 14 118 13 [1,7,12,4,0,6,11,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step117634 : Forces 14 118 13 [1,7,0,4,12,6,11,9,0,0,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1b5494a04a4e2c418820c2),(2857,p 0x2a4a52)] ?_
  decide +kernel

theorem step169530 : Forces 14 118 15 [1,7,0,4,0,6,11,9,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169531 : Forces 14 118 15 [1,7,14,4,0,6,11,9,12,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step169532 : Forces 14 118 15 [1,7,0,4,14,6,11,9,12,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step169533 : Forces 14 118 15 [1,7,0,4,0,6,11,9,12,14,10,3,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step152476 : Forces 14 118 14 [1,7,0,4,0,6,11,9,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step169530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169531⟩, True.intro⟩, step169532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117635 : Forces 14 118 13 [1,7,0,4,0,6,11,9,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152476
  decide +kernel

theorem step117636 : Forces 14 118 13 [1,7,0,4,0,6,11,9,0,12,10,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6ca4a04a4e25262241482c418820c2),(1053,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step70927 : Forces 14 118 12 [1,7,0,4,0,6,11,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step117632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117633⟩, True.intro⟩, step117634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117635⟩, step117636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117637 : Forces 14 118 13 [1,7,0,4,0,6,0,9,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117638 : Forces 14 118 13 [1,7,12,4,0,6,0,9,11,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step117639 : Forces 14 118 13 [1,7,0,4,12,6,0,9,11,0,10,3,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step169534 : Forces 14 118 15 [1,7,0,4,0,6,12,9,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169535 : Forces 14 118 15 [1,7,14,4,0,6,12,9,11,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step169536 : Forces 14 118 15 [1,7,0,4,14,6,12,9,11,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step169537 : Forces 14 118 15 [1,7,0,4,0,6,12,9,11,14,10,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step152477 : Forces 14 118 14 [1,7,0,4,0,6,12,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169535⟩, True.intro⟩, step169536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117640 : Forces 14 118 13 [1,7,0,4,0,6,12,9,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152477
  decide +kernel

theorem step117641 : Forces 14 118 13 [1,7,0,4,0,6,0,9,11,12,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70928 : Forces 14 118 12 [1,7,0,4,0,6,0,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step117637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117638⟩, True.intro⟩, step117639⟩, True.intro⟩, step117640⟩, True.intro⟩, True.intro⟩, step117641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70929 : Forces 14 118 12 [1,7,0,4,0,6,0,9,0,11,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37645 : Forces 14 118 11 [1,7,0,4,0,6,0,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step70924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70925⟩, True.intro⟩, step70926⟩, True.intro⟩, step70927⟩, True.intro⟩, step70928⟩, step70929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20293 : Forces 14 118 10 [1,7,0,4,0,6,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37640⟩, True.intro⟩, step37641⟩, True.intro⟩, step37642⟩, True.intro⟩, step37643⟩, step37644⟩, step37645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37646 : Forces 14 118 11 [1,7,0,4,0,6,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step37647 : Forces 14 118 11 [1,7,10,4,0,6,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35492aa92730f1ca40c51852882942),(833,p 0x1b6ca524aa641cc3462902946),(417,p 0xdaa52924d120e61a3148)] ?_
  decide +kernel

theorem step37648 : Forces 14 118 11 [1,7,0,4,10,6,0,0,9,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step70930 : Forces 14 118 12 [1,7,0,4,0,6,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70931 : Forces 14 118 12 [1,7,11,4,0,6,10,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa495290712830f1ca40c51852882942),(666,p 0x36a94a49325071a2948),(667,p 0x36a94a4932107162948)] ?_
  decide +kernel

theorem step70932 : Forces 14 118 12 [1,7,0,4,11,6,10,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa49729071283094144a083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step117642 : Forces 14 118 13 [1,7,0,4,0,6,10,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117643 : Forces 14 118 13 [1,7,12,4,0,6,10,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step117644 : Forces 14 118 13 [1,7,0,4,12,6,10,11,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step117645 : Forces 14 118 13 [1,7,0,4,0,6,10,11,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step152478 : Forces 14 118 14 [1,7,0,4,0,6,10,11,9,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152479 : Forces 14 118 14 [1,7,13,4,0,6,10,11,9,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152480 : Forces 14 118 14 [1,7,0,4,13,6,10,11,9,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152481 : Forces 14 118 14 [1,7,0,4,0,6,10,11,9,13,12,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step117646 : Forces 14 118 13 [1,7,0,4,0,6,10,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step152478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152479⟩, True.intro⟩, step152480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70933 : Forces 14 118 12 [1,7,0,4,0,6,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117643⟩, True.intro⟩, step117644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117645⟩, step117646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117647 : Forces 14 118 13 [1,7,0,4,0,6,10,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117648 : Forces 14 118 13 [1,7,12,4,0,6,10,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step117649 : Forces 14 118 13 [1,7,0,4,12,6,10,0,9,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step152482 : Forces 14 118 14 [1,7,0,4,0,6,10,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152483 : Forces 14 118 14 [1,7,13,4,0,6,10,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step152484 : Forces 14 118 14 [1,7,0,4,13,6,10,12,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step152485 : Forces 14 118 14 [1,7,0,4,0,6,10,12,9,11,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step117650 : Forces 14 118 13 [1,7,0,4,0,6,10,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152483⟩, True.intro⟩, step152484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117651 : Forces 14 118 13 [1,7,0,4,0,6,10,0,9,11,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70934 : Forces 14 118 12 [1,7,0,4,0,6,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step117647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117648⟩, True.intro⟩, step117649⟩, True.intro⟩, True.intro⟩, step117650⟩, True.intro⟩, True.intro⟩, step117651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70935 : Forces 14 118 12 [1,7,0,4,0,6,10,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step37649 : Forces 14 118 11 [1,7,0,4,0,6,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70931⟩, True.intro⟩, step70932⟩, True.intro⟩, True.intro⟩, step70933⟩, True.intro⟩, step70934⟩, step70935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70936 : Forces 14 118 12 [1,7,0,4,0,6,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70937 : Forces 14 118 12 [1,7,11,4,0,6,0,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step70938 : Forces 14 118 12 [1,7,0,4,11,6,0,10,9,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117652 : Forces 14 118 13 [1,7,0,4,0,6,11,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117653 : Forces 14 118 13 [1,7,12,4,0,6,11,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step117654 : Forces 14 118 13 [1,7,0,4,12,6,11,10,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step117655 : Forces 14 118 13 [1,7,0,4,0,6,11,10,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step117656 : Forces 14 118 13 [1,7,0,4,0,6,11,10,9,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70939 : Forces 14 118 12 [1,7,0,4,0,6,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117653⟩, True.intro⟩, step117654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117655⟩, step117656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117657 : Forces 14 118 13 [1,7,0,4,0,6,0,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117658 : Forces 14 118 13 [1,7,12,4,0,6,0,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step117659 : Forces 14 118 13 [1,7,0,4,12,6,0,10,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step152486 : Forces 14 118 14 [1,7,0,4,0,6,12,10,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152487 : Forces 14 118 14 [1,7,13,4,0,6,12,10,9,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step152488 : Forces 14 118 14 [1,7,0,4,13,6,12,10,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step152489 : Forces 14 118 14 [1,7,0,4,0,6,12,10,9,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step117660 : Forces 14 118 13 [1,7,0,4,0,6,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152487⟩, True.intro⟩, step152488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117661 : Forces 14 118 13 [1,7,0,4,0,6,0,10,9,11,12,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70940 : Forces 14 118 12 [1,7,0,4,0,6,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step117657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117658⟩, True.intro⟩, step117659⟩, True.intro⟩, step117660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117662 : Forces 14 118 13 [1,7,0,4,0,6,0,10,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117663 : Forces 14 118 13 [1,7,12,4,0,6,0,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117664 : Forces 14 118 13 [1,7,0,4,12,6,0,10,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152490 : Forces 14 118 14 [1,7,0,4,0,6,12,10,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152491 : Forces 14 118 14 [1,7,13,4,0,6,12,10,9,0,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x6ca52452903c62902946),(1,p 0x1b29491e3148)] ?_
  decide +kernel

theorem step152492 : Forces 14 118 14 [1,7,0,4,13,6,12,10,9,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step152493 : Forces 14 118 14 [1,7,0,4,0,6,12,10,9,13,11,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step117665 : Forces 14 118 13 [1,7,0,4,0,6,12,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152491⟩, True.intro⟩, step152492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117666 : Forces 14 118 13 [1,7,0,4,0,6,0,10,9,12,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70941 : Forces 14 118 12 [1,7,0,4,0,6,0,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117663⟩, True.intro⟩, step117664⟩, True.intro⟩, step117665⟩, True.intro⟩, True.intro⟩, step117666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37650 : Forces 14 118 11 [1,7,0,4,0,6,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step70936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70937⟩, True.intro⟩, step70938⟩, True.intro⟩, step70939⟩, True.intro⟩, True.intro⟩, step70940⟩, step70941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70942 : Forces 14 118 12 [1,7,0,4,0,6,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step70943 : Forces 14 118 12 [1,7,11,4,0,6,0,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step70944 : Forces 14 118 12 [1,7,0,4,11,6,0,0,9,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step70945 : Forces 14 118 12 [1,7,0,4,0,6,11,0,9,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692a520e25061e394834518828c2),(370,p 0x366ad435692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step117667 : Forces 14 118 13 [1,7,0,4,0,6,0,11,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117668 : Forces 14 118 13 [1,7,12,4,0,6,0,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step117669 : Forces 14 118 13 [1,7,0,4,12,6,0,11,9,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step152494 : Forces 14 118 14 [1,7,0,4,0,6,12,11,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152495 : Forces 14 118 14 [1,7,13,4,0,6,12,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step152496 : Forces 14 118 14 [1,7,0,4,13,6,12,11,9,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step152497 : Forces 14 118 14 [1,7,0,4,0,6,12,11,9,10,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step117670 : Forces 14 118 13 [1,7,0,4,0,6,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152495⟩, True.intro⟩, step152496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117671 : Forces 14 118 13 [1,7,0,4,0,6,0,11,9,10,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70946 : Forces 14 118 12 [1,7,0,4,0,6,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step117667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117668⟩, True.intro⟩, step117669⟩, True.intro⟩, step117670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70947 : Forces 14 118 12 [1,7,0,4,0,6,0,0,9,10,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step37651 : Forces 14 118 11 [1,7,0,4,0,6,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step70942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70943⟩, True.intro⟩, step70944⟩, True.intro⟩, step70945⟩, step70946⟩, True.intro⟩, True.intro⟩, step70947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70948 : Forces 14 118 12 [1,7,0,4,0,6,0,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step70949 : Forces 14 118 12 [1,7,11,4,0,6,0,0,9,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70950 : Forces 14 118 12 [1,7,0,4,11,6,0,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117672 : Forces 14 118 13 [1,7,0,4,0,6,11,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117673 : Forces 14 118 13 [1,7,12,4,0,6,11,0,9,0,10,3,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa495250712830f1ca40c51852882942),(1333,p 0x2a52924c841c314a),(667,p 0xa94a489420294a)] ?_
  decide +kernel

theorem step117674 : Forces 14 118 13 [1,7,0,4,12,6,11,0,9,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step169538 : Forces 14 118 15 [1,7,0,4,0,6,11,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169539 : Forces 14 118 15 [1,7,14,4,0,6,11,12,9,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step183814 : Forces 14 118 17 [1,7,0,4,14,6,11,12,9,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183815 : Forces 14 118 17 [1,7,16,4,14,6,11,12,9,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 23 ?_
  decide +kernel

theorem step183816 : Forces 14 118 17 [1,7,0,4,14,6,11,12,9,16,10,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step178555 : Forces 14 118 16 [1,7,0,4,14,6,11,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step183814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169540 : Forces 14 118 15 [1,7,0,4,14,6,11,12,9,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178555
  decide +kernel

theorem step169541 : Forces 14 118 15 [1,7,0,4,0,6,11,12,9,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152498 : Forces 14 118 14 [1,7,0,4,0,6,11,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169539⟩, True.intro⟩, step169540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117675 : Forces 14 118 13 [1,7,0,4,0,6,11,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152498
  decide +kernel

theorem step117676 : Forces 14 118 13 [1,7,0,4,0,6,11,0,9,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70951 : Forces 14 118 12 [1,7,0,4,0,6,11,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117673⟩, True.intro⟩, step117674⟩, True.intro⟩, True.intro⟩, step117675⟩, True.intro⟩, step117676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117677 : Forces 14 118 13 [1,7,0,4,0,6,0,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117678 : Forces 14 118 13 [1,7,12,4,0,6,0,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step117679 : Forces 14 118 13 [1,7,0,4,12,6,0,11,9,0,10,3,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step169542 : Forces 14 118 15 [1,7,0,4,0,6,12,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169543 : Forces 14 118 15 [1,7,14,4,0,6,12,11,9,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step169544 : Forces 14 118 15 [1,7,0,4,14,6,12,11,9,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step169545 : Forces 14 118 15 [1,7,0,4,0,6,12,11,9,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152499 : Forces 14 118 14 [1,7,0,4,0,6,12,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169543⟩, True.intro⟩, step169544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117680 : Forces 14 118 13 [1,7,0,4,0,6,12,11,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152499
  decide +kernel

theorem step117681 : Forces 14 118 13 [1,7,0,4,0,6,0,11,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70952 : Forces 14 118 12 [1,7,0,4,0,6,0,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step117677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117678⟩, True.intro⟩, step117679⟩, True.intro⟩, step117680⟩, True.intro⟩, True.intro⟩, step117681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70953 : Forces 14 118 12 [1,7,0,4,0,6,0,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step37652 : Forces 14 118 11 [1,7,0,4,0,6,0,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step70948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70949⟩, True.intro⟩, step70950⟩, True.intro⟩, step70951⟩, step70952⟩, True.intro⟩, step70953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20294 : Forces 14 118 10 [1,7,0,4,0,6,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37647⟩, True.intro⟩, step37648⟩, True.intro⟩, step37649⟩, step37650⟩, True.intro⟩, step37651⟩, step37652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37653 : Forces 14 118 11 [1,7,0,4,0,6,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step37654 : Forces 14 118 11 [1,7,10,4,0,6,0,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x6cd5a8daaa9273111ca40c51862883142),(371,p 0x1b356a2aaa241cc3462902946),(1111,p 0xd96b5154d11ce61a2948),(1481,p 0x9a239ce)] ?_
  decide +kernel

theorem step37655 : Forces 14 118 11 [1,7,0,4,10,6,0,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daea92730839439c834518828c2),(333,p 0x6cd5a8daa990730839439c834518828c2),(167,p 0x316b2239ce)] ?_
  decide +kernel

theorem step70954 : Forces 14 118 12 [1,7,0,4,0,6,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70955 : Forces 14 118 12 [1,7,11,4,0,6,10,0,0,9,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46d529071483111ca40c51852882942),(371,p 0xd9ab51554941c420c3c62902946),(370,p 0x6cd5a8aaa4a0e21061e3148),(370,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step70956 : Forces 14 118 12 [1,7,0,4,11,6,10,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step117682 : Forces 14 118 13 [1,7,0,4,0,6,10,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117683 : Forces 14 118 13 [1,7,12,4,0,6,10,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step117684 : Forces 14 118 13 [1,7,0,4,12,6,10,11,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step117685 : Forces 14 118 13 [1,7,0,4,0,6,10,11,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step117686 : Forces 14 118 13 [1,7,0,4,0,6,10,11,0,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step70957 : Forces 14 118 12 [1,7,0,4,0,6,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step117682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117683⟩, True.intro⟩, step117684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117685⟩, True.intro⟩, step117686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117687 : Forces 14 118 13 [1,7,0,4,0,6,10,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117688 : Forces 14 118 13 [1,7,12,4,0,6,10,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step117689 : Forces 14 118 13 [1,7,0,4,12,6,10,0,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step152500 : Forces 14 118 14 [1,7,0,4,0,6,10,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152501 : Forces 14 118 14 [1,7,13,4,0,6,10,12,11,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step152502 : Forces 14 118 14 [1,7,0,4,13,6,10,12,11,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step152503 : Forces 14 118 14 [1,7,0,4,0,6,10,12,11,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step117690 : Forces 14 118 13 [1,7,0,4,0,6,10,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152501⟩, True.intro⟩, step152502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117691 : Forces 14 118 13 [1,7,0,4,0,6,10,0,11,9,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70958 : Forces 14 118 12 [1,7,0,4,0,6,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step117687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117688⟩, True.intro⟩, step117689⟩, True.intro⟩, True.intro⟩, step117690⟩, True.intro⟩, True.intro⟩, step117691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70959 : Forces 14 118 12 [1,7,0,4,0,6,10,0,0,9,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step37656 : Forces 14 118 11 [1,7,0,4,0,6,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step70954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70955⟩, True.intro⟩, step70956⟩, True.intro⟩, True.intro⟩, step70957⟩, step70958⟩, True.intro⟩, step70959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37657 : Forces 14 118 11 [1,7,0,4,0,6,0,10,0,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step37658 : Forces 14 118 11 [1,7,0,4,0,6,0,0,10,9,0,3,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a86ad26d528e622414834618830c2),(445,p 0x6cd5a86ad255524e61e394834518828c2),(222,p 0x6cd5a86ad255524e61e39482c418820c2),(222,p 0x366ad455320e61a314824418820c2),(222,p 0x2239ce)] ?_
  decide +kernel

theorem step37659 : Forces 14 118 11 [1,7,0,4,0,6,0,0,0,9,10,3,2] [] Required := by
  refine priced 10003 [(1071,p 0x1b55320e61e39482c418820c2),(358,p 0x174d120e61e39482c418820c2)] ?_
  decide +kernel

theorem step20295 : Forces 14 118 10 [1,7,0,4,0,6,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37654⟩, True.intro⟩, step37655⟩, True.intro⟩, step37656⟩, step37657⟩, step37658⟩, True.intro⟩, step37659⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
