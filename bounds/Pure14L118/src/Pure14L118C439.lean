import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32050 : Forces 14 118 11 [1,3,0,9,0,6,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32051 : Forces 14 118 11 [1,3,10,9,0,6,8,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step59574 : Forces 14 118 12 [1,3,0,9,10,6,8,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step59575 : Forces 14 118 12 [1,3,11,9,10,6,8,0,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step59576 : Forces 14 118 12 [1,3,0,9,10,6,8,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step102364 : Forces 14 118 13 [1,3,0,9,10,6,8,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step102365 : Forces 14 118 13 [1,3,12,9,10,6,8,0,11,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step102366 : Forces 14 118 13 [1,3,0,9,10,6,8,12,11,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step142661 : Forces 14 118 14 [1,3,0,9,10,6,8,0,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142662 : Forces 14 118 14 [1,3,13,9,10,6,8,0,11,12,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step142663 : Forces 14 118 14 [1,3,0,9,10,6,8,13,11,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step142664 : Forces 14 118 14 [1,3,0,9,10,6,8,0,11,12,13,5,2] [] Required := by
  refine collision 3 6 9 11 25 ?_
  decide +kernel

theorem step102367 : Forces 14 118 13 [1,3,0,9,10,6,8,0,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step142661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142663⟩, True.intro⟩, True.intro⟩, step142664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102368 : Forces 14 118 13 [1,3,0,9,10,6,8,0,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59577 : Forces 14 118 12 [1,3,0,9,10,6,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102366⟩, True.intro⟩, step102367⟩, step102368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102369 : Forces 14 118 13 [1,3,0,9,10,6,8,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102370 : Forces 14 118 13 [1,3,12,9,10,6,8,0,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step102371 : Forces 14 118 13 [1,3,0,9,10,6,8,12,0,11,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2),(667,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step142665 : Forces 14 118 14 [1,3,0,9,10,6,8,0,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142666 : Forces 14 118 14 [1,3,13,9,10,6,8,0,12,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step142667 : Forces 14 118 14 [1,3,0,9,10,6,8,13,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step142668 : Forces 14 118 14 [1,3,0,9,10,6,8,0,12,11,13,5,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step102372 : Forces 14 118 13 [1,3,0,9,10,6,8,0,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step142665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142667⟩, True.intro⟩, True.intro⟩, step142668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102373 : Forces 14 118 13 [1,3,0,9,10,6,8,0,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59578 : Forces 14 118 12 [1,3,0,9,10,6,8,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102371⟩, step102372⟩, True.intro⟩, step102373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59579 : Forces 14 118 12 [1,3,0,9,10,6,8,0,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32052 : Forces 14 118 11 [1,3,0,9,10,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59576⟩, step59577⟩, step59578⟩, step59579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59580 : Forces 14 118 12 [1,3,0,9,0,6,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step59581 : Forces 14 118 12 [1,3,11,9,0,6,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step59582 : Forces 14 118 12 [1,3,0,9,11,6,8,10,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step102374 : Forces 14 118 13 [1,3,0,9,0,6,8,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102375 : Forces 14 118 13 [1,3,12,9,0,6,8,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step102376 : Forces 14 118 13 [1,3,0,9,12,6,8,10,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142669 : Forces 14 118 14 [1,3,0,9,0,6,8,10,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142670 : Forces 14 118 14 [1,3,13,9,0,6,8,10,11,12,0,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x1b356a1e3148),(667,p 0x356b1e3148)] ?_
  decide +kernel

theorem step142671 : Forces 14 118 14 [1,3,0,9,13,6,8,10,11,12,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142672 : Forces 14 118 14 [1,3,0,9,0,6,8,10,11,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102377 : Forces 14 118 13 [1,3,0,9,0,6,8,10,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step142669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142670⟩, True.intro⟩, step142671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142673 : Forces 14 118 14 [1,3,0,9,0,6,8,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142674 : Forces 14 118 14 [1,3,13,9,0,6,8,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142675 : Forces 14 118 14 [1,3,0,9,13,6,8,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step142676 : Forces 14 118 14 [1,3,0,9,0,6,8,10,11,13,12,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step102378 : Forces 14 118 13 [1,3,0,9,0,6,8,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step142673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142674⟩, True.intro⟩, step142675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59583 : Forces 14 118 12 [1,3,0,9,0,6,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102375⟩, True.intro⟩, step102376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102377⟩, step102378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102379 : Forces 14 118 13 [1,3,0,9,0,6,8,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102380 : Forces 14 118 13 [1,3,12,9,0,6,8,10,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step102381 : Forces 14 118 13 [1,3,0,9,12,6,8,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step142677 : Forces 14 118 14 [1,3,0,9,0,6,8,10,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142678 : Forces 14 118 14 [1,3,13,9,0,6,8,10,12,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step142679 : Forces 14 118 14 [1,3,0,9,13,6,8,10,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step142680 : Forces 14 118 14 [1,3,0,9,0,6,8,10,12,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102382 : Forces 14 118 13 [1,3,0,9,0,6,8,10,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step142677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142678⟩, True.intro⟩, step142679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142681 : Forces 14 118 14 [1,3,0,9,0,6,8,10,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step142682 : Forces 14 118 14 [1,3,13,9,0,6,8,10,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142683 : Forces 14 118 14 [1,3,0,9,13,6,8,10,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step142684 : Forces 14 118 14 [1,3,0,9,0,6,8,10,13,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step102383 : Forces 14 118 13 [1,3,0,9,0,6,8,10,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step142681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142682⟩, True.intro⟩, step142683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59584 : Forces 14 118 12 [1,3,0,9,0,6,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102380⟩, True.intro⟩, step102381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102382⟩, True.intro⟩, step102383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59585 : Forces 14 118 12 [1,3,0,9,0,6,8,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32053 : Forces 14 118 11 [1,3,0,9,0,6,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59581⟩, True.intro⟩, step59582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59583⟩, step59584⟩, step59585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59586 : Forces 14 118 12 [1,3,0,9,0,6,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59587 : Forces 14 118 12 [1,3,11,9,0,6,8,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102384 : Forces 14 118 13 [1,3,0,9,11,6,8,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step102385 : Forces 14 118 13 [1,3,12,9,11,6,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step102386 : Forces 14 118 13 [1,3,0,9,11,6,8,12,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142685 : Forces 14 118 14 [1,3,0,9,11,6,8,0,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142686 : Forces 14 118 14 [1,3,13,9,11,6,8,0,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step142687 : Forces 14 118 14 [1,3,0,9,11,6,8,13,10,12,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142688 : Forces 14 118 14 [1,3,0,9,11,6,8,0,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102387 : Forces 14 118 13 [1,3,0,9,11,6,8,0,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142687⟩, True.intro⟩, True.intro⟩, step142688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102388 : Forces 14 118 13 [1,3,0,9,11,6,8,0,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59588 : Forces 14 118 12 [1,3,0,9,11,6,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102386⟩, True.intro⟩, step102387⟩, step102388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102389 : Forces 14 118 13 [1,3,0,9,0,6,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102390 : Forces 14 118 13 [1,3,12,9,0,6,8,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step102391 : Forces 14 118 13 [1,3,0,9,12,6,8,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142689 : Forces 14 118 14 [1,3,0,9,0,6,8,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142690 : Forces 14 118 14 [1,3,13,9,0,6,8,11,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step142691 : Forces 14 118 14 [1,3,0,9,13,6,8,11,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step142692 : Forces 14 118 14 [1,3,0,9,0,6,8,11,10,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step102392 : Forces 14 118 13 [1,3,0,9,0,6,8,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142690⟩, True.intro⟩, step142691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102393 : Forces 14 118 13 [1,3,0,9,0,6,8,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59589 : Forces 14 118 12 [1,3,0,9,0,6,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102390⟩, True.intro⟩, step102391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102392⟩, step102393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102394 : Forces 14 118 13 [1,3,0,9,0,6,8,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step102395 : Forces 14 118 13 [1,3,12,9,0,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step102396 : Forces 14 118 13 [1,3,0,9,12,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step142693 : Forces 14 118 14 [1,3,0,9,0,6,8,12,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142694 : Forces 14 118 14 [1,3,13,9,0,6,8,12,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step142695 : Forces 14 118 14 [1,3,0,9,13,6,8,12,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step142696 : Forces 14 118 14 [1,3,0,9,0,6,8,12,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102397 : Forces 14 118 13 [1,3,0,9,0,6,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step142693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142694⟩, True.intro⟩, step142695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142697 : Forces 14 118 14 [1,3,0,9,0,6,8,0,10,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142698 : Forces 14 118 14 [1,3,13,9,0,6,8,0,10,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142699 : Forces 14 118 14 [1,3,0,9,13,6,8,0,10,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step142700 : Forces 14 118 14 [1,3,0,9,0,6,8,13,10,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step102398 : Forces 14 118 13 [1,3,0,9,0,6,8,0,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step142697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142698⟩, True.intro⟩, step142699⟩, True.intro⟩, True.intro⟩, step142700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59590 : Forces 14 118 12 [1,3,0,9,0,6,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step102394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102395⟩, True.intro⟩, step102396⟩, True.intro⟩, True.intro⟩, step102397⟩, True.intro⟩, True.intro⟩, step102398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102399 : Forces 14 118 13 [1,3,0,9,0,6,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step102400 : Forces 14 118 13 [1,3,12,9,0,6,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102401 : Forces 14 118 13 [1,3,0,9,12,6,8,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step142701 : Forces 14 118 14 [1,3,0,9,0,6,8,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142702 : Forces 14 118 14 [1,3,13,9,0,6,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142703 : Forces 14 118 14 [1,3,0,9,13,6,8,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step142704 : Forces 14 118 14 [1,3,0,9,0,6,8,12,10,13,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step102402 : Forces 14 118 13 [1,3,0,9,0,6,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step142701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142702⟩, True.intro⟩, step142703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142705 : Forces 14 118 14 [1,3,0,9,0,6,8,0,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142706 : Forces 14 118 14 [1,3,13,9,0,6,8,0,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142707 : Forces 14 118 14 [1,3,0,9,13,6,8,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step142708 : Forces 14 118 14 [1,3,0,9,0,6,8,13,10,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step102403 : Forces 14 118 13 [1,3,0,9,0,6,8,0,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step142705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142706⟩, True.intro⟩, step142707⟩, True.intro⟩, True.intro⟩, step142708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59591 : Forces 14 118 12 [1,3,0,9,0,6,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step102399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102400⟩, True.intro⟩, step102401⟩, True.intro⟩, True.intro⟩, step102402⟩, True.intro⟩, step102403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32054 : Forces 14 118 11 [1,3,0,9,0,6,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59587⟩, True.intro⟩, step59588⟩, True.intro⟩, True.intro⟩, step59589⟩, True.intro⟩, step59590⟩, step59591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59592 : Forces 14 118 12 [1,3,0,9,0,6,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59593 : Forces 14 118 12 [1,3,11,9,0,6,8,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102404 : Forces 14 118 13 [1,3,0,9,11,6,8,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102405 : Forces 14 118 13 [1,3,12,9,11,6,8,0,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step102406 : Forces 14 118 13 [1,3,0,9,11,6,8,12,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142709 : Forces 14 118 14 [1,3,0,9,11,6,8,0,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142710 : Forces 14 118 14 [1,3,13,9,11,6,8,0,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step142711 : Forces 14 118 14 [1,3,0,9,11,6,8,13,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step142712 : Forces 14 118 14 [1,3,0,9,11,6,8,0,12,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102407 : Forces 14 118 13 [1,3,0,9,11,6,8,0,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142711⟩, True.intro⟩, True.intro⟩, step142712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102408 : Forces 14 118 13 [1,3,0,9,11,6,8,0,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59594 : Forces 14 118 12 [1,3,0,9,11,6,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102406⟩, step102407⟩, True.intro⟩, step102408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102409 : Forces 14 118 13 [1,3,0,9,0,6,8,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102410 : Forces 14 118 13 [1,3,12,9,0,6,8,11,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step142713 : Forces 14 118 14 [1,3,0,9,12,6,8,11,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142714 : Forces 14 118 14 [1,3,13,9,12,6,8,11,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step142715 : Forces 14 118 14 [1,3,0,9,12,6,8,11,13,10,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142716 : Forces 14 118 14 [1,3,0,9,12,6,8,11,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102411 : Forces 14 118 13 [1,3,0,9,12,6,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step142713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142715⟩, True.intro⟩, step142716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142717 : Forces 14 118 14 [1,3,0,9,0,6,8,11,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142718 : Forces 14 118 14 [1,3,13,9,0,6,8,11,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step142719 : Forces 14 118 14 [1,3,0,9,13,6,8,11,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step142720 : Forces 14 118 14 [1,3,0,9,0,6,8,11,12,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step102412 : Forces 14 118 13 [1,3,0,9,0,6,8,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142718⟩, True.intro⟩, step142719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102413 : Forces 14 118 13 [1,3,0,9,0,6,8,11,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59595 : Forces 14 118 12 [1,3,0,9,0,6,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102410⟩, True.intro⟩, step102411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102412⟩, True.intro⟩, step102413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102414 : Forces 14 118 13 [1,3,0,9,0,6,8,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step102415 : Forces 14 118 13 [1,3,12,9,0,6,8,0,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step102416 : Forces 14 118 13 [1,3,0,9,12,6,8,0,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step142721 : Forces 14 118 14 [1,3,0,9,0,6,8,12,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142722 : Forces 14 118 14 [1,3,13,9,0,6,8,12,11,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step176262 : Forces 14 118 16 [1,3,0,9,13,6,8,12,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step176263 : Forces 14 118 16 [1,3,15,9,13,6,8,12,11,10,0,5,2] [] Required := by
  refine collision 0 5 6 10 41 ?_
  decide +kernel

theorem step176264 : Forces 14 118 16 [1,3,0,9,13,6,8,12,11,10,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step165952 : Forces 14 118 15 [1,3,0,9,13,6,8,12,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step176262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142723 : Forces 14 118 14 [1,3,0,9,13,6,8,12,11,10,0,5,2] [] Required := by
  refine advance 5 7 ?_ step165952
  decide +kernel

theorem step142724 : Forces 14 118 14 [1,3,0,9,0,6,8,12,11,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102417 : Forces 14 118 13 [1,3,0,9,0,6,8,12,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step142721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142722⟩, True.intro⟩, step142723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102418 : Forces 14 118 13 [1,3,0,9,0,6,8,0,11,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59596 : Forces 14 118 12 [1,3,0,9,0,6,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step102414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102415⟩, True.intro⟩, step102416⟩, True.intro⟩, True.intro⟩, step102417⟩, True.intro⟩, True.intro⟩, step102418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59597 : Forces 14 118 12 [1,3,0,9,0,6,8,0,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step32055 : Forces 14 118 11 [1,3,0,9,0,6,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59593⟩, True.intro⟩, step59594⟩, True.intro⟩, True.intro⟩, step59595⟩, step59596⟩, True.intro⟩, step59597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59598 : Forces 14 118 12 [1,3,0,9,0,6,8,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59599 : Forces 14 118 12 [1,3,11,9,0,6,8,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step59600 : Forces 14 118 12 [1,3,0,9,11,6,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step102419 : Forces 14 118 13 [1,3,0,9,0,6,8,11,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102420 : Forces 14 118 13 [1,3,12,9,0,6,8,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step142725 : Forces 14 118 14 [1,3,0,9,12,6,8,11,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step142726 : Forces 14 118 14 [1,3,13,9,12,6,8,11,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182326 : Forces 14 118 17 [1,3,0,9,12,6,8,11,13,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182327 : Forces 14 118 17 [1,3,16,9,12,6,8,11,13,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182328 : Forces 14 118 17 [1,3,0,9,12,6,8,11,13,16,10,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step176265 : Forces 14 118 16 [1,3,0,9,12,6,8,11,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step182326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165953 : Forces 14 118 15 [1,3,0,9,12,6,8,11,13,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176265
  decide +kernel

theorem step142727 : Forces 14 118 14 [1,3,0,9,12,6,8,11,13,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step165953
  decide +kernel

theorem step142728 : Forces 14 118 14 [1,3,0,9,12,6,8,11,0,13,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5024318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step102421 : Forces 14 118 13 [1,3,0,9,12,6,8,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step142725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142727⟩, step142728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142729 : Forces 14 118 14 [1,3,0,9,0,6,8,11,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142730 : Forces 14 118 14 [1,3,13,9,0,6,8,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142731 : Forces 14 118 14 [1,3,0,9,13,6,8,11,12,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step142732 : Forces 14 118 14 [1,3,0,9,0,6,8,11,12,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step102422 : Forces 14 118 13 [1,3,0,9,0,6,8,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step142729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142730⟩, True.intro⟩, step142731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142733 : Forces 14 118 14 [1,3,0,9,0,6,8,11,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step142734 : Forces 14 118 14 [1,3,13,9,0,6,8,11,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142735 : Forces 14 118 14 [1,3,0,9,13,6,8,11,0,12,10,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step142736 : Forces 14 118 14 [1,3,0,9,0,6,8,11,13,12,10,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step102423 : Forces 14 118 13 [1,3,0,9,0,6,8,11,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step142733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142734⟩, True.intro⟩, step142735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59601 : Forces 14 118 12 [1,3,0,9,0,6,8,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step102419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102420⟩, True.intro⟩, step102421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102422⟩, step102423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102424 : Forces 14 118 13 [1,3,0,9,0,6,8,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step102425 : Forces 14 118 13 [1,3,12,9,0,6,8,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step142737 : Forces 14 118 14 [1,3,0,9,12,6,8,0,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142738 : Forces 14 118 14 [1,3,13,9,12,6,8,0,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142739 : Forces 14 118 14 [1,3,0,9,12,6,8,13,11,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step142740 : Forces 14 118 14 [1,3,0,9,12,6,8,0,11,13,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x4c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step102426 : Forces 14 118 13 [1,3,0,9,12,6,8,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step142737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142739⟩, True.intro⟩, step142740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142741 : Forces 14 118 14 [1,3,0,9,0,6,8,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142742 : Forces 14 118 14 [1,3,13,9,0,6,8,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182329 : Forces 14 118 17 [1,3,0,9,13,6,8,12,11,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182330 : Forces 14 118 17 [1,3,16,9,13,6,8,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182331 : Forces 14 118 17 [1,3,0,9,13,6,8,12,11,16,10,5,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step176266 : Forces 14 118 16 [1,3,0,9,13,6,8,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step182329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165954 : Forces 14 118 15 [1,3,0,9,13,6,8,12,11,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176266
  decide +kernel

theorem step142743 : Forces 14 118 14 [1,3,0,9,13,6,8,12,11,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step165954
  decide +kernel

theorem step142744 : Forces 14 118 14 [1,3,0,9,0,6,8,12,11,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step102427 : Forces 14 118 13 [1,3,0,9,0,6,8,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step142741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142742⟩, True.intro⟩, step142743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102428 : Forces 14 118 13 [1,3,0,9,0,6,8,0,11,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59602 : Forces 14 118 12 [1,3,0,9,0,6,8,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step102424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102425⟩, True.intro⟩, step102426⟩, True.intro⟩, True.intro⟩, step102427⟩, True.intro⟩, step102428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59603 : Forces 14 118 12 [1,3,0,9,0,6,8,0,0,11,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step32056 : Forces 14 118 11 [1,3,0,9,0,6,8,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59599⟩, True.intro⟩, step59600⟩, True.intro⟩, True.intro⟩, step59601⟩, step59602⟩, step59603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17386 : Forces 14 118 10 [1,3,0,9,0,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32051⟩, True.intro⟩, step32052⟩, True.intro⟩, True.intro⟩, step32053⟩, step32054⟩, step32055⟩, step32056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32057 : Forces 14 118 11 [1,3,0,0,9,6,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step32058 : Forces 14 118 11 [1,3,10,0,9,6,8,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step59604 : Forces 14 118 12 [1,3,0,10,9,6,8,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step59605 : Forces 14 118 12 [1,3,11,10,9,6,8,0,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step59606 : Forces 14 118 12 [1,3,0,10,9,6,8,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step102429 : Forces 14 118 13 [1,3,0,10,9,6,8,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step102430 : Forces 14 118 13 [1,3,12,10,9,6,8,0,11,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102431 : Forces 14 118 13 [1,3,0,10,9,6,8,12,11,0,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step102432 : Forces 14 118 13 [1,3,0,10,9,6,8,0,11,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102433 : Forces 14 118 13 [1,3,0,10,9,6,8,0,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59607 : Forces 14 118 12 [1,3,0,10,9,6,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102431⟩, True.intro⟩, step102432⟩, step102433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102434 : Forces 14 118 13 [1,3,0,10,9,6,8,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102435 : Forces 14 118 13 [1,3,12,10,9,6,8,0,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102436 : Forces 14 118 13 [1,3,0,10,9,6,8,12,0,11,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2),(667,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step102437 : Forces 14 118 13 [1,3,0,10,9,6,8,0,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102438 : Forces 14 118 13 [1,3,0,10,9,6,8,0,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59608 : Forces 14 118 12 [1,3,0,10,9,6,8,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102436⟩, step102437⟩, True.intro⟩, step102438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102439 : Forces 14 118 13 [1,3,0,10,9,6,8,0,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102440 : Forces 14 118 13 [1,3,12,10,9,6,8,0,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102441 : Forces 14 118 13 [1,3,0,10,9,6,8,12,0,0,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step142745 : Forces 14 118 14 [1,3,0,10,9,6,8,0,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142746 : Forces 14 118 14 [1,3,13,10,9,6,8,0,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142747 : Forces 14 118 14 [1,3,0,10,9,6,8,13,12,0,11,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step142748 : Forces 14 118 14 [1,3,0,10,9,6,8,0,12,13,11,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step102442 : Forces 14 118 13 [1,3,0,10,9,6,8,0,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step142745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142747⟩, True.intro⟩, step142748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102443 : Forces 14 118 13 [1,3,0,10,9,6,8,0,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step59609 : Forces 14 118 12 [1,3,0,10,9,6,8,0,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step102439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102441⟩, step102442⟩, step102443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32059 : Forces 14 118 11 [1,3,0,10,9,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59606⟩, step59607⟩, step59608⟩, step59609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59610 : Forces 14 118 12 [1,3,0,0,9,6,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step59611 : Forces 14 118 12 [1,3,11,0,9,6,8,10,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step59612 : Forces 14 118 12 [1,3,0,11,9,6,8,10,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step102444 : Forces 14 118 13 [1,3,0,0,9,6,8,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102445 : Forces 14 118 13 [1,3,12,0,9,6,8,10,11,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102446 : Forces 14 118 13 [1,3,0,12,9,6,8,10,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step102447 : Forces 14 118 13 [1,3,0,0,9,6,8,10,11,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102448 : Forces 14 118 13 [1,3,0,0,9,6,8,10,11,0,12,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step59613 : Forces 14 118 12 [1,3,0,0,9,6,8,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102445⟩, step102446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102447⟩, step102448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102449 : Forces 14 118 13 [1,3,0,0,9,6,8,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102450 : Forces 14 118 13 [1,3,12,0,9,6,8,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102451 : Forces 14 118 13 [1,3,0,12,9,6,8,10,0,11,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab51b2d2814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2),(667,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step102452 : Forces 14 118 13 [1,3,0,0,9,6,8,10,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102453 : Forces 14 118 13 [1,3,0,0,9,6,8,10,0,11,12,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step59614 : Forces 14 118 12 [1,3,0,0,9,6,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102450⟩, step102451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102452⟩, True.intro⟩, step102453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59615 : Forces 14 118 12 [1,3,0,0,9,6,8,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32060 : Forces 14 118 11 [1,3,0,0,9,6,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59611⟩, step59612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59613⟩, step59614⟩, step59615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59616 : Forces 14 118 12 [1,3,0,0,9,6,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step59617 : Forces 14 118 12 [1,3,11,0,9,6,8,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102454 : Forces 14 118 13 [1,3,0,11,9,6,8,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step102455 : Forces 14 118 13 [1,3,12,11,9,6,8,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step102456 : Forces 14 118 13 [1,3,0,11,9,6,8,12,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142749 : Forces 14 118 14 [1,3,0,11,9,6,8,0,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142750 : Forces 14 118 14 [1,3,13,11,9,6,8,0,10,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step142751 : Forces 14 118 14 [1,3,0,11,9,6,8,13,10,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step142752 : Forces 14 118 14 [1,3,0,11,9,6,8,0,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102457 : Forces 14 118 13 [1,3,0,11,9,6,8,0,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142751⟩, True.intro⟩, True.intro⟩, step142752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142753 : Forces 14 118 14 [1,3,0,11,9,6,8,0,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142754 : Forces 14 118 14 [1,3,13,11,9,6,8,0,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142755 : Forces 14 118 14 [1,3,0,11,9,6,8,13,10,0,12,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step142756 : Forces 14 118 14 [1,3,0,11,9,6,8,0,10,13,12,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102458 : Forces 14 118 13 [1,3,0,11,9,6,8,0,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step142753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142755⟩, True.intro⟩, step142756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59618 : Forces 14 118 12 [1,3,0,11,9,6,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102456⟩, True.intro⟩, step102457⟩, step102458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102459 : Forces 14 118 13 [1,3,0,0,9,6,8,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102460 : Forces 14 118 13 [1,3,12,0,9,6,8,11,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102461 : Forces 14 118 13 [1,3,0,12,9,6,8,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142757 : Forces 14 118 14 [1,3,0,0,9,6,8,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142758 : Forces 14 118 14 [1,3,13,0,9,6,8,11,10,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a088e41862083102),(5,p 0xc5ac2108)] ?_
  decide +kernel

theorem step142759 : Forces 14 118 14 [1,3,0,13,9,6,8,11,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step142760 : Forces 14 118 14 [1,3,0,0,9,6,8,11,10,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step102462 : Forces 14 118 13 [1,3,0,0,9,6,8,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142758⟩, step142759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102463 : Forces 14 118 13 [1,3,0,0,9,6,8,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59619 : Forces 14 118 12 [1,3,0,0,9,6,8,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102460⟩, step102461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102462⟩, step102463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102464 : Forces 14 118 13 [1,3,0,0,9,6,8,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102465 : Forces 14 118 13 [1,3,12,0,9,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102466 : Forces 14 118 13 [1,3,0,12,9,6,8,0,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step142761 : Forces 14 118 14 [1,3,0,0,9,6,8,12,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step186558 : Forces 14 118 19 [1,3,13,0,9,6,8,12,10,11,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186559 : Forces 14 118 19 [1,3,13,18,9,6,8,12,10,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step186560 : Forces 14 118 19 [1,3,13,0,9,6,8,12,10,11,18,5,2] [] Required := by
  refine collision 4 7 10 12 23 ?_
  decide +kernel

theorem step185488 : Forces 14 118 18 [1,3,13,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step186558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182332 : Forces 14 118 17 [1,3,13,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step185488
  decide +kernel

theorem step176267 : Forces 14 118 16 [1,3,13,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step182332
  decide +kernel

theorem step165955 : Forces 14 118 15 [1,3,13,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step176267
  decide +kernel

theorem step142762 : Forces 14 118 14 [1,3,13,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine advance 5 7 ?_ step165955
  decide +kernel

theorem step142763 : Forces 14 118 14 [1,3,0,13,9,6,8,12,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step142764 : Forces 14 118 14 [1,3,0,0,9,6,8,12,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102467 : Forces 14 118 13 [1,3,0,0,9,6,8,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step142761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142762⟩, step142763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102468 : Forces 14 118 13 [1,3,0,0,9,6,8,0,10,11,12,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step59620 : Forces 14 118 12 [1,3,0,0,9,6,8,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step102464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102465⟩, step102466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102467⟩, True.intro⟩, True.intro⟩, step102468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102469 : Forces 14 118 13 [1,3,0,0,9,6,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step102470 : Forces 14 118 13 [1,3,12,0,9,6,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step142765 : Forces 14 118 14 [1,3,0,12,9,6,8,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142766 : Forces 14 118 14 [1,3,13,12,9,6,8,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142767 : Forces 14 118 14 [1,3,0,12,9,6,8,13,10,0,11,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step142768 : Forces 14 118 14 [1,3,0,12,9,6,8,0,10,13,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step102471 : Forces 14 118 13 [1,3,0,12,9,6,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step142765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142767⟩, True.intro⟩, step142768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102472 : Forces 14 118 13 [1,3,0,0,9,6,8,12,10,0,11,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step102473 : Forces 14 118 13 [1,3,0,0,9,6,8,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step59621 : Forces 14 118 12 [1,3,0,0,9,6,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step102469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102470⟩, step102471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102472⟩, True.intro⟩, step102473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32061 : Forces 14 118 11 [1,3,0,0,9,6,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59617⟩, step59618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59619⟩, True.intro⟩, step59620⟩, step59621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59622 : Forces 14 118 12 [1,3,0,0,9,6,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step59623 : Forces 14 118 12 [1,3,11,0,9,6,8,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102474 : Forces 14 118 13 [1,3,0,11,9,6,8,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102475 : Forces 14 118 13 [1,3,12,11,9,6,8,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step102476 : Forces 14 118 13 [1,3,0,11,9,6,8,12,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142769 : Forces 14 118 14 [1,3,0,11,9,6,8,0,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142770 : Forces 14 118 14 [1,3,13,11,9,6,8,0,12,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step142771 : Forces 14 118 14 [1,3,0,11,9,6,8,13,12,10,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142772 : Forces 14 118 14 [1,3,0,11,9,6,8,0,12,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102477 : Forces 14 118 13 [1,3,0,11,9,6,8,0,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142771⟩, True.intro⟩, True.intro⟩, step142772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102478 : Forces 14 118 13 [1,3,0,11,9,6,8,0,0,10,12,5,2] [] Required := by
  refine priced 10000 [(833,p 0x174c841c420c24418820c2),(1667,p 0x154c841c420c1c318818c2)] ?_
  decide +kernel

theorem step59624 : Forces 14 118 12 [1,3,0,11,9,6,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102476⟩, step102477⟩, True.intro⟩, step102478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102479 : Forces 14 118 13 [1,3,0,0,9,6,8,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102480 : Forces 14 118 13 [1,3,12,0,9,6,8,11,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step142773 : Forces 14 118 14 [1,3,0,12,9,6,8,11,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142774 : Forces 14 118 14 [1,3,13,12,9,6,8,11,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step142775 : Forces 14 118 14 [1,3,0,12,9,6,8,11,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step142776 : Forces 14 118 14 [1,3,0,12,9,6,8,11,0,10,13,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step102481 : Forces 14 118 13 [1,3,0,12,9,6,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step142773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142775⟩, True.intro⟩, step142776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102482 : Forces 14 118 13 [1,3,0,0,9,6,8,11,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step102483 : Forces 14 118 13 [1,3,0,0,9,6,8,11,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59625 : Forces 14 118 12 [1,3,0,0,9,6,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102480⟩, step102481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102482⟩, True.intro⟩, step102483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102484 : Forces 14 118 13 [1,3,0,0,9,6,8,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102485 : Forces 14 118 13 [1,3,12,0,9,6,8,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102486 : Forces 14 118 13 [1,3,0,12,9,6,8,0,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102487 : Forces 14 118 13 [1,3,0,0,9,6,8,12,11,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step142777 : Forces 14 118 14 [1,3,0,0,9,6,8,0,11,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step142778 : Forces 14 118 14 [1,3,13,0,9,6,8,0,11,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142779 : Forces 14 118 14 [1,3,0,13,9,6,8,0,11,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step142780 : Forces 14 118 14 [1,3,0,0,9,6,8,13,11,10,12,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step102488 : Forces 14 118 13 [1,3,0,0,9,6,8,0,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step142777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142778⟩, step142779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59626 : Forces 14 118 12 [1,3,0,0,9,6,8,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step102484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102485⟩, step102486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102487⟩, True.intro⟩, True.intro⟩, step102488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59627 : Forces 14 118 12 [1,3,0,0,9,6,8,0,0,10,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32062 : Forces 14 118 11 [1,3,0,0,9,6,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59623⟩, step59624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59625⟩, step59626⟩, True.intro⟩, step59627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32063 : Forces 14 118 11 [1,3,0,0,9,6,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step17387 : Forces 14 118 10 [1,3,0,0,9,6,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32058⟩, step32059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32060⟩, step32061⟩, step32062⟩, step32063⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
