import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32092 : Forces 14 118 11 [1,3,0,9,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step32093 : Forces 14 118 11 [1,3,10,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step59718 : Forces 14 118 12 [1,3,0,9,10,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step59719 : Forces 14 118 12 [1,3,11,9,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step59720 : Forces 14 118 12 [1,3,0,9,10,6,11,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step59721 : Forces 14 118 12 [1,3,0,9,10,6,0,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step102666 : Forces 14 118 13 [1,3,0,9,10,6,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102667 : Forces 14 118 13 [1,3,12,9,10,6,0,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step142991 : Forces 14 118 14 [1,3,0,9,10,6,12,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142992 : Forces 14 118 14 [1,3,13,9,10,6,12,8,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step142993 : Forces 14 118 14 [1,3,0,9,10,6,12,8,13,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142994 : Forces 14 118 14 [1,3,0,9,10,6,12,8,0,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102668 : Forces 14 118 13 [1,3,0,9,10,6,12,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step142991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142993⟩, True.intro⟩, step142994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102669 : Forces 14 118 13 [1,3,0,9,10,6,0,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step102670 : Forces 14 118 13 [1,3,0,9,10,6,0,8,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59722 : Forces 14 118 12 [1,3,0,9,10,6,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102668⟩, True.intro⟩, step102669⟩, True.intro⟩, step102670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59723 : Forces 14 118 12 [1,3,0,9,10,6,0,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32094 : Forces 14 118 11 [1,3,0,9,10,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59720⟩, True.intro⟩, step59721⟩, step59722⟩, step59723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59724 : Forces 14 118 12 [1,3,0,9,0,6,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step59725 : Forces 14 118 12 [1,3,11,9,0,6,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step102671 : Forces 14 118 13 [1,3,0,9,11,6,10,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step102672 : Forces 14 118 13 [1,3,12,9,11,6,10,8,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step102673 : Forces 14 118 13 [1,3,0,9,11,6,10,8,12,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142995 : Forces 14 118 14 [1,3,0,9,11,6,10,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142996 : Forces 14 118 14 [1,3,13,9,11,6,10,8,0,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142997 : Forces 14 118 14 [1,3,0,9,11,6,10,8,13,12,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142998 : Forces 14 118 14 [1,3,0,9,11,6,10,8,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102674 : Forces 14 118 13 [1,3,0,9,11,6,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step142995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142997⟩, True.intro⟩, step142998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102675 : Forces 14 118 13 [1,3,0,9,11,6,10,8,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59726 : Forces 14 118 12 [1,3,0,9,11,6,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step102671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102673⟩, step102674⟩, step102675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102676 : Forces 14 118 13 [1,3,0,9,0,6,10,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102677 : Forces 14 118 13 [1,3,12,9,0,6,10,8,11,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step102678 : Forces 14 118 13 [1,3,0,9,12,6,10,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step142999 : Forces 14 118 14 [1,3,0,9,0,6,10,8,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143000 : Forces 14 118 14 [1,3,13,9,0,6,10,8,11,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143001 : Forces 14 118 14 [1,3,0,9,13,6,10,8,11,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143002 : Forces 14 118 14 [1,3,0,9,0,6,10,8,11,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102679 : Forces 14 118 13 [1,3,0,9,0,6,10,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step142999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143000⟩, True.intro⟩, step143001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102680 : Forces 14 118 13 [1,3,0,9,0,6,10,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59727 : Forces 14 118 12 [1,3,0,9,0,6,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102677⟩, True.intro⟩, step102678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102679⟩, step102680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102681 : Forces 14 118 13 [1,3,0,9,0,6,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102682 : Forces 14 118 13 [1,3,12,9,0,6,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step102683 : Forces 14 118 13 [1,3,0,9,12,6,10,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step143003 : Forces 14 118 14 [1,3,0,9,0,6,10,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143004 : Forces 14 118 14 [1,3,13,9,0,6,10,8,12,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143005 : Forces 14 118 14 [1,3,0,9,13,6,10,8,12,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143006 : Forces 14 118 14 [1,3,0,9,0,6,10,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102684 : Forces 14 118 13 [1,3,0,9,0,6,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step143003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143004⟩, True.intro⟩, step143005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143007 : Forces 14 118 14 [1,3,0,9,0,6,10,8,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step143008 : Forces 14 118 14 [1,3,13,9,0,6,10,8,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143009 : Forces 14 118 14 [1,3,0,9,13,6,10,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step143010 : Forces 14 118 14 [1,3,0,9,0,6,10,8,13,11,12,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step102685 : Forces 14 118 13 [1,3,0,9,0,6,10,8,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step143007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143008⟩, True.intro⟩, step143009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59728 : Forces 14 118 12 [1,3,0,9,0,6,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102682⟩, True.intro⟩, step102683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102684⟩, True.intro⟩, step102685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59729 : Forces 14 118 12 [1,3,0,9,0,6,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32095 : Forces 14 118 11 [1,3,0,9,0,6,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59725⟩, True.intro⟩, step59726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59727⟩, step59728⟩, step59729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59730 : Forces 14 118 12 [1,3,0,9,0,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step59731 : Forces 14 118 12 [1,3,11,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step102686 : Forces 14 118 13 [1,3,0,9,11,6,0,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step102687 : Forces 14 118 13 [1,3,12,9,11,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step102688 : Forces 14 118 13 [1,3,0,9,11,6,12,8,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step102689 : Forces 14 118 13 [1,3,0,9,11,6,0,8,10,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step102690 : Forces 14 118 13 [1,3,0,9,11,6,0,8,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59732 : Forces 14 118 12 [1,3,0,9,11,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102688⟩, True.intro⟩, True.intro⟩, step102689⟩, step102690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102691 : Forces 14 118 13 [1,3,0,9,0,6,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102692 : Forces 14 118 13 [1,3,12,9,0,6,11,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step102693 : Forces 14 118 13 [1,3,0,9,12,6,11,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step143011 : Forces 14 118 14 [1,3,0,9,0,6,11,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143012 : Forces 14 118 14 [1,3,13,9,0,6,11,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step143013 : Forces 14 118 14 [1,3,0,9,13,6,11,8,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step143014 : Forces 14 118 14 [1,3,0,9,0,6,11,8,10,12,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step102694 : Forces 14 118 13 [1,3,0,9,0,6,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step143011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143012⟩, True.intro⟩, step143013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102695 : Forces 14 118 13 [1,3,0,9,0,6,11,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59733 : Forces 14 118 12 [1,3,0,9,0,6,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102692⟩, True.intro⟩, step102693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102694⟩, step102695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102696 : Forces 14 118 13 [1,3,0,9,0,6,0,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step102697 : Forces 14 118 13 [1,3,12,9,0,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step102698 : Forces 14 118 13 [1,3,0,9,12,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102699 : Forces 14 118 13 [1,3,0,9,0,6,12,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step143015 : Forces 14 118 14 [1,3,0,9,0,6,0,8,10,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step143016 : Forces 14 118 14 [1,3,13,9,0,6,0,8,10,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143017 : Forces 14 118 14 [1,3,0,9,13,6,0,8,10,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step143018 : Forces 14 118 14 [1,3,0,9,0,6,13,8,10,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step102700 : Forces 14 118 13 [1,3,0,9,0,6,0,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step143015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143016⟩, True.intro⟩, step143017⟩, True.intro⟩, step143018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59734 : Forces 14 118 12 [1,3,0,9,0,6,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step102696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102697⟩, True.intro⟩, step102698⟩, True.intro⟩, step102699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59735 : Forces 14 118 12 [1,3,0,9,0,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32096 : Forces 14 118 11 [1,3,0,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59731⟩, True.intro⟩, step59732⟩, True.intro⟩, step59733⟩, True.intro⟩, True.intro⟩, step59734⟩, step59735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59736 : Forces 14 118 12 [1,3,0,9,0,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step59737 : Forces 14 118 12 [1,3,11,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step102701 : Forces 14 118 13 [1,3,0,9,11,6,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102702 : Forces 14 118 13 [1,3,12,9,11,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step102703 : Forces 14 118 13 [1,3,0,9,11,6,12,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step102704 : Forces 14 118 13 [1,3,0,9,11,6,0,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step102705 : Forces 14 118 13 [1,3,0,9,11,6,0,8,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59738 : Forces 14 118 12 [1,3,0,9,11,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102703⟩, True.intro⟩, step102704⟩, True.intro⟩, step102705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102706 : Forces 14 118 13 [1,3,0,9,0,6,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102707 : Forces 14 118 13 [1,3,12,9,0,6,11,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step143019 : Forces 14 118 14 [1,3,0,9,12,6,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143020 : Forces 14 118 14 [1,3,13,9,12,6,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step143021 : Forces 14 118 14 [1,3,0,9,12,6,11,8,13,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143022 : Forces 14 118 14 [1,3,0,9,12,6,11,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102708 : Forces 14 118 13 [1,3,0,9,12,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step143019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143021⟩, True.intro⟩, step143022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143023 : Forces 14 118 14 [1,3,0,9,0,6,11,8,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143024 : Forces 14 118 14 [1,3,13,9,0,6,11,8,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step143025 : Forces 14 118 14 [1,3,0,9,13,6,11,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step143026 : Forces 14 118 14 [1,3,0,9,0,6,11,8,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102709 : Forces 14 118 13 [1,3,0,9,0,6,11,8,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step143023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143024⟩, True.intro⟩, step143025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102710 : Forces 14 118 13 [1,3,0,9,0,6,11,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59739 : Forces 14 118 12 [1,3,0,9,0,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102707⟩, True.intro⟩, step102708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102709⟩, True.intro⟩, step102710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102711 : Forces 14 118 13 [1,3,0,9,0,6,0,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step102712 : Forces 14 118 13 [1,3,12,9,0,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step102713 : Forces 14 118 13 [1,3,0,9,12,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step143027 : Forces 14 118 14 [1,3,0,9,0,6,12,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143028 : Forces 14 118 14 [1,3,13,9,0,6,12,8,11,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step143029 : Forces 14 118 14 [1,3,0,9,13,6,12,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143030 : Forces 14 118 14 [1,3,0,9,0,6,12,8,11,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102714 : Forces 14 118 13 [1,3,0,9,0,6,12,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step143027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143028⟩, True.intro⟩, step143029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102715 : Forces 14 118 13 [1,3,0,9,0,6,0,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59740 : Forces 14 118 12 [1,3,0,9,0,6,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step102711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102712⟩, True.intro⟩, step102713⟩, True.intro⟩, step102714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102716 : Forces 14 118 13 [1,3,0,9,0,6,0,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step102717 : Forces 14 118 13 [1,3,12,9,0,6,0,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102718 : Forces 14 118 13 [1,3,0,9,12,6,0,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step102719 : Forces 14 118 13 [1,3,0,9,0,6,12,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step143031 : Forces 14 118 14 [1,3,0,9,0,6,0,8,12,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step143032 : Forces 14 118 14 [1,3,13,9,0,6,0,8,12,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143033 : Forces 14 118 14 [1,3,0,9,13,6,0,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step143034 : Forces 14 118 14 [1,3,0,9,0,6,13,8,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step102720 : Forces 14 118 13 [1,3,0,9,0,6,0,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step143031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143032⟩, True.intro⟩, step143033⟩, True.intro⟩, step143034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59741 : Forces 14 118 12 [1,3,0,9,0,6,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step102716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102717⟩, True.intro⟩, step102718⟩, True.intro⟩, step102719⟩, True.intro⟩, step102720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32097 : Forces 14 118 11 [1,3,0,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59737⟩, True.intro⟩, step59738⟩, True.intro⟩, step59739⟩, True.intro⟩, step59740⟩, True.intro⟩, step59741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59742 : Forces 14 118 12 [1,3,0,9,0,6,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step59743 : Forces 14 118 12 [1,3,11,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step59744 : Forces 14 118 12 [1,3,0,9,11,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step59745 : Forces 14 118 12 [1,3,0,9,0,6,11,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step102721 : Forces 14 118 13 [1,3,0,9,0,6,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step102722 : Forces 14 118 13 [1,3,12,9,0,6,0,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step143035 : Forces 14 118 14 [1,3,0,9,12,6,0,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143036 : Forces 14 118 14 [1,3,13,9,12,6,0,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step143037 : Forces 14 118 14 [1,3,0,9,12,6,13,8,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step165974 : Forces 14 118 15 [1,3,0,9,12,6,0,8,11,13,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step165975 : Forces 14 118 15 [1,3,14,9,12,6,0,8,11,13,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165976 : Forces 14 118 15 [1,3,0,9,12,6,14,8,11,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step143038 : Forces 14 118 14 [1,3,0,9,12,6,0,8,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step165974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102723 : Forces 14 118 13 [1,3,0,9,12,6,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step143035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143037⟩, True.intro⟩, True.intro⟩, step143038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143039 : Forces 14 118 14 [1,3,0,9,0,6,12,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143040 : Forces 14 118 14 [1,3,13,9,0,6,12,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step143041 : Forces 14 118 14 [1,3,0,9,13,6,12,8,11,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step165977 : Forces 14 118 15 [1,3,0,9,0,6,12,8,11,13,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step165978 : Forces 14 118 15 [1,3,14,9,0,6,12,8,11,13,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165979 : Forces 14 118 15 [1,3,0,9,14,6,12,8,11,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step143042 : Forces 14 118 14 [1,3,0,9,0,6,12,8,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step165977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165978⟩, True.intro⟩, step165979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102724 : Forces 14 118 13 [1,3,0,9,0,6,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step143039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143040⟩, True.intro⟩, step143041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143043 : Forces 14 118 14 [1,3,0,9,0,6,0,8,11,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step143044 : Forces 14 118 14 [1,3,13,9,0,6,0,8,11,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step143045 : Forces 14 118 14 [1,3,0,9,13,6,0,8,11,12,10,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step143046 : Forces 14 118 14 [1,3,0,9,0,6,13,8,11,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step102725 : Forces 14 118 13 [1,3,0,9,0,6,0,8,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step143043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143044⟩, True.intro⟩, step143045⟩, True.intro⟩, step143046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59746 : Forces 14 118 12 [1,3,0,9,0,6,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step102721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102722⟩, True.intro⟩, step102723⟩, True.intro⟩, step102724⟩, True.intro⟩, True.intro⟩, step102725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102726 : Forces 14 118 13 [1,3,0,9,0,6,0,8,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step102727 : Forces 14 118 13 [1,3,12,9,0,6,0,8,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step102728 : Forces 14 118 13 [1,3,0,9,12,6,0,8,0,11,10,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step102729 : Forces 14 118 13 [1,3,0,9,0,6,12,8,0,11,10,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step143047 : Forces 14 118 14 [1,3,0,9,0,6,0,8,12,11,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step143048 : Forces 14 118 14 [1,3,13,9,0,6,0,8,12,11,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step143049 : Forces 14 118 14 [1,3,0,9,13,6,0,8,12,11,10,5,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step143050 : Forces 14 118 14 [1,3,0,9,0,6,13,8,12,11,10,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step102730 : Forces 14 118 13 [1,3,0,9,0,6,0,8,12,11,10,5,2] [] Required := by
  refine splitGap ?_ step143047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143048⟩, True.intro⟩, step143049⟩, True.intro⟩, step143050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59747 : Forces 14 118 12 [1,3,0,9,0,6,0,8,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step102726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102727⟩, True.intro⟩, step102728⟩, True.intro⟩, step102729⟩, True.intro⟩, step102730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32098 : Forces 14 118 11 [1,3,0,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59743⟩, True.intro⟩, step59744⟩, True.intro⟩, step59745⟩, True.intro⟩, step59746⟩, step59747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17394 : Forces 14 118 10 [1,3,0,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32093⟩, True.intro⟩, step32094⟩, True.intro⟩, step32095⟩, True.intro⟩, step32096⟩, step32097⟩, step32098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32099 : Forces 14 118 11 [1,3,0,0,9,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step32100 : Forces 14 118 11 [1,3,10,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step59748 : Forces 14 118 12 [1,3,0,10,9,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step59749 : Forces 14 118 12 [1,3,11,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59750 : Forces 14 118 12 [1,3,0,10,9,6,11,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step59751 : Forces 14 118 12 [1,3,0,10,9,6,0,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step102731 : Forces 14 118 13 [1,3,0,10,9,6,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102732 : Forces 14 118 13 [1,3,12,10,9,6,0,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143051 : Forces 14 118 14 [1,3,0,10,9,6,12,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143052 : Forces 14 118 14 [1,3,13,10,9,6,12,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step143053 : Forces 14 118 14 [1,3,0,10,9,6,12,8,13,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143054 : Forces 14 118 14 [1,3,0,10,9,6,12,8,0,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102733 : Forces 14 118 13 [1,3,0,10,9,6,12,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step143051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143053⟩, True.intro⟩, step143054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102734 : Forces 14 118 13 [1,3,0,10,9,6,0,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step102735 : Forces 14 118 13 [1,3,0,10,9,6,0,8,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59752 : Forces 14 118 12 [1,3,0,10,9,6,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102733⟩, True.intro⟩, step102734⟩, True.intro⟩, step102735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102736 : Forces 14 118 13 [1,3,0,10,9,6,0,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102737 : Forces 14 118 13 [1,3,12,10,9,6,0,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102738 : Forces 14 118 13 [1,3,0,10,9,6,12,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step143055 : Forces 14 118 14 [1,3,0,10,9,6,0,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step143056 : Forces 14 118 14 [1,3,13,10,9,6,0,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143057 : Forces 14 118 14 [1,3,0,10,9,6,13,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step143058 : Forces 14 118 14 [1,3,0,10,9,6,0,8,12,13,11,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step102739 : Forces 14 118 13 [1,3,0,10,9,6,0,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step143055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143057⟩, True.intro⟩, True.intro⟩, step143058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143059 : Forces 14 118 14 [1,3,0,10,9,6,0,8,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143060 : Forces 14 118 14 [1,3,13,10,9,6,0,8,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143061 : Forces 14 118 14 [1,3,0,10,9,6,13,8,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step143062 : Forces 14 118 14 [1,3,0,10,9,6,0,8,13,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step102740 : Forces 14 118 13 [1,3,0,10,9,6,0,8,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step143059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143061⟩, True.intro⟩, step143062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59753 : Forces 14 118 12 [1,3,0,10,9,6,0,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step102736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102738⟩, True.intro⟩, step102739⟩, step102740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32101 : Forces 14 118 11 [1,3,0,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59750⟩, True.intro⟩, step59751⟩, step59752⟩, step59753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59754 : Forces 14 118 12 [1,3,0,0,9,6,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step59755 : Forces 14 118 12 [1,3,11,0,9,6,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step102741 : Forces 14 118 13 [1,3,0,11,9,6,10,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step102742 : Forces 14 118 13 [1,3,12,11,9,6,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step102743 : Forces 14 118 13 [1,3,0,11,9,6,10,8,12,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step143063 : Forces 14 118 14 [1,3,0,11,9,6,10,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143064 : Forces 14 118 14 [1,3,13,11,9,6,10,8,0,12,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step143065 : Forces 14 118 14 [1,3,0,11,9,6,10,8,13,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step143066 : Forces 14 118 14 [1,3,0,11,9,6,10,8,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102744 : Forces 14 118 13 [1,3,0,11,9,6,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step143063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143065⟩, True.intro⟩, step143066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143067 : Forces 14 118 14 [1,3,0,11,9,6,10,8,0,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step143068 : Forces 14 118 14 [1,3,13,11,9,6,10,8,0,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step165980 : Forces 14 118 15 [1,3,0,11,9,6,10,8,13,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165981 : Forces 14 118 15 [1,3,14,11,9,6,10,8,13,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step165982 : Forces 14 118 15 [1,3,0,11,9,6,10,8,13,14,12,5,2] [] Required := by
  refine collision 4 8 9 13 33 ?_
  decide +kernel

theorem step143069 : Forces 14 118 14 [1,3,0,11,9,6,10,8,13,0,12,5,2] [] Required := by
  refine splitGap ?_ step165980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143070 : Forces 14 118 14 [1,3,0,11,9,6,10,8,0,13,12,5,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step102745 : Forces 14 118 13 [1,3,0,11,9,6,10,8,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step143067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143069⟩, step143070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59756 : Forces 14 118 12 [1,3,0,11,9,6,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step102741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102743⟩, step102744⟩, step102745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102746 : Forces 14 118 13 [1,3,0,0,9,6,10,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102747 : Forces 14 118 13 [1,3,12,0,9,6,10,8,11,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step102748 : Forces 14 118 13 [1,3,0,12,9,6,10,8,11,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step143071 : Forces 14 118 14 [1,3,0,0,9,6,10,8,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143072 : Forces 14 118 14 [1,3,13,0,9,6,10,8,11,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143073 : Forces 14 118 14 [1,3,0,13,9,6,10,8,11,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step143074 : Forces 14 118 14 [1,3,0,0,9,6,10,8,11,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102749 : Forces 14 118 13 [1,3,0,0,9,6,10,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step143071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143072⟩, step143073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102750 : Forces 14 118 13 [1,3,0,0,9,6,10,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59757 : Forces 14 118 12 [1,3,0,0,9,6,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102747⟩, step102748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102749⟩, step102750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102751 : Forces 14 118 13 [1,3,0,0,9,6,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102752 : Forces 14 118 13 [1,3,12,0,9,6,10,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143075 : Forces 14 118 14 [1,3,0,12,9,6,10,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143076 : Forces 14 118 14 [1,3,13,12,9,6,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143077 : Forces 14 118 14 [1,3,0,12,9,6,10,8,13,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step143078 : Forces 14 118 14 [1,3,0,12,9,6,10,8,0,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102753 : Forces 14 118 13 [1,3,0,12,9,6,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step143075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143077⟩, True.intro⟩, step143078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143079 : Forces 14 118 14 [1,3,0,0,9,6,10,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143080 : Forces 14 118 14 [1,3,13,0,9,6,10,8,12,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143081 : Forces 14 118 14 [1,3,0,13,9,6,10,8,12,11,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step143082 : Forces 14 118 14 [1,3,0,0,9,6,10,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102754 : Forces 14 118 13 [1,3,0,0,9,6,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step143079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143080⟩, step143081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102755 : Forces 14 118 13 [1,3,0,0,9,6,10,8,0,11,12,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step59758 : Forces 14 118 12 [1,3,0,0,9,6,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102752⟩, step102753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102754⟩, True.intro⟩, step102755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59759 : Forces 14 118 12 [1,3,0,0,9,6,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32102 : Forces 14 118 11 [1,3,0,0,9,6,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59755⟩, step59756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59757⟩, step59758⟩, step59759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59760 : Forces 14 118 12 [1,3,0,0,9,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step59761 : Forces 14 118 12 [1,3,11,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59762 : Forces 14 118 12 [1,3,0,11,9,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step102756 : Forces 14 118 13 [1,3,0,0,9,6,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102757 : Forces 14 118 13 [1,3,12,0,9,6,11,8,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102758 : Forces 14 118 13 [1,3,0,12,9,6,11,8,10,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step143083 : Forces 14 118 14 [1,3,0,0,9,6,11,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143084 : Forces 14 118 14 [1,3,13,0,9,6,11,8,10,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143085 : Forces 14 118 14 [1,3,0,13,9,6,11,8,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step143086 : Forces 14 118 14 [1,3,0,0,9,6,11,8,10,12,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step102759 : Forces 14 118 13 [1,3,0,0,9,6,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step143083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143084⟩, step143085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102760 : Forces 14 118 13 [1,3,0,0,9,6,11,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59763 : Forces 14 118 12 [1,3,0,0,9,6,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102757⟩, step102758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102759⟩, step102760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102761 : Forces 14 118 13 [1,3,0,0,9,6,0,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step102762 : Forces 14 118 13 [1,3,12,0,9,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102763 : Forces 14 118 13 [1,3,0,12,9,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102764 : Forces 14 118 13 [1,3,0,0,9,6,12,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step143087 : Forces 14 118 14 [1,3,0,0,9,6,0,8,10,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step143088 : Forces 14 118 14 [1,3,13,0,9,6,0,8,10,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143089 : Forces 14 118 14 [1,3,0,13,9,6,0,8,10,11,12,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step143090 : Forces 14 118 14 [1,3,0,0,9,6,13,8,10,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step102765 : Forces 14 118 13 [1,3,0,0,9,6,0,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step143087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143088⟩, step143089⟩, True.intro⟩, True.intro⟩, step143090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59764 : Forces 14 118 12 [1,3,0,0,9,6,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step102761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102762⟩, step102763⟩, True.intro⟩, True.intro⟩, step102764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59765 : Forces 14 118 12 [1,3,0,0,9,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32103 : Forces 14 118 11 [1,3,0,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59761⟩, step59762⟩, True.intro⟩, True.intro⟩, step59763⟩, True.intro⟩, True.intro⟩, step59764⟩, step59765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59766 : Forces 14 118 12 [1,3,0,0,9,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step59767 : Forces 14 118 12 [1,3,11,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step102766 : Forces 14 118 13 [1,3,0,11,9,6,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102767 : Forces 14 118 13 [1,3,12,11,9,6,0,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102768 : Forces 14 118 13 [1,3,0,11,9,6,12,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step102769 : Forces 14 118 13 [1,3,0,11,9,6,0,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step143091 : Forces 14 118 14 [1,3,0,11,9,6,0,8,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143092 : Forces 14 118 14 [1,3,13,11,9,6,0,8,0,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143093 : Forces 14 118 14 [1,3,0,11,9,6,13,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step143094 : Forces 14 118 14 [1,3,0,11,9,6,0,8,13,10,12,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step102770 : Forces 14 118 13 [1,3,0,11,9,6,0,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step143091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143093⟩, True.intro⟩, step143094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59768 : Forces 14 118 12 [1,3,0,11,9,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102768⟩, True.intro⟩, step102769⟩, True.intro⟩, step102770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102771 : Forces 14 118 13 [1,3,0,0,9,6,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102772 : Forces 14 118 13 [1,3,12,0,9,6,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143095 : Forces 14 118 14 [1,3,0,12,9,6,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143096 : Forces 14 118 14 [1,3,13,12,9,6,11,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step143097 : Forces 14 118 14 [1,3,0,12,9,6,11,8,13,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step165983 : Forces 14 118 15 [1,3,0,12,9,6,11,8,0,10,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step165984 : Forces 14 118 15 [1,3,14,12,9,6,11,8,0,10,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step165985 : Forces 14 118 15 [1,3,0,12,9,6,11,8,14,10,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x34518828c2),(2,p 0x24418820c2),(2,p 0x1c318818c2)] ?_
  decide +kernel

theorem step143098 : Forces 14 118 14 [1,3,0,12,9,6,11,8,0,10,13,5,2] [] Required := by
  refine splitGap ?_ step165983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102773 : Forces 14 118 13 [1,3,0,12,9,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step143095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143097⟩, True.intro⟩, step143098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143099 : Forces 14 118 14 [1,3,0,0,9,6,11,8,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143100 : Forces 14 118 14 [1,3,13,0,9,6,11,8,12,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143101 : Forces 14 118 14 [1,3,0,13,9,6,11,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step143102 : Forces 14 118 14 [1,3,0,0,9,6,11,8,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102774 : Forces 14 118 13 [1,3,0,0,9,6,11,8,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step143099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143100⟩, step143101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102775 : Forces 14 118 13 [1,3,0,0,9,6,11,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59769 : Forces 14 118 12 [1,3,0,0,9,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102772⟩, step102773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102774⟩, True.intro⟩, step102775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102776 : Forces 14 118 13 [1,3,0,0,9,6,0,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step102777 : Forces 14 118 13 [1,3,12,0,9,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step102778 : Forces 14 118 13 [1,3,0,12,9,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step143103 : Forces 14 118 14 [1,3,0,0,9,6,12,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step165986 : Forces 14 118 15 [1,3,13,0,9,6,12,8,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165987 : Forces 14 118 15 [1,3,13,14,9,6,12,8,11,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step165988 : Forces 14 118 15 [1,3,13,0,9,6,12,8,11,10,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step143104 : Forces 14 118 14 [1,3,13,0,9,6,12,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step165986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143105 : Forces 14 118 14 [1,3,0,13,9,6,12,8,11,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143106 : Forces 14 118 14 [1,3,0,0,9,6,12,8,11,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102779 : Forces 14 118 13 [1,3,0,0,9,6,12,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step143103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143104⟩, step143105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102780 : Forces 14 118 13 [1,3,0,0,9,6,0,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59770 : Forces 14 118 12 [1,3,0,0,9,6,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step102776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102777⟩, step102778⟩, True.intro⟩, True.intro⟩, step102779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102781 : Forces 14 118 13 [1,3,0,0,9,6,0,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step102782 : Forces 14 118 13 [1,3,12,0,9,6,0,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102783 : Forces 14 118 13 [1,3,0,12,9,6,0,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step102784 : Forces 14 118 13 [1,3,0,0,9,6,12,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step143107 : Forces 14 118 14 [1,3,0,0,9,6,0,8,12,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step143108 : Forces 14 118 14 [1,3,13,0,9,6,0,8,12,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143109 : Forces 14 118 14 [1,3,0,13,9,6,0,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step143110 : Forces 14 118 14 [1,3,0,0,9,6,13,8,12,10,11,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step102785 : Forces 14 118 13 [1,3,0,0,9,6,0,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step143107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143108⟩, step143109⟩, True.intro⟩, True.intro⟩, step143110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59771 : Forces 14 118 12 [1,3,0,0,9,6,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step102781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102782⟩, step102783⟩, True.intro⟩, True.intro⟩, step102784⟩, True.intro⟩, step102785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32104 : Forces 14 118 11 [1,3,0,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59767⟩, step59768⟩, True.intro⟩, True.intro⟩, step59769⟩, True.intro⟩, step59770⟩, True.intro⟩, step59771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32105 : Forces 14 118 11 [1,3,0,0,9,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step17395 : Forces 14 118 10 [1,3,0,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32100⟩, step32101⟩, True.intro⟩, True.intro⟩, step32102⟩, True.intro⟩, step32103⟩, step32104⟩, step32105⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
