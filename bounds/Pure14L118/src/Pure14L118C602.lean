import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34439 : Forces 14 118 11 [1,4,9,0,0,3,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step34440 : Forces 14 118 11 [1,4,9,10,0,3,0,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34441 : Forces 14 118 11 [1,4,9,0,10,3,0,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step34442 : Forces 14 118 11 [1,4,9,0,0,3,10,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step65720 : Forces 14 118 12 [1,4,9,0,0,3,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step65721 : Forces 14 118 12 [1,4,9,11,0,3,0,7,10,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step65722 : Forces 14 118 12 [1,4,9,0,11,3,0,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step65723 : Forces 14 118 12 [1,4,9,0,0,3,11,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step112562 : Forces 14 118 13 [1,4,9,0,0,3,0,7,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112563 : Forces 14 118 13 [1,4,9,12,0,3,0,7,10,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step112564 : Forces 14 118 13 [1,4,9,0,12,3,0,7,10,11,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step112565 : Forces 14 118 13 [1,4,9,0,0,3,12,7,10,11,0,6,2] [] Required := by
  refine priced 10003 [(313,p 0x1b356a2268841842082102),(937,p 0x1b356a1e68841842082102),(313,p 0x1b2d6a1e68841842082102),(625,p 0x316b1e2108)] ?_
  decide +kernel

theorem step112566 : Forces 14 118 13 [1,4,9,0,0,3,0,7,10,11,12,6,2] [] Required := by
  refine priced 8 [(1,p 0x1120e61a68841842082102),(1,p 0x111ce61a2108),(1,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step65724 : Forces 14 118 12 [1,4,9,0,0,3,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step112562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112563⟩, step112564⟩, True.intro⟩, step112565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65725 : Forces 14 118 12 [1,4,9,0,0,3,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step34443 : Forces 14 118 11 [1,4,9,0,0,3,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step65720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65721⟩, step65722⟩, True.intro⟩, step65723⟩, True.intro⟩, True.intro⟩, step65724⟩, step65725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65726 : Forces 14 118 12 [1,4,9,0,0,3,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step65727 : Forces 14 118 12 [1,4,9,11,0,3,0,7,0,10,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step65728 : Forces 14 118 12 [1,4,9,0,11,3,0,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step65729 : Forces 14 118 12 [1,4,9,0,0,3,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step112567 : Forces 14 118 13 [1,4,9,0,0,3,0,7,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112568 : Forces 14 118 13 [1,4,9,12,0,3,0,7,11,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step112569 : Forces 14 118 13 [1,4,9,0,12,3,0,7,11,10,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step112570 : Forces 14 118 13 [1,4,9,0,0,3,12,7,11,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad42d691e68841842082102),(2,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step112571 : Forces 14 118 13 [1,4,9,0,0,3,0,7,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step65730 : Forces 14 118 12 [1,4,9,0,0,3,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step112567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112568⟩, step112569⟩, True.intro⟩, step112570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65731 : Forces 14 118 12 [1,4,9,0,0,3,0,7,0,10,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step34444 : Forces 14 118 11 [1,4,9,0,0,3,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step65726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65727⟩, step65728⟩, True.intro⟩, step65729⟩, True.intro⟩, step65730⟩, True.intro⟩, step65731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34445 : Forces 14 118 11 [1,4,9,0,0,3,0,7,0,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x36a94941120e61a68841842082102),(1,p 0xba64a504473986922106),(1,p 0x2a992940f1ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step18340 : Forces 14 118 10 [1,4,9,0,0,3,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step34439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34440⟩, step34441⟩, True.intro⟩, step34442⟩, True.intro⟩, step34443⟩, step34444⟩, step34445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34446 : Forces 14 118 11 [1,4,0,9,0,3,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34447 : Forces 14 118 11 [1,4,10,9,0,3,0,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34448 : Forces 14 118 11 [1,4,0,9,10,3,0,7,0,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step34449 : Forces 14 118 11 [1,4,0,9,0,3,10,7,0,0,0,6,2] [] Required := by
  refine priced 9999 [(58,p 0x6db6cb4a0524e29262649483c718838c2),(527,p 0x6db5ca4a04a4e252622394824418820c2),(117,p 0x6db54a4a04a4e252622394824418820c2),(760,p 0x36daa525025271e314824418820c2),(117,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step65732 : Forces 14 118 12 [1,4,0,9,0,3,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65733 : Forces 14 118 12 [1,4,11,9,0,3,0,7,10,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step65734 : Forces 14 118 12 [1,4,0,9,11,3,0,7,10,0,0,6,2] [] Required := by
  refine priced 5002 [(238,p 0x36d9aa48d520a94730939449c83c618830c2),(159,p 0x36d9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step65735 : Forces 14 118 12 [1,4,0,9,0,3,11,7,10,0,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x36d9aa48c520528e29462649483c618830c2),(6,p 0xdb65a9229481e394824418820c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step65736 : Forces 14 118 12 [1,4,0,9,0,3,0,7,10,11,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step65737 : Forces 14 118 12 [1,4,0,9,0,3,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step34450 : Forces 14 118 11 [1,4,0,9,0,3,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step65732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65733⟩, True.intro⟩, step65734⟩, True.intro⟩, step65735⟩, True.intro⟩, True.intro⟩, step65736⟩, step65737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34451 : Forces 14 118 11 [1,4,0,9,0,3,0,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step65738 : Forces 14 118 12 [1,4,0,9,0,3,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65739 : Forces 14 118 12 [1,4,11,9,0,3,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step65740 : Forces 14 118 12 [1,4,0,9,11,3,0,7,0,0,10,6,2] [] Required := by
  refine priced 10004 [(286,p 0x1b6cd4a0a94730939441c834618830c2),(500,p 0x1b6cb4a0992730839441c834618830c2),(143,p 0xdaa4a5044839839ca24318818c2),(285,p 0x1525291e39cc)] ?_
  decide +kernel

theorem step65741 : Forces 14 118 12 [1,4,0,9,0,3,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step65742 : Forces 14 118 12 [1,4,0,9,0,3,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step65743 : Forces 14 118 12 [1,4,0,9,0,3,0,7,0,11,10,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9a941528e626414834618830c2),(334,p 0xb94941320e61e314824418820c2),(333,p 0xa94941320e61e314824418820c2),(333,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34452 : Forces 14 118 11 [1,4,0,9,0,3,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step65738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65739⟩, True.intro⟩, step65740⟩, True.intro⟩, step65741⟩, True.intro⟩, step65742⟩, step65743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18341 : Forces 14 118 10 [1,4,0,9,0,3,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step34446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34447⟩, True.intro⟩, step34448⟩, True.intro⟩, step34449⟩, True.intro⟩, step34450⟩, step34451⟩, step34452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34453 : Forces 14 118 11 [1,4,0,0,9,3,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step65744 : Forces 14 118 12 [1,4,10,0,9,3,0,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step65745 : Forces 14 118 12 [1,4,10,11,9,3,0,7,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step65746 : Forces 14 118 12 [1,4,10,0,9,3,11,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step65747 : Forces 14 118 12 [1,4,10,0,9,3,0,7,11,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step150216 : Forces 14 118 14 [1,4,10,0,9,3,0,7,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step150217 : Forces 14 118 14 [1,4,10,13,9,3,0,7,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step150218 : Forces 14 118 14 [1,4,10,0,9,3,13,7,0,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step150219 : Forces 14 118 14 [1,4,10,0,9,3,0,7,13,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step183214 : Forces 14 118 17 [1,4,10,0,9,3,0,7,0,11,13,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step183215 : Forces 14 118 17 [1,4,10,16,9,3,0,7,0,11,13,6,2] [] Required := by
  refine collision 1 4 9 12 30 ?_
  decide +kernel

theorem step183216 : Forces 14 118 17 [1,4,10,0,9,3,16,7,0,11,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step185700 : Forces 14 118 18 [1,4,10,0,9,3,0,7,16,11,13,6,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step185701 : Forces 14 118 18 [1,4,10,17,9,3,0,7,16,11,13,6,2] [] Required := by
  refine collision 0 4 9 13 32 ?_
  decide +kernel

theorem step185702 : Forces 14 118 18 [1,4,10,0,9,3,17,7,16,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step183217 : Forces 14 118 17 [1,4,10,0,9,3,0,7,16,11,13,6,2] [] Required := by
  refine splitGap ?_ step185700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185701⟩, True.intro⟩, True.intro⟩, step185702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177590 : Forces 14 118 16 [1,4,10,0,9,3,0,7,0,11,13,6,2] [] Required := by
  refine splitGap ?_ step183214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183215⟩, True.intro⟩, True.intro⟩, step183216⟩, True.intro⟩, step183217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168031 : Forces 14 118 15 [1,4,10,0,9,3,0,7,0,11,13,6,2] [] Required := by
  refine advance 0 3 ?_ step177590
  decide +kernel

theorem step150220 : Forces 14 118 14 [1,4,10,0,9,3,0,7,0,11,13,6,2] [] Required := by
  refine advance 1 3 ?_ step168031
  decide +kernel

theorem step112572 : Forces 14 118 13 [1,4,10,0,9,3,0,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step150216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150217⟩, True.intro⟩, True.intro⟩, step150218⟩, True.intro⟩, step150219⟩, True.intro⟩, step150220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65748 : Forces 14 118 12 [1,4,10,0,9,3,0,7,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step112572
  decide +kernel

theorem step65749 : Forces 14 118 12 [1,4,10,0,9,3,0,7,0,0,11,6,2] [] Required := by
  refine priced 9998 [(714,p 0x1b6cb4a0992730939478c41862083102),(715,p 0x2a4a523c73982108),(1428,p 0x5494a439ce)] ?_
  decide +kernel

theorem step34454 : Forces 14 118 11 [1,4,10,0,9,3,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step65744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65745⟩, True.intro⟩, True.intro⟩, step65746⟩, True.intro⟩, step65747⟩, step65748⟩, step65749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34455 : Forces 14 118 11 [1,4,0,10,9,3,0,7,0,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step34456 : Forces 14 118 11 [1,4,0,0,9,3,10,7,0,0,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step34457 : Forces 14 118 11 [1,4,0,0,9,3,0,7,10,0,0,6,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step65750 : Forces 14 118 12 [1,4,0,0,9,3,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step150221 : Forces 14 118 14 [1,4,11,0,9,3,0,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step150222 : Forces 14 118 14 [1,4,11,13,9,3,0,7,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step150223 : Forces 14 118 14 [1,4,11,0,9,3,13,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step150224 : Forces 14 118 14 [1,4,11,0,9,3,0,7,13,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step168032 : Forces 14 118 15 [1,4,11,0,9,3,0,7,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step168033 : Forces 14 118 15 [1,4,11,14,9,3,0,7,0,10,13,6,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step168034 : Forces 14 118 15 [1,4,11,0,9,3,14,7,0,10,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step168035 : Forces 14 118 15 [1,4,11,0,9,3,0,7,14,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step150225 : Forces 14 118 14 [1,4,11,0,9,3,0,7,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step168032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168033⟩, True.intro⟩, True.intro⟩, step168034⟩, True.intro⟩, step168035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112573 : Forces 14 118 13 [1,4,11,0,9,3,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step150221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150222⟩, True.intro⟩, True.intro⟩, step150223⟩, True.intro⟩, step150224⟩, True.intro⟩, step150225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65751 : Forces 14 118 12 [1,4,11,0,9,3,0,7,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step112573
  decide +kernel

theorem step65752 : Forces 14 118 12 [1,4,0,11,9,3,0,7,0,10,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad46cd4a0a94730939441c834618830c2),(3,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step65753 : Forces 14 118 12 [1,4,0,0,9,3,11,7,0,10,0,6,2] [] Required := by
  refine priced 9998 [(86,p 0x366ad46cd4a05a4e29261492913c618830c2),(345,p 0x366ad46cb4a0524e25261292913c618830c2),(86,p 0x366ad46cb4a0524e252612929134618830c2),(86,p 0x6cc5a8a92940d1c318818c2),(1035,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step65754 : Forces 14 118 12 [1,4,0,0,9,3,0,7,11,10,0,6,2] [] Required := by
  refine priced 9999 [(169,p 0x366ad435691ab41528e612729134618830c2),(337,p 0x366ad435691ab41528e612728f34618830c2),(169,p 0x366ad4356916b41524e612728f34618830c2),(211,p 0xd96b51120e60e728d1c318818c2),(422,p 0xd5ac78e73091c318818c2)] ?_
  decide +kernel

theorem step150226 : Forces 14 118 14 [1,4,0,0,9,3,0,7,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step150227 : Forces 14 118 14 [1,4,13,0,9,3,0,7,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150228 : Forces 14 118 14 [1,4,0,13,9,3,0,7,0,10,11,6,2] [] Required := by
  refine priced 10001 [(460,p 0x6cd4a0a94730939441c834618830c2),(689,p 0x2a525044839839ca24418820c2),(115,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step150229 : Forces 14 118 14 [1,4,0,0,9,3,13,7,0,10,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x15292812938d24418820c2),(1,p 0xa94940d1c318818c2)] ?_
  decide +kernel

theorem step150230 : Forces 14 118 14 [1,4,0,0,9,3,0,7,13,10,11,6,2] [] Required := by
  refine priced 5001 [(345,p 0x1528e612728f34618830c2),(172,p 0x1120e60e728d1c318818c2)] ?_
  decide +kernel

theorem step112574 : Forces 14 118 13 [1,4,0,0,9,3,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step150226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150227⟩, step150228⟩, True.intro⟩, True.intro⟩, step150229⟩, True.intro⟩, step150230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65755 : Forces 14 118 12 [1,4,0,0,9,3,0,7,0,10,11,6,2] [] Required := by
  refine advance 4 6 ?_ step112574
  decide +kernel

theorem step34458 : Forces 14 118 11 [1,4,0,0,9,3,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step65750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65751⟩, step65752⟩, True.intro⟩, True.intro⟩, step65753⟩, True.intro⟩, step65754⟩, True.intro⟩, step65755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65756 : Forces 14 118 12 [1,4,0,0,9,3,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step65757 : Forces 14 118 12 [1,4,11,0,9,3,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step65758 : Forces 14 118 12 [1,4,0,11,9,3,0,7,0,0,10,6,2] [] Required := by
  refine priced 10004 [(286,p 0x1b6cd4a0a94730939441c834618830c2),(500,p 0x1b6cb4a0992730839441c834618830c2),(143,p 0xdaa4a5044839839ca24318818c2),(285,p 0x1525291e39cc)] ?_
  decide +kernel

theorem step65759 : Forces 14 118 12 [1,4,0,0,9,3,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step65760 : Forces 14 118 12 [1,4,0,0,9,3,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step150231 : Forces 14 118 14 [1,4,0,0,9,3,0,7,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step150232 : Forces 14 118 14 [1,4,13,0,9,3,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150233 : Forces 14 118 14 [1,4,0,13,9,3,0,7,0,11,10,6,2] [] Required := by
  refine priced 10001 [(460,p 0x6cd4a0a94730939441c834618830c2),(689,p 0x2a525044839839ca24418820c2),(115,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step150234 : Forces 14 118 14 [1,4,0,0,9,3,13,7,0,11,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step150235 : Forces 14 118 14 [1,4,0,0,9,3,0,7,13,11,10,6,2] [] Required := by
  refine priced 5001 [(345,p 0x1528e612728f34618830c2),(172,p 0x1120e60e728d1c318818c2)] ?_
  decide +kernel

theorem step112575 : Forces 14 118 13 [1,4,0,0,9,3,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step150231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150232⟩, step150233⟩, True.intro⟩, True.intro⟩, step150234⟩, True.intro⟩, step150235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65761 : Forces 14 118 12 [1,4,0,0,9,3,0,7,0,11,10,6,2] [] Required := by
  refine advance 4 6 ?_ step112575
  decide +kernel

theorem step34459 : Forces 14 118 11 [1,4,0,0,9,3,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step65756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65757⟩, step65758⟩, True.intro⟩, True.intro⟩, step65759⟩, True.intro⟩, step65760⟩, step65761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18342 : Forces 14 118 10 [1,4,0,0,9,3,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step34453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34454⟩, step34455⟩, True.intro⟩, True.intro⟩, step34456⟩, True.intro⟩, step34457⟩, step34458⟩, step34459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18343 : Forces 14 118 10 [1,4,0,0,0,3,9,7,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step34460 : Forces 14 118 11 [1,4,0,0,0,3,0,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step65762 : Forces 14 118 12 [1,4,10,0,0,3,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step65763 : Forces 14 118 12 [1,4,10,11,0,3,0,7,9,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step65764 : Forces 14 118 12 [1,4,10,0,11,3,0,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step65765 : Forces 14 118 12 [1,4,10,0,0,3,11,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step65766 : Forces 14 118 12 [1,4,10,0,0,3,0,7,9,11,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e62678c41862083102),(527,p 0x1b356a16b49324e61e68841842082102)] ?_
  decide +kernel

theorem step112576 : Forces 14 118 13 [1,4,10,0,0,3,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e62278c41852082902),(2,p 0x1b294914a41320e61e68841842082102),(2,p 0x14a5111ce61a2108)] ?_
  decide +kernel

theorem step112577 : Forces 14 118 13 [1,4,10,12,0,3,0,7,9,0,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d4914a41320e61a3148),(2,p 0x52943c7398314a),(1,p 0x14a50739c314a)] ?_
  decide +kernel

theorem step112578 : Forces 14 118 13 [1,4,10,0,12,3,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step112579 : Forces 14 118 13 [1,4,10,0,0,3,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step112580 : Forces 14 118 13 [1,4,10,0,0,3,0,7,9,12,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x1120e61a68841842082102),(1,p 0x111ce61a2108),(1,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step65767 : Forces 14 118 12 [1,4,10,0,0,3,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step112576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112577⟩, step112578⟩, True.intro⟩, step112579⟩, True.intro⟩, True.intro⟩, step112580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34461 : Forces 14 118 11 [1,4,10,0,0,3,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step65762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65763⟩, step65764⟩, True.intro⟩, step65765⟩, True.intro⟩, True.intro⟩, step65766⟩, step65767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65768 : Forces 14 118 12 [1,4,0,10,0,3,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65769 : Forces 14 118 12 [1,4,11,10,0,3,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step65770 : Forces 14 118 12 [1,4,0,10,11,3,0,7,9,0,0,6,2] [] Required := by
  refine priced 5002 [(238,p 0x36d9aa48d520a94730939449c83c618830c2),(159,p 0x36d9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step65771 : Forces 14 118 12 [1,4,0,10,0,3,11,7,9,0,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x1b6cb5245290294722394824418820c2),(370,p 0xdb65292294822314824418820c2),(370,p 0xdae529229481e314824418820c2),(371,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step65772 : Forces 14 118 12 [1,4,0,10,0,3,0,7,9,11,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step112581 : Forces 14 118 13 [1,4,0,10,0,3,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112582 : Forces 14 118 13 [1,4,12,10,0,3,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112583 : Forces 14 118 13 [1,4,0,10,12,3,0,7,9,0,11,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9aa48d520b94730939449c834618830c2),(500,p 0xd9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step112584 : Forces 14 118 13 [1,4,0,10,0,3,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step112585 : Forces 14 118 13 [1,4,0,10,0,3,0,7,9,12,11,6,2] [] Required := by
  refine priced 4999 [(139,p 0x1528e626414834618830c2),(46,p 0x1324e622394834618830c2),(463,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step65773 : Forces 14 118 12 [1,4,0,10,0,3,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step112581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112582⟩, True.intro⟩, step112583⟩, True.intro⟩, step112584⟩, True.intro⟩, True.intro⟩, step112585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34462 : Forces 14 118 11 [1,4,0,10,0,3,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step65768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65769⟩, True.intro⟩, step65770⟩, True.intro⟩, step65771⟩, True.intro⟩, True.intro⟩, step65772⟩, step65773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34463 : Forces 14 118 11 [1,4,0,0,10,3,0,7,9,0,0,6,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34464 : Forces 14 118 11 [1,4,0,0,0,3,10,7,9,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x6db35491aa40b51c5a8c5533c718838c2),(173,p 0x6db2d4914a40a51c528c4cf2c418820c2),(862,p 0x1b6ca52452903cd24418820c2),(345,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34465 : Forces 14 118 11 [1,4,0,0,0,3,0,7,9,10,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34466 : Forces 14 118 11 [1,4,0,0,0,3,0,7,9,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step18344 : Forces 14 118 10 [1,4,0,0,0,3,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step34460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34461⟩, step34462⟩, step34463⟩, True.intro⟩, step34464⟩, True.intro⟩, True.intro⟩, step34465⟩, step34466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34467 : Forces 14 118 11 [1,4,0,0,0,3,0,7,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step65774 : Forces 14 118 12 [1,4,10,0,0,3,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step65775 : Forces 14 118 12 [1,4,10,11,0,3,0,7,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step65776 : Forces 14 118 12 [1,4,10,0,11,3,0,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step65777 : Forces 14 118 12 [1,4,10,0,0,3,11,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step112586 : Forces 14 118 13 [1,4,10,0,0,3,0,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112587 : Forces 14 118 13 [1,4,10,12,0,3,0,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step112588 : Forces 14 118 13 [1,4,10,0,12,3,0,7,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step112589 : Forces 14 118 13 [1,4,10,0,0,3,12,7,11,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step112590 : Forces 14 118 13 [1,4,10,0,0,3,0,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step65778 : Forces 14 118 12 [1,4,10,0,0,3,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step112586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112587⟩, step112588⟩, True.intro⟩, step112589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65779 : Forces 14 118 12 [1,4,10,0,0,3,0,7,0,9,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step34468 : Forces 14 118 11 [1,4,10,0,0,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step65774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65775⟩, step65776⟩, True.intro⟩, step65777⟩, True.intro⟩, step65778⟩, True.intro⟩, step65779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34469 : Forces 14 118 11 [1,4,0,10,0,3,0,7,0,9,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0x6cd5a8d9a941528e626414834618830c2),(741,p 0x6cd5a8a94941320e61e314824418820c2),(185,p 0x6cd5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step65780 : Forces 14 118 12 [1,4,0,0,10,3,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step112591 : Forces 14 118 13 [1,4,11,0,10,3,0,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112592 : Forces 14 118 13 [1,4,11,12,10,3,0,7,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112593 : Forces 14 118 13 [1,4,11,0,10,3,12,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step112594 : Forces 14 118 13 [1,4,11,0,10,3,0,7,12,9,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step168036 : Forces 14 118 15 [1,4,11,0,10,3,0,7,0,9,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step168037 : Forces 14 118 15 [1,4,11,14,10,3,0,7,0,9,12,6,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step168038 : Forces 14 118 15 [1,4,11,0,10,3,14,7,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step168039 : Forces 14 118 15 [1,4,11,0,10,3,0,7,14,9,12,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step150236 : Forces 14 118 14 [1,4,11,0,10,3,0,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step168036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168037⟩, True.intro⟩, True.intro⟩, step168038⟩, True.intro⟩, step168039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112595 : Forces 14 118 13 [1,4,11,0,10,3,0,7,0,9,12,6,2] [] Required := by
  refine advance 4 6 ?_ step150236
  decide +kernel

theorem step65781 : Forces 14 118 12 [1,4,11,0,10,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step112591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112592⟩, True.intro⟩, True.intro⟩, step112593⟩, True.intro⟩, step112594⟩, True.intro⟩, step112595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65782 : Forces 14 118 12 [1,4,0,11,10,3,0,7,0,9,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad46cd4a0a94730939441c834618830c2),(3,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step65783 : Forces 14 118 12 [1,4,0,0,10,3,11,7,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a5250252712930d24418820c2)] ?_
  decide +kernel

theorem step65784 : Forces 14 118 12 [1,4,0,0,10,3,0,7,11,9,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step65785 : Forces 14 118 12 [1,4,0,0,10,3,0,7,0,9,11,6,2] [] Required := by
  refine priced 10001 [(220,p 0xd9a941528e612728f34618830c2),(659,p 0xb94941120e60e728d24418820c2),(769,p 0xa94941120e60e728d24318818c2),(110,p 0x5494a078e73091c318818c2)] ?_
  decide +kernel

theorem step34470 : Forces 14 118 11 [1,4,0,0,10,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step65780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65781⟩, step65782⟩, True.intro⟩, True.intro⟩, step65783⟩, True.intro⟩, step65784⟩, True.intro⟩, step65785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34471 : Forces 14 118 11 [1,4,0,0,0,3,10,7,0,9,0,6,2] [] Required := by
  refine priced 9998 [(96,p 0x6cd5a8d96940a49c524c4d134618830c2),(385,p 0x6cd5a8b94940a49c524c44d24418820c2),(961,p 0x366ad454a4a04a4e44d24418820c2),(96,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step34472 : Forces 14 118 11 [1,4,0,0,0,3,0,7,10,9,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34473 : Forces 14 118 11 [1,4,0,0,0,3,0,7,0,9,10,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x1729282241cc3cd24418820c2),(667,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step18345 : Forces 14 118 10 [1,4,0,0,0,3,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step34467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34468⟩, step34469⟩, step34470⟩, True.intro⟩, step34471⟩, True.intro⟩, step34472⟩, True.intro⟩, step34473⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
