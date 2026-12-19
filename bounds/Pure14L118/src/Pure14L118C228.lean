import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28096 : Forces 14 118 11 [1,3,0,0,0,5,0,8,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step28097 : Forces 14 118 11 [1,3,10,0,0,5,0,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step51717 : Forces 14 118 12 [1,3,0,10,0,5,0,8,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51718 : Forces 14 118 12 [1,3,11,10,0,5,0,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90664 : Forces 14 118 13 [1,3,0,10,11,5,0,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step90665 : Forces 14 118 13 [1,3,12,10,11,5,0,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90666 : Forces 14 118 13 [1,3,0,10,11,5,12,8,0,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step161679 : Forces 14 118 15 [1,3,0,10,11,5,0,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161680 : Forces 14 118 15 [1,3,14,10,11,5,0,8,12,0,6,7,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step185026 : Forces 14 118 18 [1,3,0,10,11,5,14,8,12,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185027 : Forces 14 118 18 [1,3,17,10,11,5,14,8,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185028 : Forces 14 118 18 [1,3,0,10,11,5,14,8,12,17,6,7,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step181027 : Forces 14 118 17 [1,3,0,10,11,5,14,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step185026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174134 : Forces 14 118 16 [1,3,0,10,11,5,14,8,12,0,6,7,2] [] Required := by
  refine advance 4 6 ?_ step181027
  decide +kernel

theorem step161681 : Forces 14 118 15 [1,3,0,10,11,5,14,8,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174134
  decide +kernel

theorem step161682 : Forces 14 118 15 [1,3,0,10,11,5,0,8,12,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step134757 : Forces 14 118 14 [1,3,0,10,11,5,0,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step161679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161681⟩, True.intro⟩, True.intro⟩, step161682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90667 : Forces 14 118 13 [1,3,0,10,11,5,0,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134757
  decide +kernel

theorem step90668 : Forces 14 118 13 [1,3,0,10,11,5,0,8,0,12,6,7,2] [] Required := by
  refine priced 10000 [(185,p 0x6cd4a0b94730939441c834618830c2),(1111,p 0x2e525044839839ca24418820c2),(371,p 0x2e4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step51719 : Forces 14 118 12 [1,3,0,10,11,5,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step90664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90666⟩, True.intro⟩, step90667⟩, step90668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90669 : Forces 14 118 13 [1,3,0,10,0,5,11,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90670 : Forces 14 118 13 [1,3,12,10,0,5,11,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90671 : Forces 14 118 13 [1,3,0,10,12,5,11,8,0,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step161683 : Forces 14 118 15 [1,3,0,10,0,5,11,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161684 : Forces 14 118 15 [1,3,14,10,0,5,11,8,12,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step161685 : Forces 14 118 15 [1,3,0,10,14,5,11,8,12,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step161686 : Forces 14 118 15 [1,3,0,10,0,5,11,8,12,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step134758 : Forces 14 118 14 [1,3,0,10,0,5,11,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step161683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161684⟩, True.intro⟩, step161685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90672 : Forces 14 118 13 [1,3,0,10,0,5,11,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134758
  decide +kernel

theorem step90673 : Forces 14 118 13 [1,3,0,10,0,5,11,8,0,12,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step51720 : Forces 14 118 12 [1,3,0,10,0,5,11,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step90669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90670⟩, True.intro⟩, step90671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90672⟩, step90673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90674 : Forces 14 118 13 [1,3,0,10,0,5,0,8,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90675 : Forces 14 118 13 [1,3,12,10,0,5,0,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161687 : Forces 14 118 15 [1,3,0,10,12,5,0,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161688 : Forces 14 118 15 [1,3,14,10,12,5,0,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step161689 : Forces 14 118 15 [1,3,0,10,12,5,14,8,11,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step161690 : Forces 14 118 15 [1,3,0,10,12,5,0,8,11,14,6,7,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step134759 : Forces 14 118 14 [1,3,0,10,12,5,0,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step161687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161689⟩, True.intro⟩, True.intro⟩, step161690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90676 : Forces 14 118 13 [1,3,0,10,12,5,0,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134759
  decide +kernel

theorem step161691 : Forces 14 118 15 [1,3,0,10,0,5,12,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161692 : Forces 14 118 15 [1,3,14,10,0,5,12,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step161693 : Forces 14 118 15 [1,3,0,10,14,5,12,8,11,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161694 : Forces 14 118 15 [1,3,0,10,0,5,12,8,11,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step134760 : Forces 14 118 14 [1,3,0,10,0,5,12,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step161691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161692⟩, True.intro⟩, step161693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90677 : Forces 14 118 13 [1,3,0,10,0,5,12,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134760
  decide +kernel

theorem step90678 : Forces 14 118 13 [1,3,0,10,0,5,0,8,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51721 : Forces 14 118 12 [1,3,0,10,0,5,0,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step90674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90675⟩, True.intro⟩, step90676⟩, True.intro⟩, step90677⟩, True.intro⟩, True.intro⟩, step90678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51722 : Forces 14 118 12 [1,3,0,10,0,5,0,8,0,11,6,7,2] [] Required := by
  refine priced 10002 [(185,p 0xd98941524e622394824418820c2),(1482,p 0xb94941120e61e314824418820c2),(370,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step28098 : Forces 14 118 11 [1,3,0,10,0,5,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step51717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51718⟩, True.intro⟩, step51719⟩, True.intro⟩, step51720⟩, True.intro⟩, step51721⟩, step51722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28099 : Forces 14 118 11 [1,3,0,0,10,5,0,8,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step28100 : Forces 14 118 11 [1,3,0,0,0,5,10,8,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step51723 : Forces 14 118 12 [1,3,0,0,0,5,0,8,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step51724 : Forces 14 118 12 [1,3,11,0,0,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90679 : Forces 14 118 13 [1,3,0,11,0,5,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90680 : Forces 14 118 13 [1,3,12,11,0,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161695 : Forces 14 118 15 [1,3,0,11,12,5,0,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161696 : Forces 14 118 15 [1,3,14,11,12,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step181028 : Forces 14 118 17 [1,3,0,11,12,5,14,8,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181029 : Forces 14 118 17 [1,3,16,11,12,5,14,8,10,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step181030 : Forces 14 118 17 [1,3,0,11,12,5,14,8,10,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174135 : Forces 14 118 16 [1,3,0,11,12,5,14,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step181028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161697 : Forces 14 118 15 [1,3,0,11,12,5,14,8,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174135
  decide +kernel

theorem step161698 : Forces 14 118 15 [1,3,0,11,12,5,0,8,10,14,6,7,2] [] Required := by
  refine priced 10001 [(19,p 0xa92730939449c83c618830c2),(651,p 0xa92730839439c834518828c2),(10,p 0x992730739439c82c418820c2),(19,p 0x4c939839ca24418820c2),(349,p 0x4c839839ca24418820c2),(161,p 0x2641cc24418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step134761 : Forces 14 118 14 [1,3,0,11,12,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161697⟩, True.intro⟩, True.intro⟩, step161698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90681 : Forces 14 118 13 [1,3,0,11,12,5,0,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134761
  decide +kernel

theorem step161699 : Forces 14 118 15 [1,3,0,11,0,5,12,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161700 : Forces 14 118 15 [1,3,14,11,0,5,12,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step161701 : Forces 14 118 15 [1,3,0,11,14,5,12,8,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step161702 : Forces 14 118 15 [1,3,0,11,0,5,12,8,10,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step134762 : Forces 14 118 14 [1,3,0,11,0,5,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161700⟩, True.intro⟩, step161701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90682 : Forces 14 118 13 [1,3,0,11,0,5,12,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134762
  decide +kernel

theorem step90683 : Forces 14 118 13 [1,3,0,11,0,5,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51725 : Forces 14 118 12 [1,3,0,11,0,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step90679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90680⟩, True.intro⟩, step90681⟩, True.intro⟩, step90682⟩, True.intro⟩, True.intro⟩, step90683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90684 : Forces 14 118 13 [1,3,0,0,11,5,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step90685 : Forces 14 118 13 [1,3,12,0,11,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161703 : Forces 14 118 15 [1,3,0,12,11,5,0,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161704 : Forces 14 118 15 [1,3,14,12,11,5,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step185029 : Forces 14 118 18 [1,3,0,12,11,5,14,8,10,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185030 : Forces 14 118 18 [1,3,17,12,11,5,14,8,10,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step185031 : Forces 14 118 18 [1,3,0,12,11,5,14,8,10,17,6,7,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step181031 : Forces 14 118 17 [1,3,0,12,11,5,14,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step185029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174136 : Forces 14 118 16 [1,3,0,12,11,5,14,8,10,0,6,7,2] [] Required := by
  refine advance 4 6 ?_ step181031
  decide +kernel

theorem step161705 : Forces 14 118 15 [1,3,0,12,11,5,14,8,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174136
  decide +kernel

theorem step161706 : Forces 14 118 15 [1,3,0,12,11,5,0,8,10,14,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step134763 : Forces 14 118 14 [1,3,0,12,11,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161705⟩, True.intro⟩, True.intro⟩, step161706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90686 : Forces 14 118 13 [1,3,0,12,11,5,0,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134763
  decide +kernel

theorem step90687 : Forces 14 118 13 [1,3,0,0,11,5,12,8,10,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step90688 : Forces 14 118 13 [1,3,0,0,11,5,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51726 : Forces 14 118 12 [1,3,0,0,11,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step90684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90685⟩, step90686⟩, True.intro⟩, True.intro⟩, step90687⟩, True.intro⟩, True.intro⟩, step90688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51727 : Forces 14 118 12 [1,3,0,0,0,5,11,8,10,0,6,7,2] [] Required := by
  refine priced 16 [(2,p 0x6cb524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0xa52869218c6)] ?_
  decide +kernel

theorem step51728 : Forces 14 118 12 [1,3,0,0,0,5,0,8,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step28101 : Forces 14 118 11 [1,3,0,0,0,5,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step51723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51724⟩, step51725⟩, step51726⟩, True.intro⟩, step51727⟩, True.intro⟩, True.intro⟩, step51728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28102 : Forces 14 118 11 [1,3,0,0,0,5,0,8,0,10,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x1729282241cc3cd24418820c2),(1,p 0x1729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step14910 : Forces 14 118 10 [1,3,0,0,0,5,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step28096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28097⟩, step28098⟩, step28099⟩, True.intro⟩, step28100⟩, True.intro⟩, step28101⟩, step28102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7185 : Forces 14 118 9 [1,3,0,0,0,5,0,8,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14910
  decide +kernel

theorem step28103 : Forces 14 118 11 [1,3,0,0,0,5,0,0,8,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step28104 : Forces 14 118 11 [1,3,10,0,0,5,0,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step51729 : Forces 14 118 12 [1,3,0,10,0,5,0,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step51730 : Forces 14 118 12 [1,3,11,10,0,5,0,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90689 : Forces 14 118 13 [1,3,0,10,11,5,0,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step90690 : Forces 14 118 13 [1,3,12,10,11,5,0,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161707 : Forces 14 118 15 [1,3,0,10,11,5,12,0,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161708 : Forces 14 118 15 [1,3,14,10,11,5,12,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step161709 : Forces 14 118 15 [1,3,0,10,11,5,12,14,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 8 26 ?_
  decide +kernel

theorem step161710 : Forces 14 118 15 [1,3,0,10,11,5,12,0,8,14,6,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step134764 : Forces 14 118 14 [1,3,0,10,11,5,12,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161709⟩, True.intro⟩, step161710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90691 : Forces 14 118 13 [1,3,0,10,11,5,12,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134764
  decide +kernel

theorem step161711 : Forces 14 118 15 [1,3,0,10,11,5,0,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161712 : Forces 14 118 15 [1,3,14,10,11,5,0,12,8,0,6,7,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step161713 : Forces 14 118 15 [1,3,0,10,11,5,14,12,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 8 26 ?_
  decide +kernel

theorem step161714 : Forces 14 118 15 [1,3,0,10,11,5,0,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step134765 : Forces 14 118 14 [1,3,0,10,11,5,0,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161713⟩, True.intro⟩, True.intro⟩, step161714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90692 : Forces 14 118 13 [1,3,0,10,11,5,0,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134765
  decide +kernel

theorem step90693 : Forces 14 118 13 [1,3,0,10,11,5,0,0,8,12,6,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step51731 : Forces 14 118 12 [1,3,0,10,11,5,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step90689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90691⟩, step90692⟩, True.intro⟩, step90693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90694 : Forces 14 118 13 [1,3,0,10,0,5,11,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90695 : Forces 14 118 13 [1,3,12,10,0,5,11,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161715 : Forces 14 118 15 [1,3,0,10,12,5,11,0,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161716 : Forces 14 118 15 [1,3,14,10,12,5,11,0,8,0,6,7,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step161717 : Forces 14 118 15 [1,3,0,10,12,5,11,14,8,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step161718 : Forces 14 118 15 [1,3,0,10,12,5,11,0,8,14,6,7,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step134766 : Forces 14 118 14 [1,3,0,10,12,5,11,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161717⟩, True.intro⟩, step161718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90696 : Forces 14 118 13 [1,3,0,10,12,5,11,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134766
  decide +kernel

theorem step161719 : Forces 14 118 15 [1,3,0,10,0,5,11,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161720 : Forces 14 118 15 [1,3,14,10,0,5,11,12,8,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step185032 : Forces 14 118 18 [1,3,0,10,14,5,11,12,8,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185033 : Forces 14 118 18 [1,3,17,10,14,5,11,12,8,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185034 : Forces 14 118 18 [1,3,0,10,14,5,11,12,8,17,6,7,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step181032 : Forces 14 118 17 [1,3,0,10,14,5,11,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step185032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174137 : Forces 14 118 16 [1,3,0,10,14,5,11,12,8,0,6,7,2] [] Required := by
  refine advance 5 7 ?_ step181032
  decide +kernel

theorem step161721 : Forces 14 118 15 [1,3,0,10,14,5,11,12,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174137
  decide +kernel

theorem step161722 : Forces 14 118 15 [1,3,0,10,0,5,11,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step134767 : Forces 14 118 14 [1,3,0,10,0,5,11,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161720⟩, True.intro⟩, step161721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90697 : Forces 14 118 13 [1,3,0,10,0,5,11,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134767
  decide +kernel

theorem step90698 : Forces 14 118 13 [1,3,0,10,0,5,11,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51732 : Forces 14 118 12 [1,3,0,10,0,5,11,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step90694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90695⟩, True.intro⟩, step90696⟩, True.intro⟩, True.intro⟩, step90697⟩, True.intro⟩, step90698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90699 : Forces 14 118 13 [1,3,0,10,0,5,0,11,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90700 : Forces 14 118 13 [1,3,12,10,0,5,0,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161723 : Forces 14 118 15 [1,3,0,10,12,5,0,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161724 : Forces 14 118 15 [1,3,14,10,12,5,0,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step161725 : Forces 14 118 15 [1,3,0,10,12,5,14,11,8,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step161726 : Forces 14 118 15 [1,3,0,10,12,5,0,11,8,14,6,7,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step134768 : Forces 14 118 14 [1,3,0,10,12,5,0,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161725⟩, True.intro⟩, True.intro⟩, step161726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90701 : Forces 14 118 13 [1,3,0,10,12,5,0,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134768
  decide +kernel

theorem step161727 : Forces 14 118 15 [1,3,0,10,0,5,12,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161728 : Forces 14 118 15 [1,3,14,10,0,5,12,11,8,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step161729 : Forces 14 118 15 [1,3,0,10,14,5,12,11,8,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161730 : Forces 14 118 15 [1,3,0,10,0,5,12,11,8,14,6,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step134769 : Forces 14 118 14 [1,3,0,10,0,5,12,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161728⟩, True.intro⟩, step161729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90702 : Forces 14 118 13 [1,3,0,10,0,5,12,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134769
  decide +kernel

theorem step90703 : Forces 14 118 13 [1,3,0,10,0,5,0,11,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51733 : Forces 14 118 12 [1,3,0,10,0,5,0,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step90699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90700⟩, True.intro⟩, step90701⟩, True.intro⟩, step90702⟩, True.intro⟩, True.intro⟩, step90703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51734 : Forces 14 118 12 [1,3,0,10,0,5,0,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step28105 : Forces 14 118 11 [1,3,0,10,0,5,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step51729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51730⟩, True.intro⟩, step51731⟩, True.intro⟩, step51732⟩, step51733⟩, True.intro⟩, step51734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28106 : Forces 14 118 11 [1,3,0,0,10,5,0,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step28107 : Forces 14 118 11 [1,3,0,0,0,5,10,0,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step51735 : Forces 14 118 12 [1,3,0,0,0,5,0,10,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step51736 : Forces 14 118 12 [1,3,11,0,0,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90704 : Forces 14 118 13 [1,3,0,11,0,5,0,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90705 : Forces 14 118 13 [1,3,12,11,0,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161731 : Forces 14 118 15 [1,3,0,11,12,5,0,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161732 : Forces 14 118 15 [1,3,14,11,12,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step181033 : Forces 14 118 17 [1,3,0,11,12,5,14,10,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181034 : Forces 14 118 17 [1,3,16,11,12,5,14,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step181035 : Forces 14 118 17 [1,3,0,11,12,5,14,10,8,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174138 : Forces 14 118 16 [1,3,0,11,12,5,14,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step181033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161733 : Forces 14 118 15 [1,3,0,11,12,5,14,10,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174138
  decide +kernel

theorem step161734 : Forces 14 118 15 [1,3,0,11,12,5,0,10,8,14,6,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step134770 : Forces 14 118 14 [1,3,0,11,12,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161733⟩, True.intro⟩, True.intro⟩, step161734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90706 : Forces 14 118 13 [1,3,0,11,12,5,0,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134770
  decide +kernel

theorem step161735 : Forces 14 118 15 [1,3,0,11,0,5,12,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161736 : Forces 14 118 15 [1,3,14,11,0,5,12,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step161737 : Forces 14 118 15 [1,3,0,11,14,5,12,10,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step161738 : Forces 14 118 15 [1,3,0,11,0,5,12,10,8,14,6,7,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step134771 : Forces 14 118 14 [1,3,0,11,0,5,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161736⟩, True.intro⟩, step161737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90707 : Forces 14 118 13 [1,3,0,11,0,5,12,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134771
  decide +kernel

theorem step90708 : Forces 14 118 13 [1,3,0,11,0,5,0,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51737 : Forces 14 118 12 [1,3,0,11,0,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step90704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90705⟩, True.intro⟩, step90706⟩, True.intro⟩, step90707⟩, True.intro⟩, True.intro⟩, step90708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90709 : Forces 14 118 13 [1,3,0,0,11,5,0,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step90710 : Forces 14 118 13 [1,3,12,0,11,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161739 : Forces 14 118 15 [1,3,0,12,11,5,0,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161740 : Forces 14 118 15 [1,3,14,12,11,5,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step185035 : Forces 14 118 18 [1,3,0,12,11,5,14,10,8,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185036 : Forces 14 118 18 [1,3,17,12,11,5,14,10,8,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step185037 : Forces 14 118 18 [1,3,0,12,11,5,14,10,8,17,6,7,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step181036 : Forces 14 118 17 [1,3,0,12,11,5,14,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step185035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174139 : Forces 14 118 16 [1,3,0,12,11,5,14,10,8,0,6,7,2] [] Required := by
  refine advance 4 6 ?_ step181036
  decide +kernel

theorem step161741 : Forces 14 118 15 [1,3,0,12,11,5,14,10,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174139
  decide +kernel

theorem step161742 : Forces 14 118 15 [1,3,0,12,11,5,0,10,8,14,6,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step134772 : Forces 14 118 14 [1,3,0,12,11,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161741⟩, True.intro⟩, True.intro⟩, step161742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90711 : Forces 14 118 13 [1,3,0,12,11,5,0,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134772
  decide +kernel

theorem step90712 : Forces 14 118 13 [1,3,0,0,11,5,12,10,8,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step90713 : Forces 14 118 13 [1,3,0,0,11,5,0,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51738 : Forces 14 118 12 [1,3,0,0,11,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step90709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90710⟩, step90711⟩, True.intro⟩, True.intro⟩, step90712⟩, True.intro⟩, True.intro⟩, step90713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90714 : Forces 14 118 13 [1,3,0,0,0,5,11,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step90715 : Forces 14 118 13 [1,3,12,0,0,5,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161743 : Forces 14 118 15 [1,3,0,12,0,5,11,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161744 : Forces 14 118 15 [1,3,14,12,0,5,11,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step161745 : Forces 14 118 15 [1,3,0,12,14,5,11,10,8,0,6,7,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step161746 : Forces 14 118 15 [1,3,0,12,0,5,11,10,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134773 : Forces 14 118 14 [1,3,0,12,0,5,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161744⟩, True.intro⟩, step161745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90716 : Forces 14 118 13 [1,3,0,12,0,5,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134773
  decide +kernel

theorem step90717 : Forces 14 118 13 [1,3,0,0,12,5,11,10,8,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step90718 : Forces 14 118 13 [1,3,0,0,0,5,11,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51739 : Forces 14 118 12 [1,3,0,0,0,5,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step90714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90715⟩, step90716⟩, step90717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51740 : Forces 14 118 12 [1,3,0,0,0,5,0,10,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step28108 : Forces 14 118 11 [1,3,0,0,0,5,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step51735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51736⟩, step51737⟩, step51738⟩, True.intro⟩, step51739⟩, True.intro⟩, True.intro⟩, step51740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28109 : Forces 14 118 11 [1,3,0,0,0,5,0,0,8,10,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step14911 : Forces 14 118 10 [1,3,0,0,0,5,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step28103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28104⟩, step28105⟩, step28106⟩, True.intro⟩, step28107⟩, step28108⟩, True.intro⟩, step28109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7186 : Forces 14 118 9 [1,3,0,0,0,5,0,0,8,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14911
  decide +kernel

theorem step7187 : Forces 14 118 9 [1,3,0,0,0,5,0,0,0,8,6,7,2] [] Required := by
  refine priced 10002 [(238,p 0x36aa241cc44d24418820c2),(238,p 0x2eaa241cc44d24418820c2),(953,p 0x2eaa241cc3cd24418820c2),(476,p 0x2eaa241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step3138 : Forces 14 118 8 [1,3,0,0,0,5,0,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3139 : Forces 14 118 8 [1,3,7,0,0,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(208,p 0x1b6554d120e61a58841842082102),(1667,p 0x1b5d54d11ce61a58841842082102),(208,p 0x1b5554d11ce61a2108),(209,p 0x1b55544f1ce61a2108),(208,p 0x1b55344f1ce61a2108),(417,p 0x1755344739c294a),(2291,p 0x55344739c294a),(417,p 0x154c8420294a)] ?_
  decide +kernel

theorem step14912 : Forces 14 118 10 [1,3,0,7,0,5,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step14913 : Forces 14 118 10 [1,3,9,7,0,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x1b5d54d120e61a3148),(1428,p 0x195554cf1ce61a2948),(1429,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step14914 : Forces 14 118 10 [1,3,0,7,9,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 9997 [(139,p 0xdb6db6a94730939441c834618830c2),(694,p 0xdb6daea92730839441c834618830c2),(278,p 0x36aa689e39cc)] ?_
  decide +kernel

end Pure14L118
