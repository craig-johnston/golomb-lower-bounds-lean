import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32106 : Forces 14 118 11 [1,3,0,0,0,6,9,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c44f34518828c2),(2,p 0x6db54a4a04a4e3cd24418820c2),(2,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step32107 : Forces 14 118 11 [1,3,10,0,0,6,9,8,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x36baa525025271e58841842082102),(1,p 0x6d54c94a06922106),(1,p 0x5d525291a2108)] ?_
  decide +kernel

theorem step59772 : Forces 14 118 12 [1,3,0,10,0,6,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step59773 : Forces 14 118 12 [1,3,11,10,0,6,9,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step59774 : Forces 14 118 12 [1,3,0,10,11,6,9,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step102786 : Forces 14 118 13 [1,3,0,10,0,6,9,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102787 : Forces 14 118 13 [1,3,12,10,0,6,9,8,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102788 : Forces 14 118 13 [1,3,0,10,12,6,9,8,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step102789 : Forces 14 118 13 [1,3,0,10,0,6,9,8,11,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102790 : Forces 14 118 13 [1,3,0,10,0,6,9,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59775 : Forces 14 118 12 [1,3,0,10,0,6,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102787⟩, True.intro⟩, step102788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102789⟩, step102790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102791 : Forces 14 118 13 [1,3,0,10,0,6,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102792 : Forces 14 118 13 [1,3,12,10,0,6,9,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102793 : Forces 14 118 13 [1,3,0,10,12,6,9,8,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step102794 : Forces 14 118 13 [1,3,0,10,0,6,9,8,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102795 : Forces 14 118 13 [1,3,0,10,0,6,9,8,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59776 : Forces 14 118 12 [1,3,0,10,0,6,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102792⟩, True.intro⟩, step102793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102794⟩, True.intro⟩, step102795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102796 : Forces 14 118 13 [1,3,0,10,0,6,9,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102797 : Forces 14 118 13 [1,3,12,10,0,6,9,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102798 : Forces 14 118 13 [1,3,0,10,12,6,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step143111 : Forces 14 118 14 [1,3,0,10,0,6,9,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step143112 : Forces 14 118 14 [1,3,13,10,0,6,9,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143113 : Forces 14 118 14 [1,3,0,10,13,6,9,8,12,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step143114 : Forces 14 118 14 [1,3,0,10,0,6,9,8,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step102799 : Forces 14 118 13 [1,3,0,10,0,6,9,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step143111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143112⟩, True.intro⟩, step143113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102800 : Forces 14 118 13 [1,3,0,10,0,6,9,8,0,12,11,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step59777 : Forces 14 118 12 [1,3,0,10,0,6,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step102796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102797⟩, True.intro⟩, step102798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102799⟩, step102800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32108 : Forces 14 118 11 [1,3,0,10,0,6,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59773⟩, True.intro⟩, step59774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59775⟩, step59776⟩, step59777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59778 : Forces 14 118 12 [1,3,0,0,10,6,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step59779 : Forces 14 118 12 [1,3,11,0,10,6,9,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step59780 : Forces 14 118 12 [1,3,0,11,10,6,9,8,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step102801 : Forces 14 118 13 [1,3,0,0,10,6,9,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102802 : Forces 14 118 13 [1,3,12,0,10,6,9,8,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102803 : Forces 14 118 13 [1,3,0,12,10,6,9,8,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step102804 : Forces 14 118 13 [1,3,0,0,10,6,9,8,11,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102805 : Forces 14 118 13 [1,3,0,0,10,6,9,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59781 : Forces 14 118 12 [1,3,0,0,10,6,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102802⟩, step102803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102804⟩, step102805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102806 : Forces 14 118 13 [1,3,0,0,10,6,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102807 : Forces 14 118 13 [1,3,12,0,10,6,9,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step102808 : Forces 14 118 13 [1,3,0,12,10,6,9,8,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step102809 : Forces 14 118 13 [1,3,0,0,10,6,9,8,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102810 : Forces 14 118 13 [1,3,0,0,10,6,9,8,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59782 : Forces 14 118 12 [1,3,0,0,10,6,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102807⟩, step102808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102809⟩, True.intro⟩, step102810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59783 : Forces 14 118 12 [1,3,0,0,10,6,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32109 : Forces 14 118 11 [1,3,0,0,10,6,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59779⟩, step59780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59781⟩, step59782⟩, step59783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59784 : Forces 14 118 12 [1,3,0,0,0,6,9,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step59785 : Forces 14 118 12 [1,3,11,0,0,6,9,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step102811 : Forces 14 118 13 [1,3,0,11,0,6,9,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102812 : Forces 14 118 13 [1,3,12,11,0,6,9,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step102813 : Forces 14 118 13 [1,3,0,11,12,6,9,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step143115 : Forces 14 118 14 [1,3,0,11,0,6,9,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143116 : Forces 14 118 14 [1,3,13,11,0,6,9,8,10,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step143117 : Forces 14 118 14 [1,3,0,11,13,6,9,8,10,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143118 : Forces 14 118 14 [1,3,0,11,0,6,9,8,10,12,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step102814 : Forces 14 118 13 [1,3,0,11,0,6,9,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step143115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143116⟩, True.intro⟩, step143117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102815 : Forces 14 118 13 [1,3,0,11,0,6,9,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59786 : Forces 14 118 12 [1,3,0,11,0,6,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102812⟩, True.intro⟩, step102813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102814⟩, step102815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59787 : Forces 14 118 12 [1,3,0,0,11,6,9,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step102816 : Forces 14 118 13 [1,3,0,0,0,6,9,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step102817 : Forces 14 118 13 [1,3,12,0,0,6,9,8,10,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143119 : Forces 14 118 14 [1,3,0,12,0,6,9,8,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143120 : Forces 14 118 14 [1,3,13,12,0,6,9,8,10,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step143121 : Forces 14 118 14 [1,3,0,12,13,6,9,8,10,11,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step143122 : Forces 14 118 14 [1,3,0,12,0,6,9,8,10,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step102818 : Forces 14 118 13 [1,3,0,12,0,6,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step143119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143120⟩, True.intro⟩, step143121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102819 : Forces 14 118 13 [1,3,0,0,12,6,9,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step102820 : Forces 14 118 13 [1,3,0,0,0,6,9,8,10,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59788 : Forces 14 118 12 [1,3,0,0,0,6,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step102816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102817⟩, step102818⟩, step102819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59789 : Forces 14 118 12 [1,3,0,0,0,6,9,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32110 : Forces 14 118 11 [1,3,0,0,0,6,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59785⟩, step59786⟩, step59787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59788⟩, step59789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59790 : Forces 14 118 12 [1,3,0,0,0,6,9,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step59791 : Forces 14 118 12 [1,3,11,0,0,6,9,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step102821 : Forces 14 118 13 [1,3,0,11,0,6,9,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102822 : Forces 14 118 13 [1,3,12,11,0,6,9,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step102823 : Forces 14 118 13 [1,3,0,11,12,6,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step143123 : Forces 14 118 14 [1,3,0,11,0,6,9,8,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143124 : Forces 14 118 14 [1,3,13,11,0,6,9,8,12,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step143125 : Forces 14 118 14 [1,3,0,11,13,6,9,8,12,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step143126 : Forces 14 118 14 [1,3,0,11,0,6,9,8,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102824 : Forces 14 118 13 [1,3,0,11,0,6,9,8,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step143123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143124⟩, True.intro⟩, step143125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102825 : Forces 14 118 13 [1,3,0,11,0,6,9,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59792 : Forces 14 118 12 [1,3,0,11,0,6,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102822⟩, True.intro⟩, step102823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102824⟩, True.intro⟩, step102825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59793 : Forces 14 118 12 [1,3,0,0,11,6,9,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step102826 : Forces 14 118 13 [1,3,0,0,0,6,9,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step102827 : Forces 14 118 13 [1,3,12,0,0,6,9,8,11,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143127 : Forces 14 118 14 [1,3,0,12,0,6,9,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143128 : Forces 14 118 14 [1,3,13,12,0,6,9,8,11,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step143129 : Forces 14 118 14 [1,3,0,12,13,6,9,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143130 : Forces 14 118 14 [1,3,0,12,0,6,9,8,11,10,13,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step102828 : Forces 14 118 13 [1,3,0,12,0,6,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step143127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143128⟩, True.intro⟩, step143129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143131 : Forces 14 118 14 [1,3,0,0,12,6,9,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143132 : Forces 14 118 14 [1,3,13,0,12,6,9,8,11,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step143133 : Forces 14 118 14 [1,3,0,13,12,6,9,8,11,10,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step143134 : Forces 14 118 14 [1,3,0,0,12,6,9,8,11,10,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102829 : Forces 14 118 13 [1,3,0,0,12,6,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step143131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143132⟩, step143133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102830 : Forces 14 118 13 [1,3,0,0,0,6,9,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59794 : Forces 14 118 12 [1,3,0,0,0,6,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step102826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102827⟩, step102828⟩, step102829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59795 : Forces 14 118 12 [1,3,0,0,0,6,9,8,0,10,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0xb94940949c4a4c44d24418820c2),(666,p 0x54a4a04a4e3cd24418820c2),(667,p 0x2a4a503cb1c318818c2)] ?_
  decide +kernel

theorem step32111 : Forces 14 118 11 [1,3,0,0,0,6,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59791⟩, step59792⟩, step59793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59794⟩, True.intro⟩, step59795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32112 : Forces 14 118 11 [1,3,0,0,0,6,9,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17396 : Forces 14 118 10 [1,3,0,0,0,6,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32107⟩, step32108⟩, step32109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32110⟩, step32111⟩, step32112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32113 : Forces 14 118 11 [1,3,0,0,0,6,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step59796 : Forces 14 118 12 [1,3,10,0,0,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step102831 : Forces 14 118 13 [1,3,10,11,0,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step102832 : Forces 14 118 13 [1,3,10,11,12,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step102833 : Forces 14 118 13 [1,3,10,11,0,6,12,8,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdae529229481a3148)] ?_
  decide +kernel

theorem step102834 : Forces 14 118 13 [1,3,10,11,0,6,0,8,9,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step102835 : Forces 14 118 13 [1,3,10,11,0,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59797 : Forces 14 118 12 [1,3,10,11,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102832⟩, True.intro⟩, step102833⟩, True.intro⟩, True.intro⟩, step102834⟩, step102835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59798 : Forces 14 118 12 [1,3,10,0,11,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step59799 : Forces 14 118 12 [1,3,10,0,0,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step102836 : Forces 14 118 13 [1,3,10,0,0,6,0,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176310 : Forces 14 118 16 [1,3,10,12,0,6,0,8,9,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step182340 : Forces 14 118 17 [1,3,10,12,15,6,0,8,9,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182341 : Forces 14 118 17 [1,3,10,12,15,6,16,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step182342 : Forces 14 118 17 [1,3,10,12,15,6,0,8,9,11,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176311 : Forces 14 118 16 [1,3,10,12,15,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step182340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182343 : Forces 14 118 17 [1,3,10,12,0,6,15,8,9,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182344 : Forces 14 118 17 [1,3,10,12,16,6,15,8,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step182345 : Forces 14 118 17 [1,3,10,12,0,6,15,8,9,11,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176312 : Forces 14 118 16 [1,3,10,12,0,6,15,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step182343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176313 : Forces 14 118 16 [1,3,10,12,0,6,0,8,9,11,15,5,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step165989 : Forces 14 118 15 [1,3,10,12,0,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step176310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176311⟩, True.intro⟩, step176312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143135 : Forces 14 118 14 [1,3,10,12,0,6,0,8,9,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165989
  decide +kernel

theorem step102837 : Forces 14 118 13 [1,3,10,12,0,6,0,8,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143135
  decide +kernel

theorem step176314 : Forces 14 118 16 [1,3,10,0,12,6,0,8,9,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176315 : Forces 14 118 16 [1,3,10,15,12,6,0,8,9,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182346 : Forces 14 118 17 [1,3,10,0,12,6,15,8,9,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182347 : Forces 14 118 17 [1,3,10,16,12,6,15,8,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step182348 : Forces 14 118 17 [1,3,10,0,12,6,15,8,9,11,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176316 : Forces 14 118 16 [1,3,10,0,12,6,15,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step182346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176317 : Forces 14 118 16 [1,3,10,0,12,6,0,8,9,11,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step165990 : Forces 14 118 15 [1,3,10,0,12,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step176314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176315⟩, True.intro⟩, True.intro⟩, step176316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143136 : Forces 14 118 14 [1,3,10,0,12,6,0,8,9,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165990
  decide +kernel

theorem step102838 : Forces 14 118 13 [1,3,10,0,12,6,0,8,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143136
  decide +kernel

theorem step102839 : Forces 14 118 13 [1,3,10,0,0,6,12,8,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step102840 : Forces 14 118 13 [1,3,10,0,0,6,0,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59800 : Forces 14 118 12 [1,3,10,0,0,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102837⟩, step102838⟩, True.intro⟩, step102839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59801 : Forces 14 118 12 [1,3,10,0,0,6,0,8,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step32114 : Forces 14 118 11 [1,3,10,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59797⟩, step59798⟩, True.intro⟩, step59799⟩, True.intro⟩, True.intro⟩, step59800⟩, step59801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59802 : Forces 14 118 12 [1,3,0,10,0,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step102841 : Forces 14 118 13 [1,3,11,10,0,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step102842 : Forces 14 118 13 [1,3,11,10,12,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step102843 : Forces 14 118 13 [1,3,11,10,0,6,12,8,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdae529229481a3148)] ?_
  decide +kernel

theorem step102844 : Forces 14 118 13 [1,3,11,10,0,6,0,8,9,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step102845 : Forces 14 118 13 [1,3,11,10,0,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59803 : Forces 14 118 12 [1,3,11,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102842⟩, True.intro⟩, step102843⟩, True.intro⟩, True.intro⟩, step102844⟩, step102845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59804 : Forces 14 118 12 [1,3,0,10,11,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step59805 : Forces 14 118 12 [1,3,0,10,0,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step102846 : Forces 14 118 13 [1,3,0,10,0,6,0,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step143137 : Forces 14 118 14 [1,3,12,10,0,6,0,8,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143138 : Forces 14 118 14 [1,3,12,10,13,6,0,8,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step143139 : Forces 14 118 14 [1,3,12,10,0,6,13,8,9,11,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a3148)] ?_
  decide +kernel

theorem step143140 : Forces 14 118 14 [1,3,12,10,0,6,0,8,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102847 : Forces 14 118 13 [1,3,12,10,0,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step143137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143138⟩, True.intro⟩, step143139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102848 : Forces 14 118 13 [1,3,0,10,12,6,0,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step102849 : Forces 14 118 13 [1,3,0,10,0,6,12,8,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step102850 : Forces 14 118 13 [1,3,0,10,0,6,0,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59806 : Forces 14 118 12 [1,3,0,10,0,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102847⟩, True.intro⟩, step102848⟩, True.intro⟩, step102849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102851 : Forces 14 118 13 [1,3,0,10,0,6,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step102852 : Forces 14 118 13 [1,3,12,10,0,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102853 : Forces 14 118 13 [1,3,0,10,12,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step102854 : Forces 14 118 13 [1,3,0,10,0,6,12,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step143141 : Forces 14 118 14 [1,3,0,10,0,6,0,8,9,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step143142 : Forces 14 118 14 [1,3,13,10,0,6,0,8,9,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step143143 : Forces 14 118 14 [1,3,0,10,13,6,0,8,9,12,11,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step143144 : Forces 14 118 14 [1,3,0,10,0,6,13,8,9,12,11,5,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step102855 : Forces 14 118 13 [1,3,0,10,0,6,0,8,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step143141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143142⟩, True.intro⟩, step143143⟩, True.intro⟩, step143144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59807 : Forces 14 118 12 [1,3,0,10,0,6,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step102851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102852⟩, True.intro⟩, step102853⟩, True.intro⟩, step102854⟩, True.intro⟩, True.intro⟩, step102855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32115 : Forces 14 118 11 [1,3,0,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59803⟩, True.intro⟩, step59804⟩, True.intro⟩, step59805⟩, True.intro⟩, True.intro⟩, step59806⟩, step59807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59808 : Forces 14 118 12 [1,3,0,0,10,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step102856 : Forces 14 118 13 [1,3,11,0,10,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step102857 : Forces 14 118 13 [1,3,11,12,10,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step102858 : Forces 14 118 13 [1,3,11,0,10,6,12,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step143145 : Forces 14 118 14 [1,3,11,0,10,6,0,8,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143146 : Forces 14 118 14 [1,3,11,13,10,6,0,8,9,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143147 : Forces 14 118 14 [1,3,11,0,10,6,13,8,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step143148 : Forces 14 118 14 [1,3,11,0,10,6,0,8,9,12,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step102859 : Forces 14 118 13 [1,3,11,0,10,6,0,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step143145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143146⟩, True.intro⟩, True.intro⟩, step143147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102860 : Forces 14 118 13 [1,3,11,0,10,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59809 : Forces 14 118 12 [1,3,11,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102857⟩, True.intro⟩, True.intro⟩, step102858⟩, True.intro⟩, True.intro⟩, step102859⟩, step102860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102861 : Forces 14 118 13 [1,3,0,11,10,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step102862 : Forces 14 118 13 [1,3,12,11,10,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step102863 : Forces 14 118 13 [1,3,0,11,10,6,12,8,9,0,0,5,2] [] Required := by
  refine priced 9997 [(278,p 0x6db35491aa40a51c528c34618830c2),(555,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step102864 : Forces 14 118 13 [1,3,0,11,10,6,0,8,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102865 : Forces 14 118 13 [1,3,0,11,10,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59810 : Forces 14 118 12 [1,3,0,11,10,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102863⟩, True.intro⟩, True.intro⟩, step102864⟩, step102865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59811 : Forces 14 118 12 [1,3,0,0,10,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step102866 : Forces 14 118 13 [1,3,0,0,10,6,0,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step102867 : Forces 14 118 13 [1,3,12,0,10,6,0,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step102868 : Forces 14 118 13 [1,3,0,12,10,6,0,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step102869 : Forces 14 118 13 [1,3,0,0,10,6,12,8,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step102870 : Forces 14 118 13 [1,3,0,0,10,6,0,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59812 : Forces 14 118 12 [1,3,0,0,10,6,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102867⟩, step102868⟩, True.intro⟩, True.intro⟩, step102869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59813 : Forces 14 118 12 [1,3,0,0,10,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32116 : Forces 14 118 11 [1,3,0,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59809⟩, step59810⟩, True.intro⟩, True.intro⟩, step59811⟩, True.intro⟩, True.intro⟩, step59812⟩, step59813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59814 : Forces 14 118 12 [1,3,0,0,0,6,10,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step59815 : Forces 14 118 12 [1,3,11,0,0,6,10,8,9,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x1b294a1a2108),(833,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step102871 : Forces 14 118 13 [1,3,0,11,0,6,10,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102872 : Forces 14 118 13 [1,3,12,11,0,6,10,8,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step102873 : Forces 14 118 13 [1,3,0,11,12,6,10,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step143149 : Forces 14 118 14 [1,3,0,11,0,6,10,8,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143150 : Forces 14 118 14 [1,3,13,11,0,6,10,8,9,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step143151 : Forces 14 118 14 [1,3,0,11,13,6,10,8,9,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143152 : Forces 14 118 14 [1,3,0,11,0,6,10,8,9,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102874 : Forces 14 118 13 [1,3,0,11,0,6,10,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step143149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143150⟩, True.intro⟩, step143151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102875 : Forces 14 118 13 [1,3,0,11,0,6,10,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59816 : Forces 14 118 12 [1,3,0,11,0,6,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102872⟩, True.intro⟩, step102873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102874⟩, step102875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59817 : Forces 14 118 12 [1,3,0,0,11,6,10,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step102876 : Forces 14 118 13 [1,3,0,0,0,6,10,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step102877 : Forces 14 118 13 [1,3,12,0,0,6,10,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143153 : Forces 14 118 14 [1,3,0,12,0,6,10,8,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143154 : Forces 14 118 14 [1,3,13,12,0,6,10,8,9,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step143155 : Forces 14 118 14 [1,3,0,12,13,6,10,8,9,11,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step143156 : Forces 14 118 14 [1,3,0,12,0,6,10,8,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102878 : Forces 14 118 13 [1,3,0,12,0,6,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step143153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143154⟩, True.intro⟩, step143155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102879 : Forces 14 118 13 [1,3,0,0,12,6,10,8,9,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step102880 : Forces 14 118 13 [1,3,0,0,0,6,10,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step59818 : Forces 14 118 12 [1,3,0,0,0,6,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102877⟩, step102878⟩, step102879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59819 : Forces 14 118 12 [1,3,0,0,0,6,10,8,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32117 : Forces 14 118 11 [1,3,0,0,0,6,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59815⟩, step59816⟩, step59817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59818⟩, step59819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59820 : Forces 14 118 12 [1,3,0,0,0,6,0,8,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step102881 : Forces 14 118 13 [1,3,11,0,0,6,0,8,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step102882 : Forces 14 118 13 [1,3,11,12,0,6,0,8,9,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step143157 : Forces 14 118 14 [1,3,11,0,12,6,0,8,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143158 : Forces 14 118 14 [1,3,11,13,12,6,0,8,9,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step143159 : Forces 14 118 14 [1,3,11,0,12,6,13,8,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step143160 : Forces 14 118 14 [1,3,11,0,12,6,0,8,9,10,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102883 : Forces 14 118 13 [1,3,11,0,12,6,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step143157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143158⟩, True.intro⟩, True.intro⟩, step143159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143161 : Forces 14 118 14 [1,3,11,0,0,6,12,8,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step143162 : Forces 14 118 14 [1,3,11,13,0,6,12,8,9,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step143163 : Forces 14 118 14 [1,3,11,0,13,6,12,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143164 : Forces 14 118 14 [1,3,11,0,0,6,12,8,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102884 : Forces 14 118 13 [1,3,11,0,0,6,12,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step143161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143162⟩, step143163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102885 : Forces 14 118 13 [1,3,11,0,0,6,0,8,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59821 : Forces 14 118 12 [1,3,11,0,0,6,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step102881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102882⟩, step102883⟩, True.intro⟩, step102884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102886 : Forces 14 118 13 [1,3,0,11,0,6,0,8,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step102887 : Forces 14 118 13 [1,3,12,11,0,6,0,8,9,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step102888 : Forces 14 118 13 [1,3,0,11,12,6,0,8,9,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step143165 : Forces 14 118 14 [1,3,0,11,0,6,12,8,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143166 : Forces 14 118 14 [1,3,13,11,0,6,12,8,9,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step143167 : Forces 14 118 14 [1,3,0,11,13,6,12,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143168 : Forces 14 118 14 [1,3,0,11,0,6,12,8,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102889 : Forces 14 118 13 [1,3,0,11,0,6,12,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step143165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143166⟩, True.intro⟩, step143167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102890 : Forces 14 118 13 [1,3,0,11,0,6,0,8,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59822 : Forces 14 118 12 [1,3,0,11,0,6,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step102886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102887⟩, True.intro⟩, step102888⟩, True.intro⟩, step102889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59823 : Forces 14 118 12 [1,3,0,0,11,6,0,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step59824 : Forces 14 118 12 [1,3,0,0,0,6,11,8,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59825 : Forces 14 118 12 [1,3,0,0,0,6,0,8,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32118 : Forces 14 118 11 [1,3,0,0,0,6,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step59820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59821⟩, step59822⟩, step59823⟩, True.intro⟩, step59824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32119 : Forces 14 118 11 [1,3,0,0,0,6,0,8,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17397 : Forces 14 118 10 [1,3,0,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32114⟩, step32115⟩, step32116⟩, True.intro⟩, step32117⟩, True.intro⟩, True.intro⟩, step32118⟩, step32119⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
