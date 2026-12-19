import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40856 : Forces 14 118 11 [1,6,9,0,0,0,8,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step40857 : Forces 14 118 11 [1,6,9,10,0,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8caa520e44f18a40a51852882942),(715,p 0x1b356a2aa9483913c62902946)] ?_
  decide +kernel

theorem step78612 : Forces 14 118 12 [1,6,9,0,10,0,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78613 : Forces 14 118 12 [1,6,9,11,10,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b5ca41ca9062873103186),(550,p 0xd9ab51b5ca41c99062873103186),(31,p 0x6cd5a8daa520e4c83143188),(168,p 0x6cd5a8caa4a0e4473143188),(321,p 0x6cd5a8aaa4a0e4473143188),(107,p 0x366ad4555210722398a),(31,p 0x548420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step126787 : Forces 14 118 13 [1,6,9,0,10,11,8,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126788 : Forces 14 118 13 [1,6,9,12,10,11,8,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step157763 : Forces 14 118 14 [1,6,9,0,10,11,8,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157764 : Forces 14 118 14 [1,6,9,13,10,11,8,12,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step157765 : Forces 14 118 14 [1,6,9,0,10,11,8,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step157766 : Forces 14 118 14 [1,6,9,0,10,11,8,12,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126789 : Forces 14 118 13 [1,6,9,0,10,11,8,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157765⟩, True.intro⟩, step157766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126790 : Forces 14 118 13 [1,6,9,0,10,11,8,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126791 : Forces 14 118 13 [1,6,9,0,10,11,8,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78614 : Forces 14 118 12 [1,6,9,0,10,11,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126789⟩, step126790⟩, True.intro⟩, step126791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126792 : Forces 14 118 13 [1,6,9,0,10,0,8,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126793 : Forces 14 118 13 [1,6,9,12,10,0,8,11,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c99062873103186),(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step157767 : Forces 14 118 14 [1,6,9,0,10,12,8,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157768 : Forces 14 118 14 [1,6,9,13,10,12,8,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step172332 : Forces 14 118 15 [1,6,9,0,10,12,8,11,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172333 : Forces 14 118 15 [1,6,9,14,10,12,8,11,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step172334 : Forces 14 118 15 [1,6,9,0,10,12,8,11,13,4,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step157769 : Forces 14 118 14 [1,6,9,0,10,12,8,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157770 : Forces 14 118 14 [1,6,9,0,10,12,8,11,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126794 : Forces 14 118 13 [1,6,9,0,10,12,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157769⟩, True.intro⟩, step157770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126795 : Forces 14 118 13 [1,6,9,0,10,0,8,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126796 : Forces 14 118 13 [1,6,9,0,10,0,8,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78615 : Forces 14 118 12 [1,6,9,0,10,0,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126793⟩, True.intro⟩, step126794⟩, True.intro⟩, True.intro⟩, step126795⟩, True.intro⟩, step126796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78616 : Forces 14 118 12 [1,6,9,0,10,0,8,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78617 : Forces 14 118 12 [1,6,9,0,10,0,8,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40858 : Forces 14 118 11 [1,6,9,0,10,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78613⟩, True.intro⟩, step78614⟩, True.intro⟩, step78615⟩, step78616⟩, True.intro⟩, step78617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78618 : Forces 14 118 12 [1,6,9,0,0,10,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step126797 : Forces 14 118 13 [1,6,9,11,0,10,8,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step126798 : Forces 14 118 13 [1,6,9,11,12,10,8,0,0,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a36c94838a418420a),(1,p 0x1b356a36b94838a418420a),(3,p 0x1b356a36b948389418420a),(1,p 0x1b356a36a948389418420a),(1,p 0x1b356a36a948388418420a),(1,p 0x1b356a2ea948388418420a),(4,p 0xd9ab51554841c420c),(2,p 0x4210)] ?_
  decide +kernel

theorem step126799 : Forces 14 118 13 [1,6,9,11,0,10,8,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step126800 : Forces 14 118 13 [1,6,9,11,0,10,8,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126801 : Forces 14 118 13 [1,6,9,11,0,10,8,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78619 : Forces 14 118 12 [1,6,9,11,0,10,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126798⟩, True.intro⟩, True.intro⟩, step126799⟩, step126800⟩, True.intro⟩, step126801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126802 : Forces 14 118 13 [1,6,9,0,11,10,8,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126803 : Forces 14 118 13 [1,6,9,12,11,10,8,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step157771 : Forces 14 118 14 [1,6,9,0,11,10,8,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157772 : Forces 14 118 14 [1,6,9,13,11,10,8,12,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step157773 : Forces 14 118 14 [1,6,9,0,11,10,8,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step157774 : Forces 14 118 14 [1,6,9,0,11,10,8,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126804 : Forces 14 118 13 [1,6,9,0,11,10,8,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157773⟩, True.intro⟩, step157774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126805 : Forces 14 118 13 [1,6,9,0,11,10,8,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126806 : Forces 14 118 13 [1,6,9,0,11,10,8,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78620 : Forces 14 118 12 [1,6,9,0,11,10,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126804⟩, step126805⟩, True.intro⟩, step126806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126807 : Forces 14 118 13 [1,6,9,0,0,10,8,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126808 : Forces 14 118 13 [1,6,9,12,0,10,8,11,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e3c62902946)] ?_
  decide +kernel

theorem step157775 : Forces 14 118 14 [1,6,9,0,12,10,8,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157776 : Forces 14 118 14 [1,6,9,13,12,10,8,11,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step172335 : Forces 14 118 15 [1,6,9,0,12,10,8,11,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172336 : Forces 14 118 15 [1,6,9,14,12,10,8,11,13,4,0,3,2] [] Required := by
  refine collision 3 6 6 10 36 ?_
  decide +kernel

theorem step172337 : Forces 14 118 15 [1,6,9,0,12,10,8,11,13,4,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step157777 : Forces 14 118 14 [1,6,9,0,12,10,8,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157778 : Forces 14 118 14 [1,6,9,0,12,10,8,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126809 : Forces 14 118 13 [1,6,9,0,12,10,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157777⟩, True.intro⟩, step157778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126810 : Forces 14 118 13 [1,6,9,0,0,10,8,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126811 : Forces 14 118 13 [1,6,9,0,0,10,8,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78621 : Forces 14 118 12 [1,6,9,0,0,10,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126808⟩, step126809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126810⟩, True.intro⟩, step126811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78622 : Forces 14 118 12 [1,6,9,0,0,10,8,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78623 : Forces 14 118 12 [1,6,9,0,0,10,8,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40859 : Forces 14 118 11 [1,6,9,0,0,10,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78619⟩, step78620⟩, True.intro⟩, True.intro⟩, step78621⟩, step78622⟩, True.intro⟩, step78623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78624 : Forces 14 118 12 [1,6,9,0,0,0,8,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step78625 : Forces 14 118 12 [1,6,9,11,0,0,8,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b356a2a525029272278c520528c2944),(556,p 0xd9ab51529281293913452902946)] ?_
  decide +kernel

theorem step126812 : Forces 14 118 13 [1,6,9,0,11,0,8,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126813 : Forces 14 118 13 [1,6,9,12,11,0,8,10,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e4473143188)] ?_
  decide +kernel

theorem step157779 : Forces 14 118 14 [1,6,9,0,11,12,8,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157780 : Forces 14 118 14 [1,6,9,13,11,12,8,10,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step157781 : Forces 14 118 14 [1,6,9,0,11,12,8,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step157782 : Forces 14 118 14 [1,6,9,0,11,12,8,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126814 : Forces 14 118 13 [1,6,9,0,11,12,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157781⟩, True.intro⟩, step157782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126815 : Forces 14 118 13 [1,6,9,0,11,0,8,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126816 : Forces 14 118 13 [1,6,9,0,11,0,8,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78626 : Forces 14 118 12 [1,6,9,0,11,0,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126813⟩, True.intro⟩, step126814⟩, True.intro⟩, True.intro⟩, step126815⟩, True.intro⟩, step126816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126817 : Forces 14 118 13 [1,6,9,0,0,11,8,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126818 : Forces 14 118 13 [1,6,9,12,0,11,8,10,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e3c62902946)] ?_
  decide +kernel

theorem step157783 : Forces 14 118 14 [1,6,9,0,12,11,8,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157784 : Forces 14 118 14 [1,6,9,13,12,11,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step157785 : Forces 14 118 14 [1,6,9,0,12,11,8,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step157786 : Forces 14 118 14 [1,6,9,0,12,11,8,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126819 : Forces 14 118 13 [1,6,9,0,12,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157785⟩, True.intro⟩, step157786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126820 : Forces 14 118 13 [1,6,9,0,0,11,8,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126821 : Forces 14 118 13 [1,6,9,0,0,11,8,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78627 : Forces 14 118 12 [1,6,9,0,0,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126818⟩, step126819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126820⟩, True.intro⟩, step126821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78628 : Forces 14 118 12 [1,6,9,0,0,0,8,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78629 : Forces 14 118 12 [1,6,9,0,0,0,8,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40860 : Forces 14 118 11 [1,6,9,0,0,0,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78625⟩, step78626⟩, step78627⟩, True.intro⟩, True.intro⟩, step78628⟩, True.intro⟩, step78629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40861 : Forces 14 118 11 [1,6,9,0,0,0,8,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c89e68a41842082102),(2,p 0x84206962108),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step40862 : Forces 14 118 11 [1,6,9,0,0,0,8,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21832 : Forces 14 118 10 [1,6,9,0,0,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40857⟩, step40858⟩, step40859⟩, True.intro⟩, step40860⟩, step40861⟩, True.intro⟩, step40862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40863 : Forces 14 118 11 [1,6,0,9,0,0,8,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40864 : Forces 14 118 11 [1,6,10,9,0,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8caa520e44f18a40a51852882942),(715,p 0x1b356a2aa9483913c62902946)] ?_
  decide +kernel

theorem step40865 : Forces 14 118 11 [1,6,0,9,10,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step78630 : Forces 14 118 12 [1,6,0,9,0,10,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78631 : Forces 14 118 12 [1,6,11,9,0,10,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step78632 : Forces 14 118 12 [1,6,0,9,11,10,8,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step126822 : Forces 14 118 13 [1,6,0,9,0,10,8,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126823 : Forces 14 118 13 [1,6,12,9,0,10,8,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157787 : Forces 14 118 14 [1,6,0,9,12,10,8,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157788 : Forces 14 118 14 [1,6,13,9,12,10,8,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157789 : Forces 14 118 14 [1,6,0,9,12,10,8,11,13,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step157790 : Forces 14 118 14 [1,6,0,9,12,10,8,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126824 : Forces 14 118 13 [1,6,0,9,12,10,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157789⟩, True.intro⟩, step157790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126825 : Forces 14 118 13 [1,6,0,9,0,10,8,11,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126826 : Forces 14 118 13 [1,6,0,9,0,10,8,11,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step78633 : Forces 14 118 12 [1,6,0,9,0,10,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126823⟩, True.intro⟩, step126824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126825⟩, True.intro⟩, step126826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78634 : Forces 14 118 12 [1,6,0,9,0,10,8,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78635 : Forces 14 118 12 [1,6,0,9,0,10,8,0,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step40866 : Forces 14 118 11 [1,6,0,9,0,10,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78631⟩, True.intro⟩, step78632⟩, True.intro⟩, True.intro⟩, step78633⟩, step78634⟩, True.intro⟩, step78635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78636 : Forces 14 118 12 [1,6,0,9,0,0,8,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step78637 : Forces 14 118 12 [1,6,11,9,0,0,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step78638 : Forces 14 118 12 [1,6,0,9,11,0,8,10,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step126827 : Forces 14 118 13 [1,6,0,9,0,11,8,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126828 : Forces 14 118 13 [1,6,12,9,0,11,8,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157791 : Forces 14 118 14 [1,6,0,9,12,11,8,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157792 : Forces 14 118 14 [1,6,13,9,12,11,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step157793 : Forces 14 118 14 [1,6,0,9,12,11,8,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step157794 : Forces 14 118 14 [1,6,0,9,12,11,8,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126829 : Forces 14 118 13 [1,6,0,9,12,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157793⟩, True.intro⟩, step157794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126830 : Forces 14 118 13 [1,6,0,9,0,11,8,10,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126831 : Forces 14 118 13 [1,6,0,9,0,11,8,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78639 : Forces 14 118 12 [1,6,0,9,0,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126828⟩, True.intro⟩, step126829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126830⟩, True.intro⟩, step126831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78640 : Forces 14 118 12 [1,6,0,9,0,0,8,10,11,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4aa239482c518828c2),(1,p 0xd9ab50b5a489e31482c418820c2)] ?_
  decide +kernel

theorem step78641 : Forces 14 118 12 [1,6,0,9,0,0,8,10,0,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step40867 : Forces 14 118 11 [1,6,0,9,0,0,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78637⟩, True.intro⟩, step78638⟩, step78639⟩, True.intro⟩, True.intro⟩, step78640⟩, True.intro⟩, step78641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40868 : Forces 14 118 11 [1,6,0,9,0,0,8,0,10,4,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step40869 : Forces 14 118 11 [1,6,0,9,0,0,8,0,0,4,10,3,2] [] Required := by
  refine priced 10001 [(278,p 0x1b54a41c8a239482c518828c2),(555,p 0x1b54a41c8a239482c418820c2),(556,p 0x154c941c89e294824418820c2),(278,p 0x26890838f2c529018c6)] ?_
  decide +kernel

theorem step21833 : Forces 14 118 10 [1,6,0,9,0,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40864⟩, True.intro⟩, step40865⟩, step40866⟩, True.intro⟩, step40867⟩, step40868⟩, True.intro⟩, step40869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40870 : Forces 14 118 11 [1,6,0,0,9,0,8,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step78642 : Forces 14 118 12 [1,6,10,0,9,0,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78643 : Forces 14 118 12 [1,6,10,11,9,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b5ca41ca9062873103186),(550,p 0xd9ab51b5ca41c99062873103186),(31,p 0x6cd5a8daa520e4c83143188),(168,p 0x6cd5a8caa4a0e4473143188),(321,p 0x6cd5a8aaa4a0e4473143188),(107,p 0x366ad4555210722398a),(31,p 0x548420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step126832 : Forces 14 118 13 [1,6,10,0,9,11,8,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126833 : Forces 14 118 13 [1,6,10,12,9,11,8,0,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step126834 : Forces 14 118 13 [1,6,10,0,9,11,8,12,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126835 : Forces 14 118 13 [1,6,10,0,9,11,8,0,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126836 : Forces 14 118 13 [1,6,10,0,9,11,8,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78644 : Forces 14 118 12 [1,6,10,0,9,11,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126834⟩, step126835⟩, True.intro⟩, step126836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126837 : Forces 14 118 13 [1,6,10,0,9,0,8,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126838 : Forces 14 118 13 [1,6,10,12,9,0,8,11,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e4473143188)] ?_
  decide +kernel

theorem step157795 : Forces 14 118 14 [1,6,10,0,9,12,8,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157796 : Forces 14 118 14 [1,6,10,13,9,12,8,11,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step157797 : Forces 14 118 14 [1,6,10,0,9,12,8,11,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step157798 : Forces 14 118 14 [1,6,10,0,9,12,8,11,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step126839 : Forces 14 118 13 [1,6,10,0,9,12,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157797⟩, True.intro⟩, step157798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126840 : Forces 14 118 13 [1,6,10,0,9,0,8,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step126841 : Forces 14 118 13 [1,6,10,0,9,0,8,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78645 : Forces 14 118 12 [1,6,10,0,9,0,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126838⟩, True.intro⟩, step126839⟩, True.intro⟩, True.intro⟩, step126840⟩, True.intro⟩, step126841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126842 : Forces 14 118 13 [1,6,10,0,9,0,8,0,11,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step126843 : Forces 14 118 13 [1,6,10,12,9,0,8,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c99062873103186)] ?_
  decide +kernel

theorem step157799 : Forces 14 118 14 [1,6,10,0,9,12,8,0,11,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157800 : Forces 14 118 14 [1,6,10,13,9,12,8,0,11,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step157801 : Forces 14 118 14 [1,6,10,0,9,12,8,13,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157802 : Forces 14 118 14 [1,6,10,0,9,12,8,0,11,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step126844 : Forces 14 118 13 [1,6,10,0,9,12,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step157799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157801⟩, True.intro⟩, True.intro⟩, step157802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126845 : Forces 14 118 13 [1,6,10,0,9,0,8,12,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step126846 : Forces 14 118 13 [1,6,10,0,9,0,8,0,11,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78646 : Forces 14 118 12 [1,6,10,0,9,0,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step126842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126843⟩, True.intro⟩, step126844⟩, True.intro⟩, step126845⟩, True.intro⟩, True.intro⟩, step126846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78647 : Forces 14 118 12 [1,6,10,0,9,0,8,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40871 : Forces 14 118 11 [1,6,10,0,9,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78643⟩, True.intro⟩, step78644⟩, True.intro⟩, step78645⟩, step78646⟩, True.intro⟩, step78647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40872 : Forces 14 118 11 [1,6,0,10,9,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step78648 : Forces 14 118 12 [1,6,0,0,9,10,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step78649 : Forces 14 118 12 [1,6,11,0,9,10,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step78650 : Forces 14 118 12 [1,6,0,11,9,10,8,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step78651 : Forces 14 118 12 [1,6,0,0,9,10,8,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step126847 : Forces 14 118 13 [1,6,0,0,9,10,8,0,11,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step126848 : Forces 14 118 13 [1,6,12,0,9,10,8,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step126849 : Forces 14 118 13 [1,6,0,12,9,10,8,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126850 : Forces 14 118 13 [1,6,0,0,9,10,8,12,11,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126851 : Forces 14 118 13 [1,6,0,0,9,10,8,0,11,4,12,3,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step78652 : Forces 14 118 12 [1,6,0,0,9,10,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step126847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126848⟩, step126849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126850⟩, True.intro⟩, True.intro⟩, step126851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78653 : Forces 14 118 12 [1,6,0,0,9,10,8,0,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step40873 : Forces 14 118 11 [1,6,0,0,9,10,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78649⟩, step78650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78651⟩, step78652⟩, True.intro⟩, step78653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78654 : Forces 14 118 12 [1,6,0,0,9,0,8,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step78655 : Forces 14 118 12 [1,6,11,0,9,0,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step78656 : Forces 14 118 12 [1,6,0,11,9,0,8,10,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step126852 : Forces 14 118 13 [1,6,0,0,9,11,8,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126853 : Forces 14 118 13 [1,6,12,0,9,11,8,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157803 : Forces 14 118 14 [1,6,0,12,9,11,8,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157804 : Forces 14 118 14 [1,6,13,12,9,11,8,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157805 : Forces 14 118 14 [1,6,0,12,9,11,8,10,13,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step157806 : Forces 14 118 14 [1,6,0,12,9,11,8,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126854 : Forces 14 118 13 [1,6,0,12,9,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157805⟩, True.intro⟩, step157806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126855 : Forces 14 118 13 [1,6,0,0,9,11,8,10,12,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab40f34518828c2),(454,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step126856 : Forces 14 118 13 [1,6,0,0,9,11,8,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78657 : Forces 14 118 12 [1,6,0,0,9,11,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126853⟩, step126854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126855⟩, True.intro⟩, step126856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78658 : Forces 14 118 12 [1,6,0,0,9,0,8,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step78659 : Forces 14 118 12 [1,6,0,0,9,0,8,10,0,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step40874 : Forces 14 118 11 [1,6,0,0,9,0,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78655⟩, step78656⟩, True.intro⟩, step78657⟩, True.intro⟩, True.intro⟩, step78658⟩, True.intro⟩, step78659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40875 : Forces 14 118 11 [1,6,0,0,9,0,8,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41ca90628f34518828c2),(263,p 0x6cd5a86ad254a41c990628d2c518828c2),(264,p 0x6cd5a86ad254a41c88e628d2c418820c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step40876 : Forces 14 118 11 [1,6,0,0,9,0,8,0,0,4,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21834 : Forces 14 118 10 [1,6,0,0,9,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40871⟩, step40872⟩, True.intro⟩, step40873⟩, True.intro⟩, step40874⟩, step40875⟩, True.intro⟩, step40876⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
