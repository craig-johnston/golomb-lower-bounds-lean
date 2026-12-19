import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95222 : Forces 13 101 10 [3,1,0,0,0,5,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step95223 : Forces 13 101 10 [3,1,9,0,0,5,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x32ca64a0e21061e68841842082102),(1428,p 0x154d121071a2108)] ?_
  decide +kernel

theorem step159637 : Forces 13 101 11 [3,1,0,9,0,5,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159638 : Forces 13 101 11 [3,1,10,9,0,5,7,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step243756 : Forces 13 101 12 [3,1,0,9,10,5,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step243757 : Forces 13 101 12 [3,1,11,9,10,5,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398847 : Forces 13 101 14 [3,1,0,9,10,5,7,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398848 : Forces 13 101 14 [3,1,13,9,10,5,7,11,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step398849 : Forces 13 101 14 [3,1,0,9,10,5,7,11,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step398850 : Forces 13 101 14 [3,1,0,9,10,5,7,11,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step339607 : Forces 13 101 13 [3,1,0,9,10,5,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step398847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398849⟩, step398850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243758 : Forces 13 101 12 [3,1,0,9,10,5,7,11,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339607
  decide +kernel

theorem step398851 : Forces 13 101 14 [3,1,0,9,10,5,7,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398852 : Forces 13 101 14 [3,1,13,9,10,5,7,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step398853 : Forces 13 101 14 [3,1,0,9,10,5,7,13,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step398854 : Forces 13 101 14 [3,1,0,9,10,5,7,0,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step339608 : Forces 13 101 13 [3,1,0,9,10,5,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step398851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398853⟩, True.intro⟩, step398854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243759 : Forces 13 101 12 [3,1,0,9,10,5,7,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339608
  decide +kernel

theorem step243760 : Forces 13 101 12 [3,1,0,9,10,5,7,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step159639 : Forces 13 101 11 [3,1,0,9,10,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step243756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243758⟩, step243759⟩, step243760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243761 : Forces 13 101 12 [3,1,0,9,0,5,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243762 : Forces 13 101 12 [3,1,11,9,0,5,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398855 : Forces 13 101 14 [3,1,0,9,11,5,7,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398856 : Forces 13 101 14 [3,1,13,9,11,5,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step398857 : Forces 13 101 14 [3,1,0,9,11,5,7,10,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step430174 : Forces 13 101 15 [3,1,0,9,11,5,7,10,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430175 : Forces 13 101 15 [3,1,14,9,11,5,7,10,0,13,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step430176 : Forces 13 101 15 [3,1,0,9,11,5,7,10,14,13,6,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step398858 : Forces 13 101 14 [3,1,0,9,11,5,7,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step430174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339609 : Forces 13 101 13 [3,1,0,9,11,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step398855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398857⟩, step398858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243763 : Forces 13 101 12 [3,1,0,9,11,5,7,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339609
  decide +kernel

theorem step398859 : Forces 13 101 14 [3,1,0,9,0,5,7,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398860 : Forces 13 101 14 [3,1,13,9,0,5,7,10,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step398861 : Forces 13 101 14 [3,1,0,9,13,5,7,10,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step398862 : Forces 13 101 14 [3,1,0,9,0,5,7,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339610 : Forces 13 101 13 [3,1,0,9,0,5,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step398859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398860⟩, True.intro⟩, step398861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243764 : Forces 13 101 12 [3,1,0,9,0,5,7,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339610
  decide +kernel

theorem step243765 : Forces 13 101 12 [3,1,0,9,0,5,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159640 : Forces 13 101 11 [3,1,0,9,0,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step243761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243762⟩, True.intro⟩, step243763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243764⟩, step243765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243766 : Forces 13 101 12 [3,1,0,9,0,5,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243767 : Forces 13 101 12 [3,1,11,9,0,5,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398863 : Forces 13 101 14 [3,1,0,9,11,5,7,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398864 : Forces 13 101 14 [3,1,13,9,11,5,7,0,10,0,6,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step398865 : Forces 13 101 14 [3,1,0,9,11,5,7,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step398866 : Forces 13 101 14 [3,1,0,9,11,5,7,0,10,13,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step339611 : Forces 13 101 13 [3,1,0,9,11,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step398863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398865⟩, True.intro⟩, step398866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243768 : Forces 13 101 12 [3,1,0,9,11,5,7,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339611
  decide +kernel

theorem step398867 : Forces 13 101 14 [3,1,0,9,0,5,7,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398868 : Forces 13 101 14 [3,1,13,9,0,5,7,11,10,0,6,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step398869 : Forces 13 101 14 [3,1,0,9,13,5,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step398870 : Forces 13 101 14 [3,1,0,9,0,5,7,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339612 : Forces 13 101 13 [3,1,0,9,0,5,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step398867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398868⟩, True.intro⟩, step398869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243769 : Forces 13 101 12 [3,1,0,9,0,5,7,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339612
  decide +kernel

theorem step398871 : Forces 13 101 14 [3,1,0,9,0,5,7,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398872 : Forces 13 101 14 [3,1,13,9,0,5,7,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398873 : Forces 13 101 14 [3,1,0,9,13,5,7,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step430177 : Forces 13 101 15 [3,1,0,9,0,5,7,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430178 : Forces 13 101 15 [3,1,14,9,0,5,7,13,10,11,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step430179 : Forces 13 101 15 [3,1,0,9,14,5,7,13,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step398874 : Forces 13 101 14 [3,1,0,9,0,5,7,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step430177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430178⟩, True.intro⟩, step430179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339613 : Forces 13 101 13 [3,1,0,9,0,5,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step398871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398872⟩, True.intro⟩, step398873⟩, True.intro⟩, True.intro⟩, step398874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243770 : Forces 13 101 12 [3,1,0,9,0,5,7,0,10,11,6,2] [] Required := by
  refine advance 5 7 ?_ step339613
  decide +kernel

theorem step159641 : Forces 13 101 11 [3,1,0,9,0,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step243766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243767⟩, True.intro⟩, step243768⟩, True.intro⟩, True.intro⟩, step243769⟩, True.intro⟩, step243770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243771 : Forces 13 101 12 [3,1,0,9,0,5,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step243772 : Forces 13 101 12 [3,1,11,9,0,5,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step243773 : Forces 13 101 12 [3,1,0,9,11,5,7,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step243774 : Forces 13 101 12 [3,1,0,9,0,5,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step398875 : Forces 13 101 14 [3,1,0,9,0,5,7,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398876 : Forces 13 101 14 [3,1,13,9,0,5,7,0,11,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x26420e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step398877 : Forces 13 101 14 [3,1,0,9,13,5,7,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step430180 : Forces 13 101 15 [3,1,0,9,0,5,7,13,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430181 : Forces 13 101 15 [3,1,14,9,0,5,7,13,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443604 : Forces 13 101 16 [3,1,0,9,14,5,7,13,11,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step443605 : Forces 13 101 16 [3,1,15,9,14,5,7,13,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step430182 : Forces 13 101 15 [3,1,0,9,14,5,7,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step443604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398878 : Forces 13 101 14 [3,1,0,9,0,5,7,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step430180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430181⟩, True.intro⟩, step430182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339614 : Forces 13 101 13 [3,1,0,9,0,5,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step398875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398876⟩, True.intro⟩, step398877⟩, True.intro⟩, True.intro⟩, step398878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243775 : Forces 13 101 12 [3,1,0,9,0,5,7,0,11,10,6,2] [] Required := by
  refine advance 5 7 ?_ step339614
  decide +kernel

theorem step159642 : Forces 13 101 11 [3,1,0,9,0,5,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step243771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243772⟩, True.intro⟩, step243773⟩, True.intro⟩, True.intro⟩, step243774⟩, step243775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95224 : Forces 13 101 10 [3,1,0,9,0,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step159637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159638⟩, True.intro⟩, step159639⟩, True.intro⟩, True.intro⟩, step159640⟩, step159641⟩, step159642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159643 : Forces 13 101 11 [3,1,0,0,9,5,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step159644 : Forces 13 101 11 [3,1,10,0,9,5,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step243776 : Forces 13 101 12 [3,1,0,10,9,5,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step243777 : Forces 13 101 12 [3,1,11,10,9,5,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398879 : Forces 13 101 14 [3,1,0,10,9,5,7,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398880 : Forces 13 101 14 [3,1,13,10,9,5,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step398881 : Forces 13 101 14 [3,1,0,10,9,5,7,11,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step398882 : Forces 13 101 14 [3,1,0,10,9,5,7,11,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step339615 : Forces 13 101 13 [3,1,0,10,9,5,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step398879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398881⟩, step398882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243778 : Forces 13 101 12 [3,1,0,10,9,5,7,11,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339615
  decide +kernel

theorem step398883 : Forces 13 101 14 [3,1,0,10,9,5,7,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398884 : Forces 13 101 14 [3,1,13,10,9,5,7,0,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step398885 : Forces 13 101 14 [3,1,0,10,9,5,7,13,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step398886 : Forces 13 101 14 [3,1,0,10,9,5,7,0,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step339616 : Forces 13 101 13 [3,1,0,10,9,5,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step398883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398885⟩, True.intro⟩, step398886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243779 : Forces 13 101 12 [3,1,0,10,9,5,7,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339616
  decide +kernel

theorem step243780 : Forces 13 101 12 [3,1,0,10,9,5,7,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step159645 : Forces 13 101 11 [3,1,0,10,9,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step243776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243778⟩, step243779⟩, step243780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243781 : Forces 13 101 12 [3,1,0,0,9,5,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step243782 : Forces 13 101 12 [3,1,11,0,9,5,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398887 : Forces 13 101 14 [3,1,0,11,9,5,7,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step398888 : Forces 13 101 14 [3,1,13,11,9,5,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step443606 : Forces 13 101 16 [3,1,0,11,9,5,7,10,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443607 : Forces 13 101 16 [3,1,15,11,9,5,7,10,13,0,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step443608 : Forces 13 101 16 [3,1,0,11,9,5,7,10,13,15,6,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step430183 : Forces 13 101 15 [3,1,0,11,9,5,7,10,13,0,6,2] [] Required := by
  refine splitGap ?_ step443606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398889 : Forces 13 101 14 [3,1,0,11,9,5,7,10,13,0,6,2] [] Required := by
  refine advance 4 6 ?_ step430183
  decide +kernel

theorem step398890 : Forces 13 101 14 [3,1,0,11,9,5,7,10,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step339617 : Forces 13 101 13 [3,1,0,11,9,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step398887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398889⟩, step398890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243783 : Forces 13 101 12 [3,1,0,11,9,5,7,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339617
  decide +kernel

theorem step243784 : Forces 13 101 12 [3,1,0,0,9,5,7,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step243785 : Forces 13 101 12 [3,1,0,0,9,5,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159646 : Forces 13 101 11 [3,1,0,0,9,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step243781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243782⟩, step243783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243784⟩, step243785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243786 : Forces 13 101 12 [3,1,0,0,9,5,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243787 : Forces 13 101 12 [3,1,11,0,9,5,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398891 : Forces 13 101 14 [3,1,0,11,9,5,7,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398892 : Forces 13 101 14 [3,1,13,11,9,5,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step398893 : Forces 13 101 14 [3,1,0,11,9,5,7,13,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step398894 : Forces 13 101 14 [3,1,0,11,9,5,7,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step339618 : Forces 13 101 13 [3,1,0,11,9,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step398891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398893⟩, True.intro⟩, step398894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243788 : Forces 13 101 12 [3,1,0,11,9,5,7,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339618
  decide +kernel

theorem step243789 : Forces 13 101 12 [3,1,0,0,9,5,7,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step243790 : Forces 13 101 12 [3,1,0,0,9,5,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step159647 : Forces 13 101 11 [3,1,0,0,9,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step243786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243787⟩, step243788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243789⟩, True.intro⟩, step243790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159648 : Forces 13 101 11 [3,1,0,0,9,5,7,0,0,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step95225 : Forces 13 101 10 [3,1,0,0,9,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step159643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159644⟩, step159645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159646⟩, step159647⟩, step159648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159649 : Forces 13 101 11 [3,1,0,0,0,5,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step159650 : Forces 13 101 11 [3,1,10,0,0,5,7,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step243791 : Forces 13 101 12 [3,1,0,10,0,5,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243792 : Forces 13 101 12 [3,1,11,10,0,5,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step243793 : Forces 13 101 12 [3,1,0,10,11,5,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step398895 : Forces 13 101 14 [3,1,0,10,0,5,7,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398896 : Forces 13 101 14 [3,1,13,10,0,5,7,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step430184 : Forces 13 101 15 [3,1,0,10,13,5,7,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430185 : Forces 13 101 15 [3,1,14,10,13,5,7,9,11,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step430186 : Forces 13 101 15 [3,1,0,10,13,5,7,9,11,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step398897 : Forces 13 101 14 [3,1,0,10,13,5,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step430184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398898 : Forces 13 101 14 [3,1,0,10,0,5,7,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step339619 : Forces 13 101 13 [3,1,0,10,0,5,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step398895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398896⟩, True.intro⟩, step398897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243794 : Forces 13 101 12 [3,1,0,10,0,5,7,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339619
  decide +kernel

theorem step398899 : Forces 13 101 14 [3,1,0,10,0,5,7,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398900 : Forces 13 101 14 [3,1,13,10,0,5,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430187 : Forces 13 101 15 [3,1,0,10,13,5,7,9,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430188 : Forces 13 101 15 [3,1,14,10,13,5,7,9,0,11,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step430189 : Forces 13 101 15 [3,1,0,10,13,5,7,9,14,11,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step398901 : Forces 13 101 14 [3,1,0,10,13,5,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step430187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430190 : Forces 13 101 15 [3,1,0,10,0,5,7,9,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430191 : Forces 13 101 15 [3,1,14,10,0,5,7,9,13,11,6,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step430192 : Forces 13 101 15 [3,1,0,10,14,5,7,9,13,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step398902 : Forces 13 101 14 [3,1,0,10,0,5,7,9,13,11,6,2] [] Required := by
  refine splitGap ?_ step430190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430191⟩, True.intro⟩, step430192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339620 : Forces 13 101 13 [3,1,0,10,0,5,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step398899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398900⟩, True.intro⟩, step398901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243795 : Forces 13 101 12 [3,1,0,10,0,5,7,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step339620
  decide +kernel

theorem step159651 : Forces 13 101 11 [3,1,0,10,0,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step243791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243792⟩, True.intro⟩, step243793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243794⟩, step243795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243796 : Forces 13 101 12 [3,1,0,0,10,5,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step243797 : Forces 13 101 12 [3,1,11,0,10,5,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step243798 : Forces 13 101 12 [3,1,0,11,10,5,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step398903 : Forces 13 101 14 [3,1,0,0,10,5,7,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398904 : Forces 13 101 14 [3,1,13,0,10,5,7,9,11,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x54a5242108),(1,p 0x2108)] ?_
  decide +kernel

theorem step430193 : Forces 13 101 15 [3,1,0,13,10,5,7,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430194 : Forces 13 101 15 [3,1,14,13,10,5,7,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step430195 : Forces 13 101 15 [3,1,0,13,10,5,7,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step398905 : Forces 13 101 14 [3,1,0,13,10,5,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step430193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398906 : Forces 13 101 14 [3,1,0,0,10,5,7,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step339621 : Forces 13 101 13 [3,1,0,0,10,5,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step398903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398904⟩, step398905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243799 : Forces 13 101 12 [3,1,0,0,10,5,7,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339621
  decide +kernel

theorem step243800 : Forces 13 101 12 [3,1,0,0,10,5,7,9,0,11,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step159652 : Forces 13 101 11 [3,1,0,0,10,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step243796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243797⟩, step243798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243799⟩, step243800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243801 : Forces 13 101 12 [3,1,0,0,0,5,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243802 : Forces 13 101 12 [3,1,11,0,0,5,7,9,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398907 : Forces 13 101 14 [3,1,0,11,0,5,7,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step443609 : Forces 13 101 16 [3,1,13,11,0,5,7,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step443610 : Forces 13 101 16 [3,1,13,11,15,5,7,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step443611 : Forces 13 101 16 [3,1,13,11,0,5,7,9,10,15,6,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step430196 : Forces 13 101 15 [3,1,13,11,0,5,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step443609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398908 : Forces 13 101 14 [3,1,13,11,0,5,7,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430196
  decide +kernel

theorem step430197 : Forces 13 101 15 [3,1,0,11,13,5,7,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430198 : Forces 13 101 15 [3,1,14,11,13,5,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step430199 : Forces 13 101 15 [3,1,0,11,13,5,7,9,10,14,6,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step398909 : Forces 13 101 14 [3,1,0,11,13,5,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step430197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398910 : Forces 13 101 14 [3,1,0,11,0,5,7,9,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step339622 : Forces 13 101 13 [3,1,0,11,0,5,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step398907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398908⟩, True.intro⟩, step398909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243803 : Forces 13 101 12 [3,1,0,11,0,5,7,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339622
  decide +kernel

theorem step243804 : Forces 13 101 12 [3,1,0,0,11,5,7,9,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step243805 : Forces 13 101 12 [3,1,0,0,0,5,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159653 : Forces 13 101 11 [3,1,0,0,0,5,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step243801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243802⟩, step243803⟩, step243804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159654 : Forces 13 101 11 [3,1,0,0,0,5,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step95226 : Forces 13 101 10 [3,1,0,0,0,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step159649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159650⟩, step159651⟩, step159652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159653⟩, step159654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159655 : Forces 13 101 11 [3,1,0,0,0,5,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step159656 : Forces 13 101 11 [3,1,10,0,0,5,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step243806 : Forces 13 101 12 [3,1,0,10,0,5,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243807 : Forces 13 101 12 [3,1,11,10,0,5,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398911 : Forces 13 101 14 [3,1,0,10,11,5,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398912 : Forces 13 101 14 [3,1,13,10,11,5,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step430200 : Forces 13 101 15 [3,1,0,10,11,5,7,13,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430201 : Forces 13 101 15 [3,1,14,10,11,5,7,13,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step430202 : Forces 13 101 15 [3,1,0,10,11,5,7,13,9,14,6,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step398913 : Forces 13 101 14 [3,1,0,10,11,5,7,13,9,0,6,2] [] Required := by
  refine splitGap ?_ step430200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398914 : Forces 13 101 14 [3,1,0,10,11,5,7,0,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step339623 : Forces 13 101 13 [3,1,0,10,11,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step398911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398913⟩, True.intro⟩, step398914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243808 : Forces 13 101 12 [3,1,0,10,11,5,7,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339623
  decide +kernel

theorem step398915 : Forces 13 101 14 [3,1,0,10,0,5,7,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398916 : Forces 13 101 14 [3,1,13,10,0,5,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step398917 : Forces 13 101 14 [3,1,0,10,13,5,7,11,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step430203 : Forces 13 101 15 [3,1,0,10,0,5,7,11,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430204 : Forces 13 101 15 [3,1,14,10,0,5,7,11,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step430205 : Forces 13 101 15 [3,1,0,10,14,5,7,11,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step398918 : Forces 13 101 14 [3,1,0,10,0,5,7,11,9,13,6,2] [] Required := by
  refine splitGap ?_ step430203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430204⟩, True.intro⟩, step430205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339624 : Forces 13 101 13 [3,1,0,10,0,5,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step398915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398916⟩, True.intro⟩, step398917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243809 : Forces 13 101 12 [3,1,0,10,0,5,7,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339624
  decide +kernel

theorem step398919 : Forces 13 101 14 [3,1,0,10,0,5,7,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398920 : Forces 13 101 14 [3,1,13,10,0,5,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398921 : Forces 13 101 14 [3,1,0,10,13,5,7,0,9,11,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step398922 : Forces 13 101 14 [3,1,0,10,0,5,7,13,9,11,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step339625 : Forces 13 101 13 [3,1,0,10,0,5,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step398919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398920⟩, True.intro⟩, step398921⟩, True.intro⟩, True.intro⟩, step398922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243810 : Forces 13 101 12 [3,1,0,10,0,5,7,0,9,11,6,2] [] Required := by
  refine advance 5 7 ?_ step339625
  decide +kernel

theorem step159657 : Forces 13 101 11 [3,1,0,10,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step243806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243807⟩, True.intro⟩, step243808⟩, True.intro⟩, True.intro⟩, step243809⟩, True.intro⟩, step243810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243811 : Forces 13 101 12 [3,1,0,0,10,5,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243812 : Forces 13 101 12 [3,1,11,0,10,5,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398923 : Forces 13 101 14 [3,1,0,11,10,5,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398924 : Forces 13 101 14 [3,1,13,11,10,5,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step398925 : Forces 13 101 14 [3,1,0,11,10,5,7,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step398926 : Forces 13 101 14 [3,1,0,11,10,5,7,0,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step339626 : Forces 13 101 13 [3,1,0,11,10,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step398923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398925⟩, True.intro⟩, step398926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243813 : Forces 13 101 12 [3,1,0,11,10,5,7,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339626
  decide +kernel

theorem step398927 : Forces 13 101 14 [3,1,0,0,10,5,7,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398928 : Forces 13 101 14 [3,1,13,0,10,5,7,11,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step398929 : Forces 13 101 14 [3,1,0,13,10,5,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step398930 : Forces 13 101 14 [3,1,0,0,10,5,7,11,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step339627 : Forces 13 101 13 [3,1,0,0,10,5,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step398927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398928⟩, step398929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243814 : Forces 13 101 12 [3,1,0,0,10,5,7,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339627
  decide +kernel

theorem step398931 : Forces 13 101 14 [3,1,0,0,10,5,7,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step398932 : Forces 13 101 14 [3,1,13,0,10,5,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398933 : Forces 13 101 14 [3,1,0,13,10,5,7,0,9,11,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step398934 : Forces 13 101 14 [3,1,0,0,10,5,7,13,9,11,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step339628 : Forces 13 101 13 [3,1,0,0,10,5,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step398931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398932⟩, step398933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243815 : Forces 13 101 12 [3,1,0,0,10,5,7,0,9,11,6,2] [] Required := by
  refine advance 5 7 ?_ step339628
  decide +kernel

theorem step159658 : Forces 13 101 11 [3,1,0,0,10,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step243811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243812⟩, step243813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243814⟩, True.intro⟩, step243815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243816 : Forces 13 101 12 [3,1,0,0,0,5,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243817 : Forces 13 101 12 [3,1,11,0,0,5,7,10,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398935 : Forces 13 101 14 [3,1,0,11,0,5,7,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step398936 : Forces 13 101 14 [3,1,13,11,0,5,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step430206 : Forces 13 101 15 [3,1,0,11,13,5,7,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430207 : Forces 13 101 15 [3,1,14,11,13,5,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step430208 : Forces 13 101 15 [3,1,0,11,13,5,7,10,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step398937 : Forces 13 101 14 [3,1,0,11,13,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step430206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398938 : Forces 13 101 14 [3,1,0,11,0,5,7,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339629 : Forces 13 101 13 [3,1,0,11,0,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398936⟩, True.intro⟩, step398937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243818 : Forces 13 101 12 [3,1,0,11,0,5,7,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339629
  decide +kernel

theorem step398939 : Forces 13 101 14 [3,1,0,0,11,5,7,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398940 : Forces 13 101 14 [3,1,13,0,11,5,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step430209 : Forces 13 101 15 [3,1,0,13,11,5,7,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430210 : Forces 13 101 15 [3,1,14,13,11,5,7,10,9,0,6,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step430211 : Forces 13 101 15 [3,1,0,13,11,5,7,10,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step398941 : Forces 13 101 14 [3,1,0,13,11,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step430209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398942 : Forces 13 101 14 [3,1,0,0,11,5,7,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339630 : Forces 13 101 13 [3,1,0,0,11,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398940⟩, step398941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243819 : Forces 13 101 12 [3,1,0,0,11,5,7,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step339630
  decide +kernel

theorem step243820 : Forces 13 101 12 [3,1,0,0,0,5,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159659 : Forces 13 101 11 [3,1,0,0,0,5,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step243816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243817⟩, step243818⟩, step243819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243821 : Forces 13 101 12 [3,1,0,0,0,5,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step243822 : Forces 13 101 12 [3,1,11,0,0,5,7,0,9,10,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step398943 : Forces 13 101 14 [3,1,0,11,0,5,7,0,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398944 : Forces 13 101 14 [3,1,13,11,0,5,7,0,9,10,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step398945 : Forces 13 101 14 [3,1,0,11,13,5,7,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step398946 : Forces 13 101 14 [3,1,0,11,0,5,7,13,9,10,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step339631 : Forces 13 101 13 [3,1,0,11,0,5,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step398943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398944⟩, True.intro⟩, step398945⟩, True.intro⟩, True.intro⟩, step398946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243823 : Forces 13 101 12 [3,1,0,11,0,5,7,0,9,10,6,2] [] Required := by
  refine advance 5 7 ?_ step339631
  decide +kernel

theorem step243824 : Forces 13 101 12 [3,1,0,0,11,5,7,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step243825 : Forces 13 101 12 [3,1,0,0,0,5,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step159660 : Forces 13 101 11 [3,1,0,0,0,5,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step243821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243822⟩, step243823⟩, step243824⟩, True.intro⟩, True.intro⟩, step243825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95227 : Forces 13 101 10 [3,1,0,0,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step159655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159656⟩, step159657⟩, step159658⟩, True.intro⟩, True.intro⟩, step159659⟩, True.intro⟩, step159660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159661 : Forces 13 101 11 [3,1,0,0,0,5,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step159662 : Forces 13 101 11 [3,1,10,0,0,5,7,0,0,9,6,2] [] Required := by
  refine priced 2 [(2,p 0x2529162108)] ?_
  decide +kernel

theorem step243826 : Forces 13 101 12 [3,1,0,10,0,5,7,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step243827 : Forces 13 101 12 [3,1,11,10,0,5,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step398947 : Forces 13 101 14 [3,1,0,10,11,5,7,0,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step398948 : Forces 13 101 14 [3,1,13,10,11,5,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430212 : Forces 13 101 15 [3,1,0,10,11,5,7,13,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430213 : Forces 13 101 15 [3,1,14,10,11,5,7,13,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430214 : Forces 13 101 15 [3,1,0,10,11,5,7,13,14,9,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step398949 : Forces 13 101 14 [3,1,0,10,11,5,7,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step430212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430215 : Forces 13 101 15 [3,1,0,10,11,5,7,0,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430216 : Forces 13 101 15 [3,1,14,10,11,5,7,0,13,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430217 : Forces 13 101 15 [3,1,0,10,11,5,7,14,13,9,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step398950 : Forces 13 101 14 [3,1,0,10,11,5,7,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step430215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339632 : Forces 13 101 13 [3,1,0,10,11,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step398947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398949⟩, step398950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243828 : Forces 13 101 12 [3,1,0,10,11,5,7,0,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step339632
  decide +kernel

theorem step398951 : Forces 13 101 14 [3,1,0,10,0,5,7,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step398952 : Forces 13 101 14 [3,1,13,10,0,5,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398953 : Forces 13 101 14 [3,1,0,10,13,5,7,11,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step430218 : Forces 13 101 15 [3,1,0,10,0,5,7,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430219 : Forces 13 101 15 [3,1,14,10,0,5,7,11,13,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430220 : Forces 13 101 15 [3,1,0,10,14,5,7,11,13,9,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step398954 : Forces 13 101 14 [3,1,0,10,0,5,7,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step430218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430219⟩, True.intro⟩, step430220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339633 : Forces 13 101 13 [3,1,0,10,0,5,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step398951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398952⟩, True.intro⟩, step398953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243829 : Forces 13 101 12 [3,1,0,10,0,5,7,11,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step339633
  decide +kernel

theorem step398955 : Forces 13 101 14 [3,1,0,10,0,5,7,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398956 : Forces 13 101 14 [3,1,13,10,0,5,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398957 : Forces 13 101 14 [3,1,0,10,13,5,7,0,11,9,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step398958 : Forces 13 101 14 [3,1,0,10,0,5,7,13,11,9,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step339634 : Forces 13 101 13 [3,1,0,10,0,5,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step398955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398956⟩, True.intro⟩, step398957⟩, True.intro⟩, True.intro⟩, step398958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243830 : Forces 13 101 12 [3,1,0,10,0,5,7,0,11,9,6,2] [] Required := by
  refine advance 5 7 ?_ step339634
  decide +kernel

theorem step159663 : Forces 13 101 11 [3,1,0,10,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step243826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243827⟩, True.intro⟩, step243828⟩, True.intro⟩, True.intro⟩, step243829⟩, step243830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159664 : Forces 13 101 11 [3,1,0,0,10,5,7,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159665 : Forces 13 101 11 [3,1,0,0,0,5,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step243831 : Forces 13 101 12 [3,1,0,0,0,5,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step243832 : Forces 13 101 12 [3,1,11,0,0,5,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step398959 : Forces 13 101 14 [3,1,0,11,0,5,7,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step398960 : Forces 13 101 14 [3,1,13,11,0,5,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398961 : Forces 13 101 14 [3,1,0,11,13,5,7,0,10,9,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step398962 : Forces 13 101 14 [3,1,0,11,0,5,7,13,10,9,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step339635 : Forces 13 101 13 [3,1,0,11,0,5,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step398959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398960⟩, True.intro⟩, step398961⟩, True.intro⟩, True.intro⟩, step398962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243833 : Forces 13 101 12 [3,1,0,11,0,5,7,0,10,9,6,2] [] Required := by
  refine advance 5 7 ?_ step339635
  decide +kernel

theorem step243834 : Forces 13 101 12 [3,1,0,0,11,5,7,0,10,9,6,2] [] Required := by
  refine priced 5 [(1,p 0x13210710830d1c318818c2),(1,p 0x842048e18c4),(1,p 0x2108)] ?_
  decide +kernel

theorem step243835 : Forces 13 101 12 [3,1,0,0,0,5,7,11,10,9,6,2] [] Required := by
  refine priced 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step159666 : Forces 13 101 11 [3,1,0,0,0,5,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step243831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243832⟩, step243833⟩, step243834⟩, True.intro⟩, True.intro⟩, step243835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95228 : Forces 13 101 10 [3,1,0,0,0,5,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step159661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159662⟩, step159663⟩, step159664⟩, True.intro⟩, True.intro⟩, step159665⟩, step159666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46419 : Forces 13 101 9 [3,1,0,0,0,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step95222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95223⟩, step95224⟩, step95225⟩, True.intro⟩, True.intro⟩, step95226⟩, step95227⟩, step95228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20343 : Forces 13 101 8 [3,1,0,0,0,5,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46419
  decide +kernel

end Pure13L101
