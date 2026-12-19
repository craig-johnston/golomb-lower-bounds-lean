import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34578 : Forces 13 101 9 [1,0,3,0,0,0,5,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step34579 : Forces 13 101 9 [1,8,3,0,0,0,5,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step34580 : Forces 13 101 9 [1,0,3,8,0,0,5,7,0,0,4,2] [] Required := by
  refine priced 10000 [(488,p 0x32c98940c49c9a241481ca3162882),(853,p 0x32a92940949c89a294814a3122082),(244,p 0xc92948f14a50e1882)] ?_
  decide +kernel

theorem step73826 : Forces 13 101 10 [1,0,3,0,8,0,5,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step73827 : Forces 13 101 10 [1,9,3,0,8,0,5,7,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step73828 : Forces 13 101 10 [1,0,3,9,8,0,5,7,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step73829 : Forces 13 101 10 [1,0,3,0,8,9,5,7,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133335 : Forces 13 101 11 [1,0,3,0,8,0,5,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step438358 : Forces 13 101 16 [1,10,3,0,8,0,5,7,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step449866 : Forces 13 101 18 [1,10,3,15,8,0,5,7,9,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449867 : Forces 13 101 18 [1,10,3,15,8,17,5,7,9,0,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step449868 : Forces 13 101 18 [1,10,3,15,8,0,5,7,9,17,4,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step446560 : Forces 13 101 17 [1,10,3,15,8,0,5,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step449866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438359 : Forces 13 101 16 [1,10,3,15,8,0,5,7,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446560
  decide +kernel

theorem step449869 : Forces 13 101 18 [1,10,3,0,8,15,5,7,9,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449870 : Forces 13 101 18 [1,10,3,17,8,15,5,7,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step449871 : Forces 13 101 18 [1,10,3,0,8,15,5,7,9,17,4,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step446561 : Forces 13 101 17 [1,10,3,0,8,15,5,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step449869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438360 : Forces 13 101 16 [1,10,3,0,8,15,5,7,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446561
  decide +kernel

theorem step438361 : Forces 13 101 16 [1,10,3,0,8,0,5,7,9,15,4,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step417750 : Forces 13 101 15 [1,10,3,0,8,0,5,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step438358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438359⟩, True.intro⟩, step438360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376321 : Forces 13 101 14 [1,10,3,0,8,0,5,7,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417750
  decide +kernel

theorem step301632 : Forces 13 101 13 [1,10,3,0,8,0,5,7,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376321
  decide +kernel

theorem step209457 : Forces 13 101 12 [1,10,3,0,8,0,5,7,9,0,4,2] [] Required := by
  refine advance 6 8 ?_ step301632
  decide +kernel

theorem step133336 : Forces 13 101 11 [1,10,3,0,8,0,5,7,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209457
  decide +kernel

theorem step133337 : Forces 13 101 11 [1,0,3,10,8,0,5,7,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 21 ?_
  decide +kernel

theorem step133338 : Forces 13 101 11 [1,0,3,0,8,10,5,7,9,0,4,2] [] Required := by
  refine priced 100 [(4,p 0xc98a48c520628e314614a29320831e3882),(12,p 0x18a50910830e1882),(1,p 0xe1882)] ?_
  decide +kernel

theorem step133339 : Forces 13 101 11 [1,0,3,0,8,0,5,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73830 : Forces 13 101 10 [1,0,3,0,8,0,5,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step133335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133336⟩, True.intro⟩, step133337⟩, True.intro⟩, step133338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133340 : Forces 13 101 11 [1,0,3,0,8,0,5,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step133341 : Forces 13 101 11 [1,10,3,0,8,0,5,7,0,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step133342 : Forces 13 101 11 [1,0,3,10,8,0,5,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step133343 : Forces 13 101 11 [1,0,3,0,8,10,5,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step133344 : Forces 13 101 11 [1,0,3,0,8,0,5,7,10,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73831 : Forces 13 101 10 [1,0,3,0,8,0,5,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step133340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133341⟩, True.intro⟩, step133342⟩, True.intro⟩, step133343⟩, True.intro⟩, True.intro⟩, step133344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34581 : Forces 13 101 9 [1,0,3,0,8,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step73826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73827⟩, True.intro⟩, step73828⟩, True.intro⟩, step73829⟩, True.intro⟩, True.intro⟩, step73830⟩, step73831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73832 : Forces 13 101 10 [1,0,3,0,0,8,5,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step73833 : Forces 13 101 10 [1,9,3,0,0,8,5,7,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step73834 : Forces 13 101 10 [1,0,3,9,0,8,5,7,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step73835 : Forces 13 101 10 [1,0,3,0,9,8,5,7,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step73836 : Forces 13 101 10 [1,0,3,0,0,8,5,7,9,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x19314918a40c51c628c4d120831a3082),(357,p 0x64c52452903cb1483122082),(1072,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step73837 : Forces 13 101 10 [1,0,3,0,0,8,5,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step34582 : Forces 13 101 9 [1,0,3,0,0,8,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step73832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73833⟩, True.intro⟩, step73834⟩, step73835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73836⟩, step73837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73838 : Forces 13 101 10 [1,0,3,0,0,0,5,7,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step73839 : Forces 13 101 10 [1,9,3,0,0,0,5,7,8,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step73840 : Forces 13 101 10 [1,0,3,9,0,0,5,7,8,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step133345 : Forces 13 101 11 [1,0,3,0,9,0,5,7,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step446562 : Forces 13 101 17 [1,10,3,0,9,0,5,7,8,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step449872 : Forces 13 101 18 [1,10,3,16,9,0,5,7,8,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449873 : Forces 13 101 18 [1,10,3,16,9,17,5,7,8,0,4,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step449874 : Forces 13 101 18 [1,10,3,16,9,0,5,7,8,17,4,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step446563 : Forces 13 101 17 [1,10,3,16,9,0,5,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step449872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449875 : Forces 13 101 18 [1,10,3,0,9,16,5,7,8,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449876 : Forces 13 101 18 [1,10,3,17,9,16,5,7,8,0,4,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step449877 : Forces 13 101 18 [1,10,3,0,9,16,5,7,8,17,4,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step446564 : Forces 13 101 17 [1,10,3,0,9,16,5,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step449875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446565 : Forces 13 101 17 [1,10,3,0,9,0,5,7,8,16,4,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step438362 : Forces 13 101 16 [1,10,3,0,9,0,5,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step446562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446563⟩, True.intro⟩, step446564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417751 : Forces 13 101 15 [1,10,3,0,9,0,5,7,8,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438362
  decide +kernel

theorem step376322 : Forces 13 101 14 [1,10,3,0,9,0,5,7,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417751
  decide +kernel

theorem step301633 : Forces 13 101 13 [1,10,3,0,9,0,5,7,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376322
  decide +kernel

theorem step209458 : Forces 13 101 12 [1,10,3,0,9,0,5,7,8,0,4,2] [] Required := by
  refine advance 6 8 ?_ step301633
  decide +kernel

theorem step133346 : Forces 13 101 11 [1,10,3,0,9,0,5,7,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209458
  decide +kernel

theorem step133347 : Forces 13 101 11 [1,0,3,10,9,0,5,7,8,0,4,2] [] Required := by
  refine priced 10001 [(635,p 0xc98a48c5205a8e4c931441881cc3162882),(714,p 0x3252921cc6122082),(159,p 0x52941cc60e1882)] ?_
  decide +kernel

theorem step133348 : Forces 13 101 11 [1,0,3,0,9,10,5,7,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133349 : Forces 13 101 11 [1,0,3,0,9,0,5,7,8,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73841 : Forces 13 101 10 [1,0,3,0,9,0,5,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step133345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133346⟩, True.intro⟩, step133347⟩, True.intro⟩, step133348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73842 : Forces 13 101 10 [1,0,3,0,0,9,5,7,8,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x19314918a40c51c628c4d120831a3082),(357,p 0x64c52452903cb1483122082),(1072,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step73843 : Forces 13 101 10 [1,0,3,0,0,0,5,7,8,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step34583 : Forces 13 101 9 [1,0,3,0,0,0,5,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step73838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73839⟩, True.intro⟩, step73840⟩, step73841⟩, step73842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34584 : Forces 13 101 9 [1,0,3,0,0,0,5,7,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step15441 : Forces 13 101 8 [1,0,3,0,0,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step34578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34579⟩, True.intro⟩, step34580⟩, step34581⟩, step34582⟩, True.intro⟩, True.intro⟩, step34583⟩, step34584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34585 : Forces 13 101 9 [1,0,3,0,0,0,5,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step34586 : Forces 13 101 9 [1,8,3,0,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58a41842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step34587 : Forces 13 101 9 [1,0,3,8,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 10002 [(312,p 0x32629264a41c9a239481ca3162882),(313,p 0x3262924c941c99e314814a3122082),(625,p 0x3262924c941c89e294814a3122082),(313,p 0x3252924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step73844 : Forces 13 101 10 [1,0,3,0,8,0,5,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209459 : Forces 13 101 12 [1,9,3,0,8,0,5,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209460 : Forces 13 101 12 [1,9,3,11,8,0,5,0,7,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step417752 : Forces 13 101 15 [1,9,3,0,8,11,5,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417753 : Forces 13 101 15 [1,9,3,14,8,11,5,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c),(1,p 0x3252924c941c420c)] ?_
  decide +kernel

theorem step417754 : Forces 13 101 15 [1,9,3,0,8,11,5,14,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step438363 : Forces 13 101 16 [1,9,3,0,8,11,5,0,7,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step438364 : Forces 13 101 16 [1,9,3,15,8,11,5,0,7,14,4,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step438365 : Forces 13 101 16 [1,9,3,0,8,11,5,15,7,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step417755 : Forces 13 101 15 [1,9,3,0,8,11,5,0,7,14,4,2] [] Required := by
  refine splitGap ?_ step438363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376323 : Forces 13 101 14 [1,9,3,0,8,11,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step417752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417754⟩, True.intro⟩, step417755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301634 : Forces 13 101 13 [1,9,3,0,8,11,5,0,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376323
  decide +kernel

theorem step209461 : Forces 13 101 12 [1,9,3,0,8,11,5,0,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301634
  decide +kernel

theorem step417756 : Forces 13 101 15 [1,9,3,0,8,0,5,11,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438366 : Forces 13 101 16 [1,9,3,14,8,0,5,11,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step438367 : Forces 13 101 16 [1,9,3,14,8,15,5,11,7,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step438368 : Forces 13 101 16 [1,9,3,14,8,0,5,11,7,15,4,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step417757 : Forces 13 101 15 [1,9,3,14,8,0,5,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step438366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438369 : Forces 13 101 16 [1,9,3,0,8,14,5,11,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438370 : Forces 13 101 16 [1,9,3,15,8,14,5,11,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438371 : Forces 13 101 16 [1,9,3,0,8,14,5,11,7,15,4,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step417758 : Forces 13 101 15 [1,9,3,0,8,14,5,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step438369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417759 : Forces 13 101 15 [1,9,3,0,8,0,5,11,7,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376324 : Forces 13 101 14 [1,9,3,0,8,0,5,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step417756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417757⟩, True.intro⟩, step417758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301635 : Forces 13 101 13 [1,9,3,0,8,0,5,11,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376324
  decide +kernel

theorem step209462 : Forces 13 101 12 [1,9,3,0,8,0,5,11,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301635
  decide +kernel

theorem step209463 : Forces 13 101 12 [1,9,3,0,8,0,5,0,7,11,4,2] [] Required := by
  refine priced 10002 [(312,p 0x2a4a0e3c731458a41842082102),(313,p 0x26420e3c731458a41842082102),(313,p 0x26420e3c631458a41842082102),(2187,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step133350 : Forces 13 101 11 [1,9,3,0,8,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step209459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209460⟩, True.intro⟩, step209461⟩, True.intro⟩, step209462⟩, True.intro⟩, step209463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73845 : Forces 13 101 10 [1,9,3,0,8,0,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133350
  decide +kernel

theorem step73846 : Forces 13 101 10 [1,0,3,9,8,0,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step133351 : Forces 13 101 11 [1,0,3,0,8,9,5,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133352 : Forces 13 101 11 [1,10,3,0,8,9,5,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step133353 : Forces 13 101 11 [1,0,3,10,8,9,5,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133354 : Forces 13 101 11 [1,0,3,0,8,9,5,10,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step133355 : Forces 13 101 11 [1,0,3,0,8,9,5,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step73847 : Forces 13 101 10 [1,0,3,0,8,9,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step133351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133352⟩, True.intro⟩, step133353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133354⟩, True.intro⟩, step133355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133356 : Forces 13 101 11 [1,0,3,0,8,0,5,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133357 : Forces 13 101 11 [1,10,3,0,8,0,5,9,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step133358 : Forces 13 101 11 [1,0,3,10,8,0,5,9,7,0,4,2] [] Required := by
  refine collision 2 5 6 9 21 ?_
  decide +kernel

theorem step133359 : Forces 13 101 11 [1,0,3,0,8,10,5,9,7,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a38f1c83162882),(834,p 0xe1882)] ?_
  decide +kernel

theorem step133360 : Forces 13 101 11 [1,0,3,0,8,0,5,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73848 : Forces 13 101 10 [1,0,3,0,8,0,5,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step133356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133357⟩, True.intro⟩, step133358⟩, True.intro⟩, step133359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73849 : Forces 13 101 10 [1,0,3,0,8,0,5,0,7,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34588 : Forces 13 101 9 [1,0,3,0,8,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step73844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73845⟩, True.intro⟩, step73846⟩, True.intro⟩, step73847⟩, True.intro⟩, step73848⟩, True.intro⟩, step73849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73850 : Forces 13 101 10 [1,0,3,0,0,8,5,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73851 : Forces 13 101 10 [1,9,3,0,0,8,5,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step73852 : Forces 13 101 10 [1,0,3,9,0,8,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(263,p 0x1931492a4a0e25062239481ca3162882),(263,p 0x1931492a4a0e25061e314814a3122082),(263,p 0x193149264a0e25061e314814a3122082),(527,p 0x193149264a0e25061e294814a3122082),(263,p 0xc98a493250710830f14a4122082)] ?_
  decide +kernel

theorem step133361 : Forces 13 101 11 [1,0,3,0,9,8,5,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133362 : Forces 13 101 11 [1,10,3,0,9,8,5,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step133363 : Forces 13 101 11 [1,0,3,10,9,8,5,0,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step133364 : Forces 13 101 11 [1,0,3,0,9,8,5,10,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step133365 : Forces 13 101 11 [1,0,3,0,9,8,5,0,7,10,4,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step73853 : Forces 13 101 10 [1,0,3,0,9,8,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step133361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133362⟩, True.intro⟩, step133363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133364⟩, True.intro⟩, step133365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133366 : Forces 13 101 11 [1,0,3,0,0,8,5,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133367 : Forces 13 101 11 [1,10,3,0,0,8,5,9,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step133368 : Forces 13 101 11 [1,0,3,10,0,8,5,9,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step133369 : Forces 13 101 11 [1,0,3,0,10,8,5,9,7,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a38f1c83162882),(834,p 0xe1882)] ?_
  decide +kernel

theorem step133370 : Forces 13 101 11 [1,0,3,0,0,8,5,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73854 : Forces 13 101 10 [1,0,3,0,0,8,5,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step133366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133367⟩, True.intro⟩, step133368⟩, step133369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73855 : Forces 13 101 10 [1,0,3,0,0,8,5,0,7,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step34589 : Forces 13 101 9 [1,0,3,0,0,8,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step73850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73851⟩, True.intro⟩, step73852⟩, step73853⟩, True.intro⟩, True.intro⟩, step73854⟩, True.intro⟩, step73855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73856 : Forces 13 101 10 [1,0,3,0,0,0,5,8,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step73857 : Forces 13 101 10 [1,9,3,0,0,0,5,8,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step73858 : Forces 13 101 10 [1,0,3,9,0,0,5,8,7,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x19314918a40c51c9a239481ca3162882),(333,p 0x64b52489a294814a3122082),(333,p 0x14a50f14a50e1882),(334,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step133371 : Forces 13 101 11 [1,0,3,0,9,0,5,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133372 : Forces 13 101 11 [1,10,3,0,9,0,5,8,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step133373 : Forces 13 101 11 [1,0,3,10,9,0,5,8,7,0,4,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133374 : Forces 13 101 11 [1,0,3,0,9,10,5,8,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133375 : Forces 13 101 11 [1,0,3,0,9,0,5,8,7,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73859 : Forces 13 101 10 [1,0,3,0,9,0,5,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step133371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133372⟩, True.intro⟩, step133373⟩, True.intro⟩, step133374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73860 : Forces 13 101 10 [1,0,3,0,0,9,5,8,7,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x19314918a40c51c528c4cf1c83162882),(714,p 0x64c524529044b1483122082),(358,p 0x529434910830e1882),(357,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step73861 : Forces 13 101 10 [1,0,3,0,0,0,5,8,7,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step34590 : Forces 13 101 9 [1,0,3,0,0,0,5,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step73856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73857⟩, True.intro⟩, step73858⟩, step73859⟩, step73860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34591 : Forces 13 101 9 [1,0,3,0,0,0,5,0,7,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step15442 : Forces 13 101 8 [1,0,3,0,0,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step34585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34586⟩, True.intro⟩, step34587⟩, step34588⟩, step34589⟩, True.intro⟩, step34590⟩, True.intro⟩, step34591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34592 : Forces 13 101 9 [1,0,3,0,0,0,5,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step34593 : Forces 13 101 9 [1,8,3,0,0,0,5,0,0,7,4,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step34594 : Forces 13 101 9 [1,0,3,8,0,0,5,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step73862 : Forces 13 101 10 [1,0,3,0,8,0,5,0,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73863 : Forces 13 101 10 [1,9,3,0,8,0,5,0,0,7,4,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73864 : Forces 13 101 10 [1,0,3,9,8,0,5,0,0,7,4,2] [] Required := by
  refine priced 10000 [(526,p 0xcb2620e44831439881cc3162882),(263,p 0xcaa4a0e44831439881cc3162882),(264,p 0x32990838f1cc5122082),(526,p 0x9a2420e1cc60e1882)] ?_
  decide +kernel

theorem step73865 : Forces 13 101 10 [1,0,3,0,8,9,5,0,0,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step133376 : Forces 13 101 11 [1,0,3,0,8,0,5,9,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step133377 : Forces 13 101 11 [1,10,3,0,8,0,5,9,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133378 : Forces 13 101 11 [1,0,3,10,8,0,5,9,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step133379 : Forces 13 101 11 [1,0,3,0,8,10,5,9,0,7,4,2] [] Required := by
  refine priced 9998 [(263,p 0x64c4a0624e312612929120831a3082),(263,p 0xa92940b14830e1882),(1579,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step133380 : Forces 13 101 11 [1,0,3,0,8,0,5,9,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73866 : Forces 13 101 10 [1,0,3,0,8,0,5,9,0,7,4,2] [] Required := by
  refine splitGap ?_ step133376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133377⟩, True.intro⟩, step133378⟩, True.intro⟩, step133379⟩, True.intro⟩, True.intro⟩, step133380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73867 : Forces 13 101 10 [1,0,3,0,8,0,5,0,9,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34595 : Forces 13 101 9 [1,0,3,0,8,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step73862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73863⟩, True.intro⟩, step73864⟩, True.intro⟩, step73865⟩, True.intro⟩, step73866⟩, step73867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34596 : Forces 13 101 9 [1,0,3,0,0,8,5,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step34597 : Forces 13 101 9 [1,0,3,0,0,0,5,8,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step34598 : Forces 13 101 9 [1,0,3,0,0,0,5,0,8,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step15443 : Forces 13 101 8 [1,0,3,0,0,0,5,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step34592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34593⟩, True.intro⟩, step34594⟩, step34595⟩, step34596⟩, True.intro⟩, step34597⟩, step34598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15444 : Forces 13 101 8 [1,0,3,0,0,0,0,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step15445 : Forces 13 101 8 [1,7,3,0,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a089a6922106),(3334,p 0x25291e6962108)] ?_
  decide +kernel

theorem step34599 : Forces 13 101 9 [1,0,3,7,0,0,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step34600 : Forces 13 101 9 [1,8,3,7,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282279a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step34601 : Forces 13 101 9 [1,0,3,7,8,0,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(385,p 0x32c9894154c8314418820c3162882),(384,p 0x32c989413447314318818c3162882),(385,p 0xcaa4a504cf18c5122082),(384,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step73868 : Forces 13 101 10 [1,0,3,7,0,8,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step73869 : Forces 13 101 10 [1,9,3,7,0,8,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step73870 : Forces 13 101 10 [1,0,3,7,9,8,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step209464 : Forces 13 101 12 [1,0,3,7,0,8,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step209465 : Forces 13 101 12 [1,11,3,7,0,8,9,5,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step209466 : Forces 13 101 12 [1,0,3,7,11,8,9,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step209467 : Forces 13 101 12 [1,0,3,7,0,8,9,5,11,0,4,2] [] Required := by
  refine priced 9998 [(149,p 0xc98a48c520628e294626414820a31a3082),(597,p 0x3262922d481e314818a3122082),(821,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step209468 : Forces 13 101 12 [1,0,3,7,0,8,9,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step133381 : Forces 13 101 11 [1,0,3,7,0,8,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step209464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209465⟩, True.intro⟩, True.intro⟩, step209466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209467⟩, step209468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73871 : Forces 13 101 10 [1,0,3,7,0,8,9,5,0,0,4,2] [] Required := by
  refine advance 2 4 ?_ step133381
  decide +kernel

theorem step73872 : Forces 13 101 10 [1,0,3,7,0,8,0,5,9,0,4,2] [] Required := by
  refine priced 10002 [(909,p 0x19314918a41324e61e314818a3162882),(455,p 0xc94a49320e61a294814a3122082)] ?_
  decide +kernel

theorem step73873 : Forces 13 101 10 [1,0,3,7,0,8,0,5,0,9,4,2] [] Required := by
  refine priced 10002 [(278,p 0xc98941320e61e314818a3122082),(833,p 0xc94941320e61e314818a3122082),(556,p 0xa92941120e61a294814a3122082),(1111,p 0x39ce)] ?_
  decide +kernel

theorem step34602 : Forces 13 101 9 [1,0,3,7,0,8,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step73868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73869⟩, True.intro⟩, True.intro⟩, step73870⟩, True.intro⟩, step73871⟩, True.intro⟩, step73872⟩, step73873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34603 : Forces 13 101 9 [1,0,3,7,0,0,8,5,0,0,4,2] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c9a241481ca3162882),(1087,p 0x32a92940949c89a294814a3122082),(435,p 0xa528318c)] ?_
  decide +kernel

theorem step34604 : Forces 13 101 9 [1,0,3,7,0,0,0,5,8,0,4,2] [] Required := by
  refine priced 10000 [(83,p 0x32629231482e9a2394818a3162882),(750,p 0x3262923148269a2314818a3162882),(292,p 0x3262922d482699a314814a3122082),(125,p 0x44d14a50e1882),(542,p 0x1118c60a1082)] ?_
  decide +kernel

theorem step34605 : Forces 13 101 9 [1,0,3,7,0,0,0,5,0,8,4,2] [] Required := by
  refine priced 9998 [(238,p 0x193128329a241481ca3162882),(79,p 0x193128268a2314818a3122082),(397,p 0x1931282689e314818a3122082),(873,p 0x1525282289a294814a3122082),(238,p 0x1e318c)] ?_
  decide +kernel

theorem step15446 : Forces 13 101 8 [1,0,3,7,0,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34600⟩, True.intro⟩, True.intro⟩, step34601⟩, step34602⟩, step34603⟩, True.intro⟩, step34604⟩, step34605⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
