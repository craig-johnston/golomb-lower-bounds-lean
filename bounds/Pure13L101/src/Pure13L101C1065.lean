import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34655 : Forces 13 101 9 [1,0,3,0,0,0,7,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step34656 : Forces 13 101 9 [1,8,3,0,0,0,7,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58a41842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step34657 : Forces 13 101 9 [1,0,3,8,0,0,7,0,5,0,4,2] [] Required := by
  refine priced 10002 [(312,p 0x32629264a41c9a239481ca3162882),(313,p 0x3262924c941c99e314814a3122082),(625,p 0x3262924c941c89e294814a3122082),(313,p 0x3252924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step74004 : Forces 13 101 10 [1,0,3,0,8,0,7,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209545 : Forces 13 101 12 [1,9,3,0,8,0,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209546 : Forces 13 101 12 [1,9,3,11,8,0,7,0,5,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step417879 : Forces 13 101 15 [1,9,3,0,8,11,7,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417880 : Forces 13 101 15 [1,9,3,14,8,11,7,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step417881 : Forces 13 101 15 [1,9,3,0,8,11,7,14,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step417882 : Forces 13 101 15 [1,9,3,0,8,11,7,0,5,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step376385 : Forces 13 101 14 [1,9,3,0,8,11,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417881⟩, True.intro⟩, step417882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301690 : Forces 13 101 13 [1,9,3,0,8,11,7,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376385
  decide +kernel

theorem step209547 : Forces 13 101 12 [1,9,3,0,8,11,7,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301690
  decide +kernel

theorem step417883 : Forces 13 101 15 [1,9,3,0,8,0,7,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438424 : Forces 13 101 16 [1,9,3,14,8,0,7,11,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step438425 : Forces 13 101 16 [1,9,3,14,8,15,7,11,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step438426 : Forces 13 101 16 [1,9,3,14,8,0,7,11,5,15,4,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step417884 : Forces 13 101 15 [1,9,3,14,8,0,7,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step438424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438427 : Forces 13 101 16 [1,9,3,0,8,14,7,11,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438428 : Forces 13 101 16 [1,9,3,15,8,14,7,11,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step438429 : Forces 13 101 16 [1,9,3,0,8,14,7,11,5,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step417885 : Forces 13 101 15 [1,9,3,0,8,14,7,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step438427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417886 : Forces 13 101 15 [1,9,3,0,8,0,7,11,5,14,4,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step376386 : Forces 13 101 14 [1,9,3,0,8,0,7,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step417883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417884⟩, True.intro⟩, step417885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301691 : Forces 13 101 13 [1,9,3,0,8,0,7,11,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376386
  decide +kernel

theorem step209548 : Forces 13 101 12 [1,9,3,0,8,0,7,11,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301691
  decide +kernel

theorem step209549 : Forces 13 101 12 [1,9,3,0,8,0,7,0,5,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step133572 : Forces 13 101 11 [1,9,3,0,8,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step209545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209546⟩, True.intro⟩, step209547⟩, True.intro⟩, step209548⟩, True.intro⟩, step209549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74005 : Forces 13 101 10 [1,9,3,0,8,0,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133572
  decide +kernel

theorem step74006 : Forces 13 101 10 [1,0,3,9,8,0,7,0,5,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step133573 : Forces 13 101 11 [1,0,3,0,8,9,7,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step301692 : Forces 13 101 13 [1,10,3,0,8,9,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301693 : Forces 13 101 13 [1,10,3,12,8,9,7,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step301694 : Forces 13 101 13 [1,10,3,0,8,9,7,12,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step301695 : Forces 13 101 13 [1,10,3,0,8,9,7,0,5,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step209550 : Forces 13 101 12 [1,10,3,0,8,9,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step301692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301694⟩, True.intro⟩, step301695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133574 : Forces 13 101 11 [1,10,3,0,8,9,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209550
  decide +kernel

theorem step133575 : Forces 13 101 11 [1,0,3,10,8,9,7,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133576 : Forces 13 101 11 [1,0,3,0,8,9,7,10,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step133577 : Forces 13 101 11 [1,0,3,0,8,9,7,0,5,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step74007 : Forces 13 101 10 [1,0,3,0,8,9,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step133573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133574⟩, True.intro⟩, step133575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133576⟩, True.intro⟩, step133577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133578 : Forces 13 101 11 [1,0,3,0,8,0,7,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133579 : Forces 13 101 11 [1,10,3,0,8,0,7,9,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133580 : Forces 13 101 11 [1,0,3,10,8,0,7,9,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 21 ?_
  decide +kernel

theorem step209551 : Forces 13 101 12 [1,0,3,0,8,10,7,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209552 : Forces 13 101 12 [1,11,3,0,8,10,7,9,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step209553 : Forces 13 101 12 [1,0,3,11,8,10,7,9,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step209554 : Forces 13 101 12 [1,0,3,0,8,10,7,9,5,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step133581 : Forces 13 101 11 [1,0,3,0,8,10,7,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step209551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209552⟩, True.intro⟩, step209553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133582 : Forces 13 101 11 [1,0,3,0,8,0,7,9,5,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step74008 : Forces 13 101 10 [1,0,3,0,8,0,7,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step133578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133579⟩, True.intro⟩, step133580⟩, True.intro⟩, step133581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74009 : Forces 13 101 10 [1,0,3,0,8,0,7,0,5,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34658 : Forces 13 101 9 [1,0,3,0,8,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step74004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74005⟩, True.intro⟩, step74006⟩, True.intro⟩, step74007⟩, True.intro⟩, step74008⟩, True.intro⟩, step74009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74010 : Forces 13 101 10 [1,0,3,0,0,8,7,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step209555 : Forces 13 101 12 [1,9,3,0,0,8,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step209556 : Forces 13 101 12 [1,9,3,11,0,8,7,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c420c3c62902946),(556,p 0x193149264a0e21061a2948),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step417887 : Forces 13 101 15 [1,9,3,0,11,8,7,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417888 : Forces 13 101 15 [1,9,3,14,11,8,7,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step417889 : Forces 13 101 15 [1,9,3,0,11,8,7,14,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step417890 : Forces 13 101 15 [1,9,3,0,11,8,7,0,5,14,4,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step376387 : Forces 13 101 14 [1,9,3,0,11,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417889⟩, True.intro⟩, step417890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301696 : Forces 13 101 13 [1,9,3,0,11,8,7,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376387
  decide +kernel

theorem step209557 : Forces 13 101 12 [1,9,3,0,11,8,7,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301696
  decide +kernel

theorem step417891 : Forces 13 101 15 [1,9,3,0,0,8,7,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417892 : Forces 13 101 15 [1,9,3,14,0,8,7,11,5,0,4,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step449902 : Forces 13 101 18 [1,9,3,0,14,8,7,11,5,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449903 : Forces 13 101 18 [1,9,3,17,14,8,7,11,5,0,4,2] [] Required := by
  refine collision 3 5 5 9 31 ?_
  decide +kernel

theorem step449904 : Forces 13 101 18 [1,9,3,0,14,8,7,11,5,17,4,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step446603 : Forces 13 101 17 [1,9,3,0,14,8,7,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step449902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438430 : Forces 13 101 16 [1,9,3,0,14,8,7,11,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446603
  decide +kernel

theorem step417893 : Forces 13 101 15 [1,9,3,0,14,8,7,11,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step438430
  decide +kernel

theorem step417894 : Forces 13 101 15 [1,9,3,0,0,8,7,11,5,14,4,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step376388 : Forces 13 101 14 [1,9,3,0,0,8,7,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step417891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417892⟩, step417893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301697 : Forces 13 101 13 [1,9,3,0,0,8,7,11,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376388
  decide +kernel

theorem step209558 : Forces 13 101 12 [1,9,3,0,0,8,7,11,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301697
  decide +kernel

theorem step209559 : Forces 13 101 12 [1,9,3,0,0,8,7,0,5,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step133583 : Forces 13 101 11 [1,9,3,0,0,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step209555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209556⟩, step209557⟩, True.intro⟩, True.intro⟩, step209558⟩, True.intro⟩, step209559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74011 : Forces 13 101 10 [1,9,3,0,0,8,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133583
  decide +kernel

theorem step74012 : Forces 13 101 10 [1,0,3,9,0,8,7,0,5,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1931492a4a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314818a3122082),(1,p 0x193149264a0e25061a294814a3122082)] ?_
  decide +kernel

theorem step133584 : Forces 13 101 11 [1,0,3,0,9,8,7,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step301698 : Forces 13 101 13 [1,10,3,0,9,8,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301699 : Forces 13 101 13 [1,10,3,12,9,8,7,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step301700 : Forces 13 101 13 [1,10,3,0,9,8,7,12,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step301701 : Forces 13 101 13 [1,10,3,0,9,8,7,0,5,12,4,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step209560 : Forces 13 101 12 [1,10,3,0,9,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step301698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301700⟩, True.intro⟩, step301701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133585 : Forces 13 101 11 [1,10,3,0,9,8,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209560
  decide +kernel

theorem step133586 : Forces 13 101 11 [1,0,3,10,9,8,7,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133587 : Forces 13 101 11 [1,0,3,0,9,8,7,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133588 : Forces 13 101 11 [1,0,3,0,9,8,7,0,5,10,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74013 : Forces 13 101 10 [1,0,3,0,9,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step133584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133585⟩, True.intro⟩, step133586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133587⟩, True.intro⟩, step133588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133589 : Forces 13 101 11 [1,0,3,0,0,8,7,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133590 : Forces 13 101 11 [1,10,3,0,0,8,7,9,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133591 : Forces 13 101 11 [1,0,3,10,0,8,7,9,5,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x32629229481e314818a3122082),(556,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step209561 : Forces 13 101 12 [1,0,3,0,10,8,7,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209562 : Forces 13 101 12 [1,11,3,0,10,8,7,9,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step209563 : Forces 13 101 12 [1,0,3,11,10,8,7,9,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step209564 : Forces 13 101 12 [1,0,3,0,10,8,7,9,5,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step133592 : Forces 13 101 11 [1,0,3,0,10,8,7,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step209561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209562⟩, True.intro⟩, step209563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133593 : Forces 13 101 11 [1,0,3,0,0,8,7,9,5,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step74014 : Forces 13 101 10 [1,0,3,0,0,8,7,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step133589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133590⟩, True.intro⟩, step133591⟩, step133592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74015 : Forces 13 101 10 [1,0,3,0,0,8,7,0,5,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step34659 : Forces 13 101 9 [1,0,3,0,0,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step74010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74011⟩, True.intro⟩, step74012⟩, step74013⟩, True.intro⟩, True.intro⟩, step74014⟩, True.intro⟩, step74015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74016 : Forces 13 101 10 [1,0,3,0,0,0,7,8,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step74017 : Forces 13 101 10 [1,9,3,0,0,0,7,8,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step74018 : Forces 13 101 10 [1,0,3,9,0,0,7,8,5,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x19314918a40c51c9a239481ca3162882),(333,p 0x64b52489a294814a3122082),(333,p 0x14a50f14a50e1882),(334,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step133594 : Forces 13 101 11 [1,0,3,0,9,0,7,8,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133595 : Forces 13 101 11 [1,10,3,0,9,0,7,8,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step133596 : Forces 13 101 11 [1,0,3,10,9,0,7,8,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133597 : Forces 13 101 11 [1,0,3,0,9,10,7,8,5,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a38f1c83162882),(834,p 0xe1882)] ?_
  decide +kernel

theorem step133598 : Forces 13 101 11 [1,0,3,0,9,0,7,8,5,10,4,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step74019 : Forces 13 101 10 [1,0,3,0,9,0,7,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step133594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133595⟩, True.intro⟩, step133596⟩, True.intro⟩, step133597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133599 : Forces 13 101 11 [1,0,3,0,0,9,7,8,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133600 : Forces 13 101 11 [1,10,3,0,0,9,7,8,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step133601 : Forces 13 101 11 [1,0,3,10,0,9,7,8,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133602 : Forces 13 101 11 [1,0,3,0,10,9,7,8,5,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a38f1c83162882),(834,p 0xe1882)] ?_
  decide +kernel

theorem step133603 : Forces 13 101 11 [1,0,3,0,0,9,7,8,5,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step74020 : Forces 13 101 10 [1,0,3,0,0,9,7,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step133599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133600⟩, True.intro⟩, step133601⟩, step133602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74021 : Forces 13 101 10 [1,0,3,0,0,0,7,8,5,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step34660 : Forces 13 101 9 [1,0,3,0,0,0,7,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step74016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74017⟩, True.intro⟩, step74018⟩, step74019⟩, step74020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34661 : Forces 13 101 9 [1,0,3,0,0,0,7,0,5,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step15457 : Forces 13 101 8 [1,0,3,0,0,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34656⟩, True.intro⟩, step34657⟩, step34658⟩, step34659⟩, True.intro⟩, step34660⟩, True.intro⟩, step34661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34662 : Forces 13 101 9 [1,0,3,0,0,0,0,7,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step34663 : Forces 13 101 9 [1,8,3,0,0,0,0,7,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step34664 : Forces 13 101 9 [1,0,3,8,0,0,0,7,5,0,4,2] [] Required := by
  refine priced 10002 [(34,p 0x3262923148329a6494820a31a3082),(413,p 0x32629231482699e314818a3162882),(653,p 0x32629231482699e314818a3162082),(446,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step34665 : Forces 13 101 9 [1,0,3,0,8,0,0,7,5,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629231482a992628d1883162882),(1,p 0x32629231482a990628d1883162882),(1,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step74022 : Forces 13 101 10 [1,0,3,0,0,8,0,7,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step74023 : Forces 13 101 10 [1,9,3,0,0,8,0,7,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step74024 : Forces 13 101 10 [1,0,3,9,0,8,0,7,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step74025 : Forces 13 101 10 [1,0,3,0,9,8,0,7,5,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728d1883162882),(263,p 0x19314918a41324e610728d1883162882),(264,p 0x19314918a41324e610728d1883122082),(526,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step133604 : Forces 13 101 11 [1,0,3,0,0,8,9,7,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133605 : Forces 13 101 11 [1,10,3,0,0,8,9,7,5,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x64c524629029472268841842082102),(1667,p 0x294a162108),(3333,p 0x162108)] ?_
  decide +kernel

theorem step133606 : Forces 13 101 11 [1,0,3,10,0,8,9,7,5,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x32629229481e314818a3122082),(556,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step133607 : Forces 13 101 11 [1,0,3,0,10,8,9,7,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38d1883162882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step133608 : Forces 13 101 11 [1,0,3,0,0,8,9,7,5,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step74026 : Forces 13 101 10 [1,0,3,0,0,8,9,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step133604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133605⟩, True.intro⟩, step133606⟩, step133607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74027 : Forces 13 101 10 [1,0,3,0,0,8,0,7,5,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step34666 : Forces 13 101 9 [1,0,3,0,0,8,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step74022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74023⟩, True.intro⟩, step74024⟩, step74025⟩, True.intro⟩, step74026⟩, True.intro⟩, True.intro⟩, step74027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74028 : Forces 13 101 10 [1,0,3,0,0,0,8,7,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step74029 : Forces 13 101 10 [1,9,3,0,0,0,8,7,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step74030 : Forces 13 101 10 [1,0,3,9,0,0,8,7,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step74031 : Forces 13 101 10 [1,0,3,0,9,0,8,7,5,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628d1883162882),(1,p 0x19314918a40a51c990628d1883162882),(1,p 0x18c60e1882)] ?_
  decide +kernel

theorem step133609 : Forces 13 101 11 [1,0,3,0,0,9,8,7,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133610 : Forces 13 101 11 [1,10,3,0,0,9,8,7,5,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x64c524629029472268841842082102),(1667,p 0x294a162108),(3333,p 0x162108)] ?_
  decide +kernel

theorem step133611 : Forces 13 101 11 [1,0,3,10,0,9,8,7,5,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x32629229481e314818a3122082),(556,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step133612 : Forces 13 101 11 [1,0,3,0,10,9,8,7,5,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a38f1c83162882),(834,p 0xe1882)] ?_
  decide +kernel

theorem step133613 : Forces 13 101 11 [1,0,3,0,0,9,8,7,5,10,4,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step74032 : Forces 13 101 10 [1,0,3,0,0,9,8,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step133609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133610⟩, True.intro⟩, step133611⟩, step133612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74033 : Forces 13 101 10 [1,0,3,0,0,0,8,7,5,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step34667 : Forces 13 101 9 [1,0,3,0,0,0,8,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step74028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74029⟩, True.intro⟩, step74030⟩, step74031⟩, step74032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34668 : Forces 13 101 9 [1,0,3,0,0,0,0,7,5,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step15458 : Forces 13 101 8 [1,0,3,0,0,0,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step34662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34663⟩, True.intro⟩, step34664⟩, step34665⟩, step34666⟩, step34667⟩, True.intro⟩, True.intro⟩, step34668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15459 : Forces 13 101 8 [1,0,3,0,0,0,0,0,5,7,4,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

end Pure13L101
