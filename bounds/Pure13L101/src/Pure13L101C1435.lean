import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40182 : Forces 13 101 9 [1,0,4,0,0,0,6,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step144599 : Forces 13 101 11 [1,8,4,0,0,0,6,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step144600 : Forces 13 101 11 [1,8,4,10,0,0,6,0,3,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step223006 : Forces 13 101 12 [1,8,4,0,10,0,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223007 : Forces 13 101 12 [1,8,4,11,10,0,6,0,3,0,5,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step423324 : Forces 13 101 15 [1,8,4,0,10,11,6,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423325 : Forces 13 101 15 [1,8,4,14,10,11,6,0,3,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step423326 : Forces 13 101 15 [1,8,4,0,10,11,6,14,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step423327 : Forces 13 101 15 [1,8,4,0,10,11,6,0,3,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step386126 : Forces 13 101 14 [1,8,4,0,10,11,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423326⟩, True.intro⟩, step423327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316538 : Forces 13 101 13 [1,8,4,0,10,11,6,0,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386126
  decide +kernel

theorem step223008 : Forces 13 101 12 [1,8,4,0,10,11,6,0,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316538
  decide +kernel

theorem step440683 : Forces 13 101 16 [1,8,4,0,10,0,6,11,3,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step440684 : Forces 13 101 16 [1,8,4,15,10,0,6,11,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x326292294822398a)] ?_
  decide +kernel

theorem step447955 : Forces 13 101 17 [1,8,4,0,10,15,6,11,3,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447956 : Forces 13 101 17 [1,8,4,16,10,15,6,11,3,0,5,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step447957 : Forces 13 101 17 [1,8,4,0,10,15,6,11,3,16,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step440685 : Forces 13 101 16 [1,8,4,0,10,15,6,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step447955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440686 : Forces 13 101 16 [1,8,4,0,10,0,6,11,3,15,5,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step423328 : Forces 13 101 15 [1,8,4,0,10,0,6,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step440683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440684⟩, True.intro⟩, step440685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386127 : Forces 13 101 14 [1,8,4,0,10,0,6,11,3,0,5,2] [] Required := by
  refine advance 7 9 ?_ step423328
  decide +kernel

theorem step316539 : Forces 13 101 13 [1,8,4,0,10,0,6,11,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386127
  decide +kernel

theorem step223009 : Forces 13 101 12 [1,8,4,0,10,0,6,11,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316539
  decide +kernel

theorem step223010 : Forces 13 101 12 [1,8,4,0,10,0,6,0,3,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step144601 : Forces 13 101 11 [1,8,4,0,10,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223007⟩, True.intro⟩, step223008⟩, True.intro⟩, step223009⟩, True.intro⟩, step223010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223011 : Forces 13 101 12 [1,8,4,0,0,10,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223012 : Forces 13 101 12 [1,8,4,11,0,10,6,0,3,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c3c52902946),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step423329 : Forces 13 101 15 [1,8,4,0,11,10,6,0,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423330 : Forces 13 101 15 [1,8,4,14,11,10,6,0,3,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step440687 : Forces 13 101 16 [1,8,4,0,11,10,6,14,3,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440688 : Forces 13 101 16 [1,8,4,15,11,10,6,14,3,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step440689 : Forces 13 101 16 [1,8,4,0,11,10,6,14,3,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step423331 : Forces 13 101 15 [1,8,4,0,11,10,6,14,3,0,5,2] [] Required := by
  refine splitGap ?_ step440687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423332 : Forces 13 101 15 [1,8,4,0,11,10,6,0,3,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step386128 : Forces 13 101 14 [1,8,4,0,11,10,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step423329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423331⟩, True.intro⟩, step423332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316540 : Forces 13 101 13 [1,8,4,0,11,10,6,0,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step386128
  decide +kernel

theorem step223013 : Forces 13 101 12 [1,8,4,0,11,10,6,0,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step316540
  decide +kernel

theorem step223014 : Forces 13 101 12 [1,8,4,0,0,10,6,11,3,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e58841842082102),(2857,p 0x162108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step223015 : Forces 13 101 12 [1,8,4,0,0,10,6,0,3,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step144602 : Forces 13 101 11 [1,8,4,0,0,10,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223012⟩, step223013⟩, True.intro⟩, True.intro⟩, step223014⟩, True.intro⟩, step223015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144603 : Forces 13 101 11 [1,8,4,0,0,0,6,10,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144604 : Forces 13 101 11 [1,8,4,0,0,0,6,0,3,10,5,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83621 : Forces 13 101 10 [1,8,4,0,0,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144600⟩, step144601⟩, step144602⟩, True.intro⟩, step144603⟩, True.intro⟩, step144604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40183 : Forces 13 101 9 [1,8,4,0,0,0,6,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83621
  decide +kernel

theorem step40184 : Forces 13 101 9 [1,0,4,8,0,0,6,0,3,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x32629264b41c9a239481ca3162882),(263,p 0x3262924c941c99e314814a3122082),(658,p 0x3262924c941c89e294814a3122082),(395,p 0x3252924c941c89e294814a3122082)] ?_
  decide +kernel

theorem step83622 : Forces 13 101 10 [1,0,4,0,8,0,6,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223016 : Forces 13 101 12 [1,9,4,0,8,0,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223017 : Forces 13 101 12 [1,9,4,11,8,0,6,0,3,0,5,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step316541 : Forces 13 101 13 [1,9,4,0,8,11,6,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316542 : Forces 13 101 13 [1,9,4,12,8,11,6,0,3,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step447958 : Forces 13 101 17 [1,9,4,0,8,11,6,12,3,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447959 : Forces 13 101 17 [1,9,4,16,8,11,6,12,3,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step447960 : Forces 13 101 17 [1,9,4,0,8,11,6,12,3,16,5,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step440690 : Forces 13 101 16 [1,9,4,0,8,11,6,12,3,0,5,2] [] Required := by
  refine splitGap ?_ step447958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423333 : Forces 13 101 15 [1,9,4,0,8,11,6,12,3,0,5,2] [] Required := by
  refine advance 7 9 ?_ step440690
  decide +kernel

theorem step386129 : Forces 13 101 14 [1,9,4,0,8,11,6,12,3,0,5,2] [] Required := by
  refine advance 0 3 ?_ step423333
  decide +kernel

theorem step316543 : Forces 13 101 13 [1,9,4,0,8,11,6,12,3,0,5,2] [] Required := by
  refine advance 1 3 ?_ step386129
  decide +kernel

theorem step316544 : Forces 13 101 13 [1,9,4,0,8,11,6,0,3,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step223018 : Forces 13 101 12 [1,9,4,0,8,11,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316543⟩, True.intro⟩, step316544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223019 : Forces 13 101 12 [1,9,4,0,8,0,6,11,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223020 : Forces 13 101 12 [1,9,4,0,8,0,6,0,3,11,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144605 : Forces 13 101 11 [1,9,4,0,8,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223017⟩, True.intro⟩, step223018⟩, True.intro⟩, step223019⟩, True.intro⟩, step223020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83623 : Forces 13 101 10 [1,9,4,0,8,0,6,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144605
  decide +kernel

theorem step83624 : Forces 13 101 10 [1,0,4,9,8,0,6,0,3,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x19314932620e4c931439881cc3162882),(833,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step144606 : Forces 13 101 11 [1,0,4,0,8,9,6,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144607 : Forces 13 101 11 [1,10,4,0,8,9,6,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step144608 : Forces 13 101 11 [1,0,4,10,8,9,6,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144609 : Forces 13 101 11 [1,0,4,0,8,9,6,10,3,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step144610 : Forces 13 101 11 [1,0,4,0,8,9,6,0,3,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step83625 : Forces 13 101 10 [1,0,4,0,8,9,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144607⟩, True.intro⟩, step144608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144609⟩, True.intro⟩, step144610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83626 : Forces 13 101 10 [1,0,4,0,8,0,6,9,3,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step83627 : Forces 13 101 10 [1,0,4,0,8,0,6,0,3,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40185 : Forces 13 101 9 [1,0,4,0,8,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83623⟩, True.intro⟩, step83624⟩, True.intro⟩, step83625⟩, True.intro⟩, step83626⟩, True.intro⟩, step83627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83628 : Forces 13 101 10 [1,0,4,0,0,8,6,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step83629 : Forces 13 101 10 [1,9,4,0,0,8,6,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step83630 : Forces 13 101 10 [1,0,4,9,0,8,6,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step144611 : Forces 13 101 11 [1,0,4,0,9,8,6,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144612 : Forces 13 101 11 [1,10,4,0,9,8,6,0,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144613 : Forces 13 101 11 [1,0,4,10,9,8,6,0,3,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step144614 : Forces 13 101 11 [1,0,4,0,9,8,6,10,3,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step144615 : Forces 13 101 11 [1,0,4,0,9,8,6,0,3,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step83631 : Forces 13 101 10 [1,0,4,0,9,8,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144612⟩, True.intro⟩, step144613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144614⟩, True.intro⟩, step144615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83632 : Forces 13 101 10 [1,0,4,0,0,8,6,9,3,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step83633 : Forces 13 101 10 [1,0,4,0,0,8,6,0,3,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step40186 : Forces 13 101 9 [1,0,4,0,0,8,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83629⟩, True.intro⟩, step83630⟩, step83631⟩, True.intro⟩, True.intro⟩, step83632⟩, True.intro⟩, step83633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40187 : Forces 13 101 9 [1,0,4,0,0,0,6,8,3,0,5,2] [] Required := by
  refine priced 10003 [(593,p 0x326292314818a3934cf1883162882),(222,p 0x326292314818a39344d1483162882),(222,p 0x14a50f2c910830e1882),(407,p 0xf2c910830e1882),(223,p 0x3cb10840e1882),(37,p 0x14a50a1082)] ?_
  decide +kernel

theorem step40188 : Forces 13 101 9 [1,0,4,0,0,0,6,0,3,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step18127 : Forces 13 101 8 [1,0,4,0,0,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40183⟩, True.intro⟩, step40184⟩, step40185⟩, step40186⟩, True.intro⟩, step40187⟩, True.intro⟩, step40188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8354 : Forces 13 101 7 [1,0,4,0,0,0,6,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18127
  decide +kernel

theorem step8355 : Forces 13 101 7 [1,0,4,0,0,0,0,6,3,0,5,2] [] Required := by
  refine priced 10000 [(748,p 0x64c524629055344d1883162882),(233,p 0x64c52462904d344d1883122082),(47,p 0x64c52462904d344b1483122082),(187,p 0x44f2c910830e1882),(187,p 0x3cd14a50e1882),(280,p 0xf18c60e1082)] ?_
  decide +kernel

theorem step8356 : Forces 13 101 7 [1,0,4,0,0,0,0,0,3,6,5,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step3199 : Forces 13 101 6 [1,0,0,4,0,0,0,0,3,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d34472905962882),(1,p 0x32c98a4934d13c62904922082),(1,p 0xc98a51344f34529038e1882)] ?_
  decide +kernel

theorem step18128 : Forces 13 101 8 [1,5,0,4,0,0,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step18129 : Forces 13 101 8 [1,5,7,4,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 40 [(1,p 0xcb262926533cd18a40a51852882942),(1,p 0x1964c524aa679a2948),(2,p 0x1954a5249a679a2948),(7,p 0x1954a52499e79a2948),(3,p 0x65529492679e294a)] ?_
  decide +kernel

theorem step18130 : Forces 13 101 8 [1,5,0,4,7,0,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0xcb262926554c8314398834518828c2),(370,p 0xcb262925533c731439882c418820c2),(370,p 0x316b1e318c)] ?_
  decide +kernel

theorem step40189 : Forces 13 101 9 [1,5,0,4,0,7,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step40190 : Forces 13 101 9 [1,5,8,4,0,7,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(930,p 0x65931492a992730f18a40c51852882942),(233,p 0xcb262925511ce61a2948),(697,p 0x32a94a493447398294a),(233,p 0x32a94a4933c7398294a)] ?_
  decide +kernel

theorem step40191 : Forces 13 101 9 [1,5,0,4,8,7,0,0,3,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314932a92730839439c834518828c2),(1,p 0x65931492a990730739439c82c418820c2)] ?_
  decide +kernel

theorem step40192 : Forces 13 101 9 [1,5,0,4,0,7,8,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step40193 : Forces 13 101 9 [1,5,0,4,0,7,0,8,3,0,0,2] [] Required := by
  refine priced 137 [(2,p 0x659314918a41928e626494834618830c2),(1,p 0x659314918a41524e61e394834518828c2),(4,p 0x659314918a41324e61e394834518828c2),(1,p 0x659314918a41324e61e39482c418820c2),(8,p 0x659314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step40194 : Forces 13 101 9 [1,5,0,4,0,7,0,0,3,8,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d25531ce61e314824418820c2),(313,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step83634 : Forces 13 101 10 [1,5,0,4,0,7,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83635 : Forces 13 101 10 [1,5,9,4,0,7,0,0,3,0,8,2] [] Required := by
  refine priced 33 [(3,p 0x1931492a992730f18a40a51852882942),(2,p 0x64c5249a641cc3452902946),(1,p 0x4c739c294a)] ?_
  decide +kernel

theorem step223021 : Forces 13 101 12 [1,5,0,4,9,7,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223022 : Forces 13 101 12 [1,5,11,4,9,7,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step316545 : Forces 13 101 13 [1,5,0,4,9,7,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316546 : Forces 13 101 13 [1,5,12,4,9,7,11,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step316547 : Forces 13 101 13 [1,5,0,4,9,7,11,12,3,0,8,2] [] Required := by
  refine priced 49 [(4,p 0xc98a48c520528e34518828c2),(1,p 0x64a52452902c518828c2)] ?_
  decide +kernel

theorem step316548 : Forces 13 101 13 [1,5,0,4,9,7,11,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step223023 : Forces 13 101 12 [1,5,0,4,9,7,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316547⟩, True.intro⟩, step316548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223024 : Forces 13 101 12 [1,5,0,4,9,7,0,11,3,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0xc98a48c520a92730939439c834618830c2),(834,p 0x54a52439ce)] ?_
  decide +kernel

theorem step316549 : Forces 13 101 13 [1,5,0,4,9,7,0,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step316550 : Forces 13 101 13 [1,5,12,4,9,7,0,0,3,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step316551 : Forces 13 101 13 [1,5,0,4,9,7,12,0,3,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step316552 : Forces 13 101 13 [1,5,0,4,9,7,0,12,3,11,8,2] [] Required := by
  refine priced 10 [(1,p 0x992730739439c834518828c2),(2,p 0x39ce)] ?_
  decide +kernel

theorem step223025 : Forces 13 101 12 [1,5,0,4,9,7,0,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step316549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316551⟩, step316552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144616 : Forces 13 101 11 [1,5,0,4,9,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223023⟩, step223024⟩, True.intro⟩, step223025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83636 : Forces 13 101 10 [1,5,0,4,9,7,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144616
  decide +kernel

theorem step83637 : Forces 13 101 10 [1,5,0,4,0,7,9,0,3,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step223026 : Forces 13 101 12 [1,5,0,4,0,7,0,9,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223027 : Forces 13 101 12 [1,5,11,4,0,7,0,9,3,0,8,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f1ca40c51852882942),(1,p 0x32629229482649cc3462902946),(3,p 0x39ce)] ?_
  decide +kernel

theorem step223028 : Forces 13 101 12 [1,5,0,4,11,7,0,9,3,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520a92730939441c834518828c2),(667,p 0xc98a48c520992730839439c834518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step223029 : Forces 13 101 12 [1,5,0,4,0,7,11,9,3,0,8,2] [] Required := by
  refine priced 9999 [(177,p 0xc98a48c520628e294626494834618830c2),(88,p 0x64c5246290294726414834618830c2),(974,p 0x32629229481e31482c418820c2)] ?_
  decide +kernel

theorem step223030 : Forces 13 101 12 [1,5,0,4,0,7,0,9,3,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step144617 : Forces 13 101 11 [1,5,0,4,0,7,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step223026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223027⟩, True.intro⟩, step223028⟩, True.intro⟩, step223029⟩, True.intro⟩, True.intro⟩, step223030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83638 : Forces 13 101 10 [1,5,0,4,0,7,0,9,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144617
  decide +kernel

theorem step83639 : Forces 13 101 10 [1,5,0,4,0,7,0,0,3,9,8,2] [] Required := by
  refine priced 25 [(1,p 0x65524e61e39482c418820c2),(3,p 0x5531ce61e314824418820c2),(1,p 0x739c294a),(2,p 0x294a)] ?_
  decide +kernel

theorem step40195 : Forces 13 101 9 [1,5,0,4,0,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83635⟩, True.intro⟩, step83636⟩, True.intro⟩, step83637⟩, step83638⟩, True.intro⟩, step83639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18131 : Forces 13 101 8 [1,5,0,4,0,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40190⟩, True.intro⟩, step40191⟩, True.intro⟩, step40192⟩, step40193⟩, True.intro⟩, step40194⟩, step40195⟩, True.intro⟩
  decide +kernel

theorem step40196 : Forces 13 101 9 [1,5,0,4,0,0,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step40197 : Forces 13 101 9 [1,5,8,4,0,0,7,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step40198 : Forces 13 101 9 [1,5,0,4,8,0,7,0,3,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492a520e4c731439882c518828c2),(1,p 0x65931492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step40199 : Forces 13 101 9 [1,5,0,4,0,8,7,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step40200 : Forces 13 101 9 [1,5,0,4,0,0,7,8,3,0,0,2] [] Required := by
  refine priced 9997 [(816,p 0x659314918a40a51c9a239482c518828c2),(204,p 0x32c98a48a52099e31482c418820c2),(204,p 0x1954a52489a294824418820c2),(409,p 0xc5ac318c)] ?_
  decide +kernel

theorem step40201 : Forces 13 101 9 [1,5,0,4,0,0,7,0,3,8,0,2] [] Required := by
  refine priced 10000 [(234,p 0x64c5a862d264a41c99e39482c518828c2),(235,p 0x64c5a862d264a41c99e39482c418820c2),(625,p 0x64c5a862d254941c89e39482c418820c2),(312,p 0x64c5a862d254941c79e314824418820c2),(313,p 0x316b1a294a)] ?_
  decide +kernel

theorem step83640 : Forces 13 101 10 [1,5,0,4,0,0,7,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step83641 : Forces 13 101 10 [1,5,9,4,0,0,7,0,3,0,8,2] [] Required := by
  refine priced 33 [(3,p 0x1931492a4a0e4cf18a40a51852882942),(2,p 0x64c52499283913452902946),(1,p 0x25081a294a)] ?_
  decide +kernel

theorem step223031 : Forces 13 101 12 [1,5,0,4,9,0,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223032 : Forces 13 101 12 [1,5,11,4,9,0,7,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316553 : Forces 13 101 13 [1,5,0,4,9,11,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316554 : Forces 13 101 13 [1,5,12,4,9,11,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step316555 : Forces 13 101 13 [1,5,0,4,9,11,7,12,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step316556 : Forces 13 101 13 [1,5,0,4,9,11,7,0,3,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step223033 : Forces 13 101 12 [1,5,0,4,9,11,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316555⟩, True.intro⟩, step316556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223034 : Forces 13 101 12 [1,5,0,4,9,0,7,11,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step223035 : Forces 13 101 12 [1,5,0,4,9,0,7,0,3,11,8,2] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step144618 : Forces 13 101 11 [1,5,0,4,9,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223032⟩, True.intro⟩, True.intro⟩, step223033⟩, True.intro⟩, step223034⟩, True.intro⟩, step223035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83642 : Forces 13 101 10 [1,5,0,4,9,0,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144618
  decide +kernel

theorem step83643 : Forces 13 101 10 [1,5,0,4,0,9,7,0,3,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83644 : Forces 13 101 10 [1,5,0,4,0,0,7,9,3,0,8,2] [] Required := by
  refine priced 10005 [(49,p 0x19314918a40c51caa649483c618830c2),(390,p 0x19314918a40a51c9a239482c518828c2),(195,p 0xc98a48a52099e39482c518828c2),(586,p 0xc98a48a52099e31482c418820c2)] ?_
  decide +kernel

theorem step83645 : Forces 13 101 10 [1,5,0,4,0,0,7,0,3,9,8,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step40202 : Forces 13 101 9 [1,5,0,4,0,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83641⟩, True.intro⟩, step83642⟩, step83643⟩, True.intro⟩, step83644⟩, True.intro⟩, step83645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18132 : Forces 13 101 8 [1,5,0,4,0,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40197⟩, True.intro⟩, step40198⟩, step40199⟩, True.intro⟩, step40200⟩, True.intro⟩, step40201⟩, step40202⟩, True.intro⟩
  decide +kernel

theorem step18133 : Forces 13 101 8 [1,5,0,4,0,0,0,7,3,0,0,2] [] Required := by
  refine priced 10001 [(541,p 0xcb2629231482a9a2394834518828c2),(270,p 0xcb2629231482a9a239482c518828c2),(270,p 0xcb2629229482699a31482c418820c2),(270,p 0x62d63c631818c6),(271,p 0xc5ac318c)] ?_
  decide +kernel

theorem step18134 : Forces 13 101 8 [1,5,0,4,0,0,0,0,3,7,0,2] [] Required := by
  refine priced 10000 [(583,p 0xc98b50c5a4caa99e394834518828c2),(167,p 0xc98b50c5a4caa99e39482c418820c2),(500,p 0xc98b50c5a4aa679e314824418820c2),(500,p 0xc5ac79a294a)] ?_
  decide +kernel

end Pure13L101
