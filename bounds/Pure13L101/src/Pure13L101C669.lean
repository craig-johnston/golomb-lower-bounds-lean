import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30691 : Forces 13 101 9 [1,0,6,0,4,0,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step119753 : Forces 13 101 11 [1,8,6,0,4,0,0,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step119754 : Forces 13 101 11 [1,8,6,10,4,0,0,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step119755 : Forces 13 101 11 [1,8,6,0,4,10,0,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step190554 : Forces 13 101 12 [1,8,6,0,4,0,10,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190555 : Forces 13 101 12 [1,8,6,11,4,0,10,0,7,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step190556 : Forces 13 101 12 [1,8,6,0,4,11,10,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step278385 : Forces 13 101 13 [1,8,6,0,4,0,10,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278386 : Forces 13 101 13 [1,8,6,12,4,0,10,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step362668 : Forces 13 101 14 [1,8,6,0,4,12,10,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362669 : Forces 13 101 14 [1,8,6,13,4,12,10,11,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step362670 : Forces 13 101 14 [1,8,6,0,4,12,10,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278387 : Forces 13 101 13 [1,8,6,0,4,12,10,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step362668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278388 : Forces 13 101 13 [1,8,6,0,4,0,10,11,7,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190557 : Forces 13 101 12 [1,8,6,0,4,0,10,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step278385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278386⟩, True.intro⟩, step278387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190558 : Forces 13 101 12 [1,8,6,0,4,0,10,0,7,11,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x990838f18c5162906),(1666,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step119756 : Forces 13 101 11 [1,8,6,0,4,0,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190555⟩, True.intro⟩, step190556⟩, True.intro⟩, step190557⟩, True.intro⟩, step190558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190559 : Forces 13 101 12 [1,8,6,0,4,0,0,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190560 : Forces 13 101 12 [1,8,6,11,4,0,0,10,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step190561 : Forces 13 101 12 [1,8,6,0,4,11,0,10,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step278389 : Forces 13 101 13 [1,8,6,0,4,0,11,10,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278390 : Forces 13 101 13 [1,8,6,12,4,0,11,10,7,0,2,3] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c83143988),(666,p 0x3262924473143188)] ?_
  decide +kernel

theorem step362671 : Forces 13 101 14 [1,8,6,0,4,12,11,10,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362672 : Forces 13 101 14 [1,8,6,13,4,12,11,10,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step362673 : Forces 13 101 14 [1,8,6,0,4,12,11,10,7,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step278391 : Forces 13 101 13 [1,8,6,0,4,12,11,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step362671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278392 : Forces 13 101 13 [1,8,6,0,4,0,11,10,7,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190562 : Forces 13 101 12 [1,8,6,0,4,0,11,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step278389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278390⟩, True.intro⟩, step278391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190563 : Forces 13 101 12 [1,8,6,0,4,0,0,10,7,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] ?_
  decide +kernel

theorem step119757 : Forces 13 101 11 [1,8,6,0,4,0,0,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step190559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190560⟩, True.intro⟩, step190561⟩, step190562⟩, True.intro⟩, True.intro⟩, step190563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119758 : Forces 13 101 11 [1,8,6,0,4,0,0,0,7,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65034 : Forces 13 101 10 [1,8,6,0,4,0,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step119753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119754⟩, True.intro⟩, step119755⟩, step119756⟩, step119757⟩, True.intro⟩, step119758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30692 : Forces 13 101 9 [1,8,6,0,4,0,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65034
  decide +kernel

theorem step30693 : Forces 13 101 9 [1,0,6,8,4,0,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step65035 : Forces 13 101 10 [1,0,6,0,4,8,0,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step190564 : Forces 13 101 12 [1,9,6,0,4,8,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step190565 : Forces 13 101 12 [1,9,6,11,4,8,0,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step362674 : Forces 13 101 14 [1,9,6,0,4,8,11,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362675 : Forces 13 101 14 [1,9,6,13,4,8,11,0,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step410958 : Forces 13 101 15 [1,9,6,0,4,8,11,13,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410959 : Forces 13 101 15 [1,9,6,14,4,8,11,13,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step410960 : Forces 13 101 15 [1,9,6,0,4,8,11,13,7,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362676 : Forces 13 101 14 [1,9,6,0,4,8,11,13,7,0,2,3] [] Required := by
  refine splitGap ?_ step410958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362677 : Forces 13 101 14 [1,9,6,0,4,8,11,0,7,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278393 : Forces 13 101 13 [1,9,6,0,4,8,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step362674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362676⟩, True.intro⟩, step362677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190566 : Forces 13 101 12 [1,9,6,0,4,8,11,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278393
  decide +kernel

theorem step362678 : Forces 13 101 14 [1,9,6,0,4,8,0,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362679 : Forces 13 101 14 [1,9,6,13,4,8,0,11,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step410961 : Forces 13 101 15 [1,9,6,0,4,8,13,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410962 : Forces 13 101 15 [1,9,6,14,4,8,13,11,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step410963 : Forces 13 101 15 [1,9,6,0,4,8,13,11,7,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step362680 : Forces 13 101 14 [1,9,6,0,4,8,13,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step410961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362681 : Forces 13 101 14 [1,9,6,0,4,8,0,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278394 : Forces 13 101 13 [1,9,6,0,4,8,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step362678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362679⟩, True.intro⟩, True.intro⟩, step362680⟩, True.intro⟩, True.intro⟩, step362681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190567 : Forces 13 101 12 [1,9,6,0,4,8,0,11,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278394
  decide +kernel

theorem step190568 : Forces 13 101 12 [1,9,6,0,4,8,0,0,7,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119759 : Forces 13 101 11 [1,9,6,0,4,8,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190565⟩, True.intro⟩, True.intro⟩, step190566⟩, step190567⟩, True.intro⟩, step190568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65036 : Forces 13 101 10 [1,9,6,0,4,8,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119759
  decide +kernel

theorem step65037 : Forces 13 101 10 [1,0,6,9,4,8,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step119760 : Forces 13 101 11 [1,0,6,0,4,8,9,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119761 : Forces 13 101 11 [1,10,6,0,4,8,9,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step119762 : Forces 13 101 11 [1,0,6,10,4,8,9,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step119763 : Forces 13 101 11 [1,0,6,0,4,8,9,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step119764 : Forces 13 101 11 [1,0,6,0,4,8,9,0,7,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65038 : Forces 13 101 10 [1,0,6,0,4,8,9,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step119760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119761⟩, True.intro⟩, step119762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119763⟩, True.intro⟩, step119764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119765 : Forces 13 101 11 [1,0,6,0,4,8,0,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step119766 : Forces 13 101 11 [1,10,6,0,4,8,0,9,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step119767 : Forces 13 101 11 [1,0,6,10,4,8,0,9,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step119768 : Forces 13 101 11 [1,0,6,0,4,8,10,9,7,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119769 : Forces 13 101 11 [1,0,6,0,4,8,0,9,7,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65039 : Forces 13 101 10 [1,0,6,0,4,8,0,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step119765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119766⟩, True.intro⟩, step119767⟩, True.intro⟩, True.intro⟩, step119768⟩, True.intro⟩, True.intro⟩, step119769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65040 : Forces 13 101 10 [1,0,6,0,4,8,0,0,7,9,2,3] [] Required := by
  refine priced 10 [(2,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step30694 : Forces 13 101 9 [1,0,6,0,4,8,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65036⟩, True.intro⟩, step65037⟩, True.intro⟩, True.intro⟩, step65038⟩, step65039⟩, True.intro⟩, step65040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65041 : Forces 13 101 10 [1,0,6,0,4,0,8,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step190569 : Forces 13 101 12 [1,9,6,0,4,0,8,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190570 : Forces 13 101 12 [1,9,6,11,4,0,8,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190571 : Forces 13 101 12 [1,9,6,0,4,11,8,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step278395 : Forces 13 101 13 [1,9,6,0,4,0,8,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278396 : Forces 13 101 13 [1,9,6,12,4,0,8,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step278397 : Forces 13 101 13 [1,9,6,0,4,12,8,11,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step278398 : Forces 13 101 13 [1,9,6,0,4,0,8,11,7,12,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step190572 : Forces 13 101 12 [1,9,6,0,4,0,8,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step278395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278396⟩, True.intro⟩, step278397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190573 : Forces 13 101 12 [1,9,6,0,4,0,8,0,7,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119770 : Forces 13 101 11 [1,9,6,0,4,0,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190570⟩, True.intro⟩, step190571⟩, True.intro⟩, step190572⟩, True.intro⟩, step190573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65042 : Forces 13 101 10 [1,9,6,0,4,0,8,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119770
  decide +kernel

theorem step65043 : Forces 13 101 10 [1,0,6,9,4,0,8,0,7,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step119771 : Forces 13 101 11 [1,0,6,0,4,9,8,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119772 : Forces 13 101 11 [1,10,6,0,4,9,8,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step119773 : Forces 13 101 11 [1,0,6,10,4,9,8,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step119774 : Forces 13 101 11 [1,0,6,0,4,9,8,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step119775 : Forces 13 101 11 [1,0,6,0,4,9,8,0,7,10,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step65044 : Forces 13 101 10 [1,0,6,0,4,9,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step119771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119772⟩, True.intro⟩, step119773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119774⟩, True.intro⟩, step119775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65045 : Forces 13 101 10 [1,0,6,0,4,0,8,9,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65046 : Forces 13 101 10 [1,0,6,0,4,0,8,0,7,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30695 : Forces 13 101 9 [1,0,6,0,4,0,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65042⟩, True.intro⟩, step65043⟩, True.intro⟩, step65044⟩, True.intro⟩, step65045⟩, True.intro⟩, step65046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65047 : Forces 13 101 10 [1,0,6,0,4,0,0,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step65048 : Forces 13 101 10 [1,9,6,0,4,0,0,8,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step65049 : Forces 13 101 10 [1,0,6,9,4,0,0,8,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step119776 : Forces 13 101 11 [1,0,6,0,4,9,0,8,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step278399 : Forces 13 101 13 [1,10,6,0,4,9,0,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278400 : Forces 13 101 13 [1,10,6,12,4,9,0,8,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step410964 : Forces 13 101 15 [1,10,6,0,4,9,12,8,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410965 : Forces 13 101 15 [1,10,6,14,4,9,12,8,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step410966 : Forces 13 101 15 [1,10,6,0,4,9,12,8,7,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step362682 : Forces 13 101 14 [1,10,6,0,4,9,12,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step410964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278401 : Forces 13 101 13 [1,10,6,0,4,9,12,8,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362682
  decide +kernel

theorem step278402 : Forces 13 101 13 [1,10,6,0,4,9,0,8,7,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190574 : Forces 13 101 12 [1,10,6,0,4,9,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step278399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278400⟩, True.intro⟩, True.intro⟩, step278401⟩, True.intro⟩, True.intro⟩, step278402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119777 : Forces 13 101 11 [1,10,6,0,4,9,0,8,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step190574
  decide +kernel

theorem step119778 : Forces 13 101 11 [1,0,6,10,4,9,0,8,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step119779 : Forces 13 101 11 [1,0,6,0,4,9,10,8,7,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119780 : Forces 13 101 11 [1,0,6,0,4,9,0,8,7,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65050 : Forces 13 101 10 [1,0,6,0,4,9,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step119776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119777⟩, True.intro⟩, step119778⟩, True.intro⟩, True.intro⟩, step119779⟩, True.intro⟩, True.intro⟩, step119780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65051 : Forces 13 101 10 [1,0,6,0,4,0,9,8,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65052 : Forces 13 101 10 [1,0,6,0,4,0,0,8,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30696 : Forces 13 101 9 [1,0,6,0,4,0,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step65047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65048⟩, True.intro⟩, step65049⟩, True.intro⟩, step65050⟩, step65051⟩, True.intro⟩, True.intro⟩, step65052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30697 : Forces 13 101 9 [1,0,6,0,4,0,0,0,7,8,2,3] [] Required := by
  refine priced 10000 [(833,p 0xba678e628d14830e1882),(1250,p 0x9a278c628b14830e1882),(417,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step14053 : Forces 13 101 8 [1,0,6,0,4,0,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30692⟩, True.intro⟩, step30693⟩, True.intro⟩, step30694⟩, step30695⟩, step30696⟩, True.intro⟩, step30697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30698 : Forces 13 101 9 [1,0,6,0,4,0,0,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step30699 : Forces 13 101 9 [1,8,6,0,4,0,0,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step30700 : Forces 13 101 9 [1,0,6,8,4,0,0,0,0,7,2,3] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step30701 : Forces 13 101 9 [1,0,6,0,4,8,0,0,0,7,2,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step30702 : Forces 13 101 9 [1,0,6,0,4,0,8,0,0,7,2,3] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882),(1,p 0x4210)] ?_
  decide +kernel

theorem step119781 : Forces 13 101 11 [1,0,6,0,4,0,0,8,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step119782 : Forces 13 101 11 [1,10,6,0,4,0,0,8,0,7,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step119783 : Forces 13 101 11 [1,0,6,10,4,0,0,8,0,7,2,3] [] Required := by
  refine priced 10000 [(978,p 0xc989413448314398818c3162882),(109,p 0xc9894113c6314318818c3162882),(326,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step190575 : Forces 13 101 12 [1,0,6,0,4,10,0,8,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step190576 : Forces 13 101 12 [1,11,6,0,4,10,0,8,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step190577 : Forces 13 101 12 [1,0,6,11,4,10,0,8,0,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step362683 : Forces 13 101 14 [1,0,6,0,4,10,11,8,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step362684 : Forces 13 101 14 [1,13,6,0,4,10,11,8,0,7,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step362685 : Forces 13 101 14 [1,0,6,13,4,10,11,8,0,7,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step362686 : Forces 13 101 14 [1,0,6,0,4,10,11,8,13,7,2,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step278403 : Forces 13 101 13 [1,0,6,0,4,10,11,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step362683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step362684⟩, True.intro⟩, step362685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190578 : Forces 13 101 12 [1,0,6,0,4,10,11,8,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step278403
  decide +kernel

theorem step190579 : Forces 13 101 12 [1,0,6,0,4,10,0,8,11,7,2,3] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step119784 : Forces 13 101 11 [1,0,6,0,4,10,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step190575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190576⟩, True.intro⟩, step190577⟩, True.intro⟩, True.intro⟩, step190578⟩, True.intro⟩, step190579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190580 : Forces 13 101 12 [1,0,6,0,4,0,10,8,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step190581 : Forces 13 101 12 [1,11,6,0,4,0,10,8,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step190582 : Forces 13 101 12 [1,0,6,11,4,0,10,8,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step362687 : Forces 13 101 14 [1,0,6,0,4,11,10,8,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step445604 : Forces 13 101 17 [1,13,6,0,4,11,10,8,0,7,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445605 : Forces 13 101 17 [1,13,6,16,4,11,10,8,0,7,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step445606 : Forces 13 101 17 [1,13,6,0,4,11,10,8,16,7,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step435322 : Forces 13 101 16 [1,13,6,0,4,11,10,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step445604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410967 : Forces 13 101 15 [1,13,6,0,4,11,10,8,0,7,2,3] [] Required := by
  refine advance 4 6 ?_ step435322
  decide +kernel

theorem step362688 : Forces 13 101 14 [1,13,6,0,4,11,10,8,0,7,2,3] [] Required := by
  refine advance 0 2 ?_ step410967
  decide +kernel

theorem step362689 : Forces 13 101 14 [1,0,6,13,4,11,10,8,0,7,2,3] [] Required := by
  refine priced 10002 [(373,p 0x64c4a0524e2526162882),(75,p 0x64c4a04a4e2526162882),(373,p 0x3262502527162882),(75,p 0x192928161882),(149,p 0x1525280e1882),(373,p 0x29290e1882),(149,p 0x25290e1882),(75,p 0xa1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step362690 : Forces 13 101 14 [1,0,6,0,4,11,10,8,13,7,2,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step278404 : Forces 13 101 13 [1,0,6,0,4,11,10,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step362687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step362688⟩, True.intro⟩, step362689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190583 : Forces 13 101 12 [1,0,6,0,4,11,10,8,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step278404
  decide +kernel

theorem step190584 : Forces 13 101 12 [1,0,6,0,4,0,10,8,11,7,2,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step119785 : Forces 13 101 11 [1,0,6,0,4,0,10,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step190580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190581⟩, True.intro⟩, step190582⟩, True.intro⟩, step190583⟩, True.intro⟩, True.intro⟩, step190584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119786 : Forces 13 101 11 [1,0,6,0,4,0,0,8,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step65053 : Forces 13 101 10 [1,0,6,0,4,0,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step119781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119782⟩, True.intro⟩, step119783⟩, True.intro⟩, step119784⟩, step119785⟩, True.intro⟩, step119786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30703 : Forces 13 101 9 [1,0,6,0,4,0,0,8,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step65053
  decide +kernel

theorem step30704 : Forces 13 101 9 [1,0,6,0,4,0,0,0,8,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0xba678e628d14830e1882),(1250,p 0x9a278c628b14830e1882),(417,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step14054 : Forces 13 101 8 [1,0,6,0,4,0,0,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30699⟩, True.intro⟩, step30700⟩, True.intro⟩, step30701⟩, step30702⟩, step30703⟩, step30704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
