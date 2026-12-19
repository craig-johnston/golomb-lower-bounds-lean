import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8341 : Forces 13 101 7 [1,0,4,0,0,0,5,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step40146 : Forces 13 101 9 [1,6,4,0,0,0,5,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step40147 : Forces 13 101 9 [1,6,4,8,0,0,5,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step83557 : Forces 13 101 10 [1,6,4,0,8,0,5,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83558 : Forces 13 101 10 [1,6,4,9,8,0,5,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step83559 : Forces 13 101 10 [1,6,4,0,8,9,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(385,p 0x32c98a499290714830941478e41862083102),(384,p 0x32c98a495290712830941478c41852082902),(385,p 0xcaa52924c841c2108),(1923,p 0x325294)] ?_
  decide +kernel

theorem step83560 : Forces 13 101 10 [1,6,4,0,8,0,5,9,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step83561 : Forces 13 101 10 [1,6,4,0,8,0,5,0,3,9,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e44731468a41842082102),(417,p 0x3262d431692a4a0e3c731468a41842082102),(417,p 0xc98b50c5a4a92838f1cc5162106),(1250,p 0x318c)] ?_
  decide +kernel

theorem step83562 : Forces 13 101 10 [1,6,4,0,8,0,5,0,3,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40148 : Forces 13 101 9 [1,6,4,0,8,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83558⟩, True.intro⟩, step83559⟩, True.intro⟩, step83560⟩, True.intro⟩, step83561⟩, step83562⟩, True.intro⟩
  decide +kernel

theorem step83563 : Forces 13 101 10 [1,6,4,0,0,8,5,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step83564 : Forces 13 101 10 [1,6,4,9,0,8,5,0,3,0,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step83565 : Forces 13 101 10 [1,6,4,0,9,8,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(385,p 0x32c98a499290714830941478e41862083102),(384,p 0x32c98a495290712830941478c41852082902),(385,p 0xcaa52924c841c2108),(1923,p 0x325294)] ?_
  decide +kernel

theorem step83566 : Forces 13 101 10 [1,6,4,0,0,8,5,9,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x65529491a2108)] ?_
  decide +kernel

theorem step83567 : Forces 13 101 10 [1,6,4,0,0,8,5,0,3,9,0,2] [] Required := by
  refine priced 10003 [(333,p 0x3262d431692a520e25061e68c41852082902),(223,p 0x3262d431692a520e25061e58841842082102),(1111,p 0x19316a18b49525071e58841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83568 : Forces 13 101 10 [1,6,4,0,0,8,5,0,3,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40149 : Forces 13 101 9 [1,6,4,0,0,8,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83564⟩, step83565⟩, True.intro⟩, True.intro⟩, step83566⟩, True.intro⟩, step83567⟩, step83568⟩, True.intro⟩
  decide +kernel

theorem step40150 : Forces 13 101 9 [1,6,4,0,0,0,5,8,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step40151 : Forces 13 101 9 [1,6,4,0,0,0,5,0,3,8,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step40152 : Forces 13 101 9 [1,6,4,0,0,0,5,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step18103 : Forces 13 101 8 [1,6,4,0,0,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40147⟩, step40148⟩, step40149⟩, True.intro⟩, step40150⟩, True.intro⟩, step40151⟩, step40152⟩, True.intro⟩
  decide +kernel

theorem step8342 : Forces 13 101 7 [1,6,4,0,0,0,5,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18103
  decide +kernel

theorem step8343 : Forces 13 101 7 [1,0,4,6,0,0,5,0,3,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step18104 : Forces 13 101 8 [1,0,4,0,6,0,5,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step83569 : Forces 13 101 10 [1,7,4,0,6,0,5,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83570 : Forces 13 101 10 [1,7,4,9,6,0,5,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step83571 : Forces 13 101 10 [1,7,4,0,6,9,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(385,p 0x32c98a499290714830941478e41862083102),(384,p 0x32c98a495290712830941478c41852082902),(385,p 0xcaa52924c841c2108),(1923,p 0x325294)] ?_
  decide +kernel

theorem step83572 : Forces 13 101 10 [1,7,4,0,6,0,5,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83573 : Forces 13 101 10 [1,7,4,0,6,0,5,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step83574 : Forces 13 101 10 [1,7,4,0,6,0,5,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40153 : Forces 13 101 9 [1,7,4,0,6,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83570⟩, True.intro⟩, step83571⟩, True.intro⟩, step83572⟩, True.intro⟩, step83573⟩, step83574⟩, True.intro⟩
  decide +kernel

theorem step18105 : Forces 13 101 8 [1,7,4,0,6,0,5,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step40153
  decide +kernel

theorem step18106 : Forces 13 101 8 [1,0,4,7,6,0,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step18107 : Forces 13 101 8 [1,0,4,0,6,7,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18108 : Forces 13 101 8 [1,0,4,0,6,0,5,7,3,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step18109 : Forces 13 101 8 [1,0,4,0,6,0,5,0,3,7,0,2] [] Required := by
  refine priced 10000 [(263,p 0x64c5a862d264c41ca94628f1c831a3082),(1053,p 0x64c5a862d254941c78e628b1483122082),(263,p 0x316b12840f1cc50e1882),(263,p 0xc5ac318c)] ?_
  decide +kernel

theorem step40154 : Forces 13 101 9 [1,0,4,0,6,0,5,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step40155 : Forces 13 101 9 [1,8,4,0,6,0,5,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40156 : Forces 13 101 9 [1,0,4,8,6,0,5,0,3,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c831439881cc3162882),(263,p 0xc98a493250726398a18c4122082),(658,p 0x64c52499283911cc5122082),(395,p 0x64a52499283911cc5122082)] ?_
  decide +kernel

theorem step144544 : Forces 13 101 11 [1,0,4,0,6,8,5,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144545 : Forces 13 101 11 [1,10,4,0,6,8,5,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144546 : Forces 13 101 11 [1,0,4,10,6,8,5,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step144547 : Forces 13 101 11 [1,0,4,0,6,8,5,10,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144548 : Forces 13 101 11 [1,0,4,0,6,8,5,0,3,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step83575 : Forces 13 101 10 [1,0,4,0,6,8,5,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144545⟩, True.intro⟩, step144546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144547⟩, True.intro⟩, step144548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40157 : Forces 13 101 9 [1,0,4,0,6,8,5,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83575
  decide +kernel

theorem step40158 : Forces 13 101 9 [1,0,4,0,6,0,5,8,3,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c992628d1883162882),(2,p 0xc98a48c520990628d1883162882),(1,p 0xd18c50e1882)] ?_
  decide +kernel

theorem step40159 : Forces 13 101 9 [1,0,4,0,6,0,5,0,3,8,7,2] [] Required := by
  refine priced 10004 [(313,p 0x64c41c890628f1483162882),(625,p 0x4c941c78e628f14830e1882),(312,p 0x4c941c78e628b14830e1882),(625,p 0x4c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step18110 : Forces 13 101 8 [1,0,4,0,6,0,5,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40155⟩, True.intro⟩, step40156⟩, True.intro⟩, step40157⟩, True.intro⟩, step40158⟩, True.intro⟩, step40159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8344 : Forces 13 101 7 [1,0,4,0,6,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18105⟩, True.intro⟩, step18106⟩, True.intro⟩, step18107⟩, True.intro⟩, step18108⟩, True.intro⟩, step18109⟩, step18110⟩, True.intro⟩
  decide +kernel

theorem step18111 : Forces 13 101 8 [1,0,4,0,0,6,5,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step18112 : Forces 13 101 8 [1,7,4,0,0,6,5,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step18113 : Forces 13 101 8 [1,0,4,7,0,6,5,0,3,0,0,2] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step18114 : Forces 13 101 8 [1,0,4,0,7,6,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18115 : Forces 13 101 8 [1,0,4,0,0,6,5,7,3,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step18116 : Forces 13 101 8 [1,0,4,0,0,6,5,0,3,7,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d264c41c520c4cf1c831a3082),(250,p 0x64c5a862d254a41c4a0c3cd1483122082),(562,p 0x64c5a862d24c941c420c3cd1083122082),(250,p 0xc98b50c5a44a103c910830e1882),(250,p 0x62d614a50e1882)] ?_
  decide +kernel

theorem step40160 : Forces 13 101 9 [1,0,4,0,0,6,5,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step40161 : Forces 13 101 9 [1,8,4,0,0,6,5,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40162 : Forces 13 101 9 [1,0,4,8,0,6,5,0,3,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e25062239481ca3162882),(263,p 0x193149264a0e25061e314814a3122082),(658,p 0x193149264a0e21061e294814a3122082),(395,p 0x192949264a0e21061e294814a3122082)] ?_
  decide +kernel

theorem step144549 : Forces 13 101 11 [1,0,4,0,8,6,5,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144550 : Forces 13 101 11 [1,10,4,0,8,6,5,0,3,0,7,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step144551 : Forces 13 101 11 [1,0,4,10,8,6,5,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step144552 : Forces 13 101 11 [1,0,4,0,8,6,5,10,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step144553 : Forces 13 101 11 [1,0,4,0,8,6,5,0,3,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step83576 : Forces 13 101 10 [1,0,4,0,8,6,5,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144550⟩, True.intro⟩, step144551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144552⟩, True.intro⟩, step144553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40163 : Forces 13 101 9 [1,0,4,0,8,6,5,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83576
  decide +kernel

theorem step40164 : Forces 13 101 9 [1,0,4,0,0,6,5,8,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step40165 : Forces 13 101 9 [1,0,4,0,0,6,5,0,3,8,7,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step18117 : Forces 13 101 8 [1,0,4,0,0,6,5,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40161⟩, True.intro⟩, step40162⟩, step40163⟩, True.intro⟩, True.intro⟩, step40164⟩, True.intro⟩, step40165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8345 : Forces 13 101 7 [1,0,4,0,0,6,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18112⟩, True.intro⟩, step18113⟩, step18114⟩, True.intro⟩, True.intro⟩, step18115⟩, True.intro⟩, step18116⟩, step18117⟩, True.intro⟩
  decide +kernel

theorem step8346 : Forces 13 101 7 [1,0,4,0,0,0,5,6,3,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step8347 : Forces 13 101 7 [1,0,4,0,0,0,5,0,3,6,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step18118 : Forces 13 101 8 [1,0,4,0,0,0,5,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step18119 : Forces 13 101 8 [1,7,4,0,0,0,5,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18120 : Forces 13 101 8 [1,0,4,7,0,0,5,0,3,0,6,2] [] Required := by
  refine priced 10003 [(97,p 0x32629264c41c9a239481ca3162882),(111,p 0x32629254941c9a239481ca3162882),(209,p 0x32629254941c99e39481ca3162882),(416,p 0x32629254941c99e314814a3122082),(209,p 0x3262924c941c89e314814a3122082),(486,p 0x325a924c941c896294814a3122082)] ?_
  decide +kernel

theorem step83577 : Forces 13 101 10 [1,0,4,0,7,0,5,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step222970 : Forces 13 101 12 [1,9,4,0,7,0,5,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222971 : Forces 13 101 12 [1,9,4,11,7,0,5,0,3,0,6,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step316522 : Forces 13 101 13 [1,9,4,0,7,11,5,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316523 : Forces 13 101 13 [1,9,4,12,7,11,5,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step450957 : Forces 13 101 20 [1,9,4,0,7,11,5,12,3,0,6,2] [19] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450958 : Forces 13 101 20 [1,9,4,19,7,11,5,12,3,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step450959 : Forces 13 101 20 [1,9,4,0,7,11,5,12,3,19,6,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step450767 : Forces 13 101 19 [1,9,4,0,7,11,5,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step450957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450157 : Forces 13 101 18 [1,9,4,0,7,11,5,12,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step450767
  decide +kernel

theorem step447950 : Forces 13 101 17 [1,9,4,0,7,11,5,12,3,0,6,2] [] Required := by
  refine advance 6 8 ?_ step450157
  decide +kernel

theorem step440666 : Forces 13 101 16 [1,9,4,0,7,11,5,12,3,0,6,2] [] Required := by
  refine advance 5 7 ?_ step447950
  decide +kernel

theorem step423303 : Forces 13 101 15 [1,9,4,0,7,11,5,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440666
  decide +kernel

theorem step386113 : Forces 13 101 14 [1,9,4,0,7,11,5,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423303
  decide +kernel

theorem step316524 : Forces 13 101 13 [1,9,4,0,7,11,5,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step386113
  decide +kernel

theorem step316525 : Forces 13 101 13 [1,9,4,0,7,11,5,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step222972 : Forces 13 101 12 [1,9,4,0,7,11,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316524⟩, True.intro⟩, step316525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222973 : Forces 13 101 12 [1,9,4,0,7,0,5,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222974 : Forces 13 101 12 [1,9,4,0,7,0,5,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144554 : Forces 13 101 11 [1,9,4,0,7,0,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222971⟩, True.intro⟩, step222972⟩, True.intro⟩, step222973⟩, True.intro⟩, step222974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83578 : Forces 13 101 10 [1,9,4,0,7,0,5,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144554
  decide +kernel

theorem step83579 : Forces 13 101 10 [1,0,4,9,7,0,5,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x19314932620e4c931439881cc3162882),(833,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step144555 : Forces 13 101 11 [1,0,4,0,7,9,5,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144556 : Forces 13 101 11 [1,10,4,0,7,9,5,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144557 : Forces 13 101 11 [1,0,4,10,7,9,5,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step144558 : Forces 13 101 11 [1,0,4,0,7,9,5,10,3,0,6,2] [] Required := by
  refine priced 10001 [(46,p 0xc98a48c520628e314618a29320831a3082),(91,p 0x326292314814a39320831a3082),(46,p 0x326292314814a39120831a3082),(867,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step144559 : Forces 13 101 11 [1,0,4,0,7,9,5,0,3,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step83580 : Forces 13 101 10 [1,0,4,0,7,9,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144556⟩, True.intro⟩, step144557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144558⟩, True.intro⟩, step144559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83581 : Forces 13 101 10 [1,0,4,0,7,0,5,9,3,0,6,2] [] Required := by
  refine priced 10001 [(185,p 0x19314918a40c51ca92628f1c83162882),(185,p 0x19314918a40c51ca92628f1883162882),(186,p 0x19314918a40a51c992628f1883162882),(370,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step83582 : Forces 13 101 10 [1,0,4,0,7,0,5,0,3,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40166 : Forces 13 101 9 [1,0,4,0,7,0,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83578⟩, True.intro⟩, step83579⟩, True.intro⟩, step83580⟩, True.intro⟩, step83581⟩, True.intro⟩, step83582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18121 : Forces 13 101 8 [1,0,4,0,7,0,5,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40166
  decide +kernel

theorem step83583 : Forces 13 101 10 [1,0,4,0,0,7,5,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step222975 : Forces 13 101 12 [1,9,4,0,0,7,5,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step222976 : Forces 13 101 12 [1,9,4,11,0,7,5,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step440667 : Forces 13 101 16 [1,9,4,0,11,7,5,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440668 : Forces 13 101 16 [1,9,4,15,11,7,5,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step440669 : Forces 13 101 16 [1,9,4,0,11,7,5,15,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step440670 : Forces 13 101 16 [1,9,4,0,11,7,5,0,3,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step423304 : Forces 13 101 15 [1,9,4,0,11,7,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440669⟩, True.intro⟩, step440670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386114 : Forces 13 101 14 [1,9,4,0,11,7,5,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423304
  decide +kernel

theorem step316526 : Forces 13 101 13 [1,9,4,0,11,7,5,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step386114
  decide +kernel

theorem step222977 : Forces 13 101 12 [1,9,4,0,11,7,5,0,3,0,6,2] [] Required := by
  refine advance 5 7 ?_ step316526
  decide +kernel

theorem step222978 : Forces 13 101 12 [1,9,4,0,0,7,5,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222979 : Forces 13 101 12 [1,9,4,0,0,7,5,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144560 : Forces 13 101 11 [1,9,4,0,0,7,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222976⟩, step222977⟩, True.intro⟩, True.intro⟩, step222978⟩, True.intro⟩, step222979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83584 : Forces 13 101 10 [1,9,4,0,0,7,5,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144560
  decide +kernel

theorem step83585 : Forces 13 101 10 [1,0,4,9,0,7,5,0,3,0,6,2] [] Required := by
  refine priced 10000 [(161,p 0x19314932520e25062639481ca3162882),(162,p 0x1931492a4a0e25061e314814a3122082),(483,p 0x193149264a0e25061e314814a3122082),(323,p 0xc98a493250710830f18a4122082),(484,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step144561 : Forces 13 101 11 [1,0,4,0,9,7,5,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step386115 : Forces 13 101 14 [1,10,4,0,9,7,5,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386116 : Forces 13 101 14 [1,10,4,13,9,7,5,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386117 : Forces 13 101 14 [1,10,4,0,9,7,5,13,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386118 : Forces 13 101 14 [1,10,4,0,9,7,5,0,3,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step316527 : Forces 13 101 13 [1,10,4,0,9,7,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step386115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386117⟩, True.intro⟩, step386118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222980 : Forces 13 101 12 [1,10,4,0,9,7,5,0,3,0,6,2] [] Required := by
  refine advance 5 7 ?_ step316527
  decide +kernel

theorem step144562 : Forces 13 101 11 [1,10,4,0,9,7,5,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step222980
  decide +kernel

theorem step144563 : Forces 13 101 11 [1,0,4,10,9,7,5,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144564 : Forces 13 101 11 [1,0,4,0,9,7,5,10,3,0,6,2] [] Required := by
  refine priced 10001 [(46,p 0xc98a48c520628e314618a29320831a3082),(91,p 0x326292314814a39320831a3082),(46,p 0x326292314814a39120831a3082),(867,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step144565 : Forces 13 101 11 [1,0,4,0,9,7,5,0,3,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step83586 : Forces 13 101 10 [1,0,4,0,9,7,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144562⟩, True.intro⟩, step144563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144564⟩, True.intro⟩, step144565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83587 : Forces 13 101 10 [1,0,4,0,0,7,5,9,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step83588 : Forces 13 101 10 [1,0,4,0,0,7,5,0,3,9,6,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step40167 : Forces 13 101 9 [1,0,4,0,0,7,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83584⟩, True.intro⟩, step83585⟩, step83586⟩, True.intro⟩, True.intro⟩, step83587⟩, True.intro⟩, step83588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18122 : Forces 13 101 8 [1,0,4,0,0,7,5,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40167
  decide +kernel

theorem step18123 : Forces 13 101 8 [1,0,4,0,0,0,5,7,3,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41344d1883162882),(555,p 0x19314918a41344d1483122082),(556,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step18124 : Forces 13 101 8 [1,0,4,0,0,0,5,0,3,7,6,2] [] Required := by
  refine priced 10002 [(455,p 0xa9283913cf1483122082),(454,p 0xa9283913cd14830e1882),(455,p 0x992838f34b10830e1882),(909,p 0x26420e3cd14840e1882)] ?_
  decide +kernel

theorem step8348 : Forces 13 101 7 [1,0,4,0,0,0,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18119⟩, True.intro⟩, step18120⟩, step18121⟩, step18122⟩, True.intro⟩, step18123⟩, True.intro⟩, step18124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3195 : Forces 13 101 6 [1,0,4,0,0,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8342⟩, True.intro⟩, step8343⟩, step8344⟩, step8345⟩, True.intro⟩, step8346⟩, True.intro⟩, step8347⟩, step8348⟩, True.intro⟩
  decide +kernel

theorem step3196 : Forces 13 101 6 [1,0,4,0,0,0,0,5,3,0,0,2] [] Required := by
  refine priced 10004 [(902,p 0x1964c524629055344d1883162882),(82,p 0x1964c52462904d344b1483122082),(82,p 0xcae52924d134910830e1882),(164,p 0x62d644f2c910830e1882),(163,p 0x62d63cd14a50e1882),(164,p 0x18b58f18c60e1882)] ?_
  decide +kernel

theorem step3197 : Forces 13 101 6 [1,0,4,0,0,0,0,0,3,5,0,2] [] Required := by
  refine priced 10003 [(179,p 0x19316a18b49955544f18831a3082),(178,p 0x19316a18b4955533cd1883162882),(536,p 0x19316a18b4954d13cb1483122082),(536,p 0x19316a18b4954cf3cb14830e1882),(178,p 0xc98b5133cf34910830e1882),(179,p 0x62d644f3cd10840e1882)] ?_
  decide +kernel

theorem step8349 : Forces 13 101 7 [1,0,4,0,0,0,0,0,3,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step8350 : Forces 13 101 7 [1,6,4,0,0,0,0,0,3,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step8351 : Forces 13 101 7 [1,0,4,6,0,0,0,0,3,0,5,2] [] Required := by
  refine priced 10004 [(94,p 0x64c524ca699e394818a3162882),(437,p 0x64c524aa699e394818a3162882),(94,p 0x64c524aa699a314818a3162882),(688,p 0x64c524aa699a314814a3122082),(125,p 0x64b5249a679a294814a3122082),(62,p 0x4cf18c60a1082),(500,p 0x39ce)] ?_
  decide +kernel

end Pure13L101
