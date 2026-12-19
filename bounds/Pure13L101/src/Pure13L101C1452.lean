import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8441 : Forces 13 101 7 [1,0,5,0,0,0,4,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step40466 : Forces 13 101 9 [1,6,5,0,0,0,4,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step40467 : Forces 13 101 9 [1,6,5,8,0,0,4,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step84002 : Forces 13 101 10 [1,6,5,0,8,0,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step84003 : Forces 13 101 10 [1,6,5,9,8,0,4,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step84004 : Forces 13 101 10 [1,6,5,0,8,9,4,0,3,0,0,2] [] Required := by
  refine priced 9998 [(882,p 0x32c98a495290712830941478c41852082902),(294,p 0xcaa52924c841c2108),(295,p 0x1954a5244210),(1764,p 0x325294)] ?_
  decide +kernel

theorem step84005 : Forces 13 101 10 [1,6,5,0,8,0,4,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step84006 : Forces 13 101 10 [1,6,5,0,8,0,4,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84007 : Forces 13 101 10 [1,6,5,0,8,0,4,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40468 : Forces 13 101 9 [1,6,5,0,8,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step84002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84003⟩, True.intro⟩, step84004⟩, True.intro⟩, step84005⟩, True.intro⟩, step84006⟩, step84007⟩, True.intro⟩
  decide +kernel

theorem step40469 : Forces 13 101 9 [1,6,5,0,0,8,4,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step40470 : Forces 13 101 9 [1,6,5,0,0,0,4,8,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step40471 : Forces 13 101 9 [1,6,5,0,0,0,4,0,3,8,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step84008 : Forces 13 101 10 [1,6,5,0,0,0,4,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step84009 : Forces 13 101 10 [1,6,5,9,0,0,4,0,3,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x1931492a4a0e4cf1ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x2e52924c941c7962948)] ?_
  decide +kernel

theorem step386434 : Forces 13 101 14 [1,6,5,0,9,0,4,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step386435 : Forces 13 101 14 [1,6,5,13,9,0,4,0,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step423446 : Forces 13 101 15 [1,6,5,0,9,13,4,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423447 : Forces 13 101 15 [1,6,5,14,9,13,4,0,3,0,8,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step423448 : Forces 13 101 15 [1,6,5,0,9,13,4,14,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step423449 : Forces 13 101 15 [1,6,5,0,9,13,4,0,3,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step386436 : Forces 13 101 14 [1,6,5,0,9,13,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423448⟩, True.intro⟩, step423449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423450 : Forces 13 101 15 [1,6,5,0,9,0,4,13,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step423451 : Forces 13 101 15 [1,6,5,14,9,0,4,13,3,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x326292294826398a),(1,p 0xa528398c)] ?_
  decide +kernel

theorem step440750 : Forces 13 101 16 [1,6,5,0,9,14,4,13,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440751 : Forces 13 101 16 [1,6,5,15,9,14,4,13,3,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step440752 : Forces 13 101 16 [1,6,5,0,9,14,4,13,3,15,8,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step423452 : Forces 13 101 15 [1,6,5,0,9,14,4,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step440750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423453 : Forces 13 101 15 [1,6,5,0,9,0,4,13,3,14,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step386437 : Forces 13 101 14 [1,6,5,0,9,0,4,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step423450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423451⟩, True.intro⟩, step423452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386438 : Forces 13 101 14 [1,6,5,0,9,0,4,0,3,13,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e3c731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step316982 : Forces 13 101 13 [1,6,5,0,9,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386435⟩, True.intro⟩, step386436⟩, True.intro⟩, step386437⟩, True.intro⟩, step386438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223506 : Forces 13 101 12 [1,6,5,0,9,0,4,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step316982
  decide +kernel

theorem step144959 : Forces 13 101 11 [1,6,5,0,9,0,4,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step223506
  decide +kernel

theorem step84010 : Forces 13 101 10 [1,6,5,0,9,0,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144959
  decide +kernel

theorem step84011 : Forces 13 101 10 [1,6,5,0,0,9,4,0,3,0,8,2] [] Required := by
  refine priced 10001 [(526,p 0x1931492a4a0e25061e68a41842082102),(527,p 0x193149264a0e25061e68a41842082102),(526,p 0x193149264a0e25061e58841842082102),(1579,p 0x294a)] ?_
  decide +kernel

theorem step84012 : Forces 13 101 10 [1,6,5,0,0,0,4,9,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step84013 : Forces 13 101 10 [1,6,5,0,0,0,4,0,3,9,8,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step40472 : Forces 13 101 9 [1,6,5,0,0,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step84008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84009⟩, step84010⟩, step84011⟩, True.intro⟩, step84012⟩, True.intro⟩, step84013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18266 : Forces 13 101 8 [1,6,5,0,0,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40467⟩, step40468⟩, step40469⟩, True.intro⟩, step40470⟩, True.intro⟩, step40471⟩, step40472⟩, True.intro⟩
  decide +kernel

theorem step8442 : Forces 13 101 7 [1,6,5,0,0,0,4,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18266
  decide +kernel

theorem step8443 : Forces 13 101 7 [1,0,5,6,0,0,4,0,3,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step18267 : Forces 13 101 8 [1,0,5,0,6,0,4,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step84014 : Forces 13 101 10 [1,7,5,0,6,0,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step84015 : Forces 13 101 10 [1,7,5,9,6,0,4,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step84016 : Forces 13 101 10 [1,7,5,0,6,9,4,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step84017 : Forces 13 101 10 [1,7,5,0,6,0,4,9,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step84018 : Forces 13 101 10 [1,7,5,0,6,0,4,0,3,9,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step144960 : Forces 13 101 11 [1,7,5,0,6,0,4,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144961 : Forces 13 101 11 [1,7,5,10,6,0,4,0,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step440753 : Forces 13 101 16 [1,7,5,0,6,10,4,0,3,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440754 : Forces 13 101 16 [1,7,5,15,6,10,4,0,3,0,9,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step440755 : Forces 13 101 16 [1,7,5,0,6,10,4,15,3,0,9,2] [] Required := by
  refine priced 16 [(1,p 0x19314914a40a51c78c41862082902),(4,p 0x54a5242108)] ?_
  decide +kernel

theorem step450177 : Forces 13 101 18 [1,7,5,0,6,10,4,0,3,15,9,2] [17] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step450178 : Forces 13 101 18 [1,7,5,17,6,10,4,0,3,15,9,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step450179 : Forces 13 101 18 [1,7,5,0,6,10,4,17,3,15,9,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step447985 : Forces 13 101 17 [1,7,5,0,6,10,4,0,3,15,9,2] [] Required := by
  refine splitGap ?_ step450177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440756 : Forces 13 101 16 [1,7,5,0,6,10,4,0,3,15,9,2] [] Required := by
  refine advance 4 6 ?_ step447985
  decide +kernel

theorem step423454 : Forces 13 101 15 [1,7,5,0,6,10,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step440753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440755⟩, True.intro⟩, step440756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386439 : Forces 13 101 14 [1,7,5,0,6,10,4,0,3,0,9,2] [] Required := by
  refine advance 5 7 ?_ step423454
  decide +kernel

theorem step316983 : Forces 13 101 13 [1,7,5,0,6,10,4,0,3,0,9,2] [] Required := by
  refine advance 0 3 ?_ step386439
  decide +kernel

theorem step223507 : Forces 13 101 12 [1,7,5,0,6,10,4,0,3,0,9,2] [] Required := by
  refine advance 1 3 ?_ step316983
  decide +kernel

theorem step144962 : Forces 13 101 11 [1,7,5,0,6,10,4,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step223507
  decide +kernel

theorem step144963 : Forces 13 101 11 [1,7,5,0,6,0,4,10,3,0,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144964 : Forces 13 101 11 [1,7,5,0,6,0,4,0,3,10,9,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step84019 : Forces 13 101 10 [1,7,5,0,6,0,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144961⟩, True.intro⟩, step144962⟩, True.intro⟩, step144963⟩, True.intro⟩, step144964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40473 : Forces 13 101 9 [1,7,5,0,6,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step84014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84015⟩, True.intro⟩, step84016⟩, True.intro⟩, step84017⟩, True.intro⟩, step84018⟩, step84019⟩, True.intro⟩
  decide +kernel

theorem step18268 : Forces 13 101 8 [1,7,5,0,6,0,4,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step40473
  decide +kernel

theorem step18269 : Forces 13 101 8 [1,0,5,7,6,0,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step18270 : Forces 13 101 8 [1,0,5,0,6,7,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18271 : Forces 13 101 8 [1,0,5,0,6,0,4,7,3,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step18272 : Forces 13 101 8 [1,0,5,0,6,0,4,0,3,7,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step40474 : Forces 13 101 9 [1,0,5,0,6,0,4,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step40475 : Forces 13 101 9 [1,8,5,0,6,0,4,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40476 : Forces 13 101 9 [1,0,5,8,6,0,4,0,3,0,7,2] [] Required := by
  refine priced 10001 [(145,p 0x19314932520e4c9314398818c3162882),(580,p 0x19314932520e4c8314398818c3162882),(145,p 0xc98a49525071e398a1cc4162882),(289,p 0xc98a49325071e398a1cc40e1882)] ?_
  decide +kernel

theorem step40477 : Forces 13 101 9 [1,0,5,0,6,8,4,0,3,0,7,2] [] Required := by
  refine priced 10002 [(333,p 0x19314932520e250612828f1c83162882),(334,p 0x1931492a520e250612828f1c83162882),(666,p 0x64c524992838b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step40478 : Forces 13 101 9 [1,0,5,0,6,0,4,8,3,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c992628d1883162882),(2,p 0xc98a48c520990628d1883162882),(1,p 0xd18c50e1882)] ?_
  decide +kernel

theorem step40479 : Forces 13 101 9 [1,0,5,0,6,0,4,0,3,8,7,2] [] Required := by
  refine priced 10002 [(179,p 0x64a41c78e628d1883162882),(357,p 0x54941c78e628d18830e1882),(893,p 0x54941c78e628b14830e1882),(357,p 0x4c841c78e628b14830e1882),(178,p 0x1321071e318a14840e1882),(357,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step18273 : Forces 13 101 8 [1,0,5,0,6,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40475⟩, True.intro⟩, step40476⟩, True.intro⟩, step40477⟩, True.intro⟩, step40478⟩, True.intro⟩, step40479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8444 : Forces 13 101 7 [1,0,5,0,6,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18268⟩, True.intro⟩, step18269⟩, True.intro⟩, step18270⟩, True.intro⟩, step18271⟩, True.intro⟩, step18272⟩, step18273⟩, True.intro⟩
  decide +kernel

theorem step18274 : Forces 13 101 8 [1,0,5,0,0,6,4,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step18275 : Forces 13 101 8 [1,7,5,0,0,6,4,0,3,0,0,2] [] Required := by
  refine priced 10002 [(278,p 0x659314932620e29062678e41872083902),(347,p 0x6593149264a0e25061e68a41842082102),(625,p 0x6593149264a0e25061e58841842082102),(556,p 0x64a528294a),(138,p 0xc5ac294a)] ?_
  decide +kernel

theorem step18276 : Forces 13 101 8 [1,0,5,7,0,6,4,0,3,0,0,2] [] Required := by
  refine priced 10002 [(566,p 0x65931492a4a0e25061e39481ca3122082),(94,p 0x32c98a493250712830f18a4122082),(868,p 0x32c98a493250710830f18a4122082),(95,p 0xcaa52924c941c420c14a5122082),(37,p 0x6552949264a0e21060a1082),(95,p 0x316b264a0e21060a1082)] ?_
  decide +kernel

theorem step18277 : Forces 13 101 8 [1,0,5,0,7,6,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18278 : Forces 13 101 8 [1,0,5,0,0,6,4,7,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 10 ?_
  decide +kernel

theorem step18279 : Forces 13 101 8 [1,0,5,0,0,6,4,0,3,7,0,2] [] Required := by
  refine collision 5 7 8 10 10 ?_
  decide +kernel

theorem step40480 : Forces 13 101 9 [1,0,5,0,0,6,4,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step40481 : Forces 13 101 9 [1,8,5,0,0,6,4,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40482 : Forces 13 101 9 [1,0,5,8,0,6,4,0,3,0,7,2] [] Required := by
  refine priced 10002 [(714,p 0x1931492e4a0e25061e394818a3122082),(715,p 0xc98a493250712830f1ca4122082)] ?_
  decide +kernel

theorem step40483 : Forces 13 101 9 [1,0,5,0,8,6,4,0,3,0,7,2] [] Required := by
  refine priced 10002 [(333,p 0x19314932520e250612828f1c83162882),(334,p 0x1931492a520e250612828f1c83162882),(666,p 0x64c524992838b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step40484 : Forces 13 101 9 [1,0,5,0,0,6,4,8,3,0,7,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c5a8c4d120831a3082),(909,p 0x629434910830e1882),(227,p 0x62942c910830e1882),(227,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step40485 : Forces 13 101 9 [1,0,5,0,0,6,4,0,3,8,7,2] [] Required := by
  refine priced 10001 [(417,p 0x54941c4a0c3cf1083122082),(625,p 0x4c941c420c3cd1083122082),(416,p 0x4c941c420c3cd10830e1882),(209,p 0x26420e3cd10830e1882),(208,p 0x990838d14840e1882),(208,p 0x990838d14840a1082)] ?_
  decide +kernel

theorem step18280 : Forces 13 101 8 [1,0,5,0,0,6,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40481⟩, True.intro⟩, step40482⟩, step40483⟩, True.intro⟩, True.intro⟩, step40484⟩, True.intro⟩, step40485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8445 : Forces 13 101 7 [1,0,5,0,0,6,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18275⟩, True.intro⟩, step18276⟩, step18277⟩, True.intro⟩, True.intro⟩, step18278⟩, True.intro⟩, step18279⟩, step18280⟩, True.intro⟩
  decide +kernel

theorem step8446 : Forces 13 101 7 [1,0,5,0,0,0,4,6,3,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step8447 : Forces 13 101 7 [1,0,5,0,0,0,4,0,3,6,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step18281 : Forces 13 101 8 [1,0,5,0,0,0,4,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step18282 : Forces 13 101 8 [1,7,5,0,0,0,4,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18283 : Forces 13 101 8 [1,0,5,7,0,0,4,0,3,0,6,2] [] Required := by
  refine priced 10003 [(97,p 0x32629264c41c9a239481ca3162882),(111,p 0x32629254941c9a239481ca3162882),(209,p 0x32629254941c99e39481ca3162882),(416,p 0x32629254941c99e314814a3122082),(209,p 0x3262924c941c89e314814a3122082),(486,p 0x325a924c941c896294814a3122082)] ?_
  decide +kernel

theorem step84020 : Forces 13 101 10 [1,0,5,0,7,0,4,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223508 : Forces 13 101 12 [1,9,5,0,7,0,4,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223509 : Forces 13 101 12 [1,9,5,11,7,0,4,0,3,0,6,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492a520e4c73143988),(666,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step223510 : Forces 13 101 12 [1,9,5,0,7,11,4,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step223511 : Forces 13 101 12 [1,9,5,0,7,0,4,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223512 : Forces 13 101 12 [1,9,5,0,7,0,4,0,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144965 : Forces 13 101 11 [1,9,5,0,7,0,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step223508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223509⟩, True.intro⟩, step223510⟩, True.intro⟩, step223511⟩, True.intro⟩, step223512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84021 : Forces 13 101 10 [1,9,5,0,7,0,4,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144965
  decide +kernel

theorem step84022 : Forces 13 101 10 [1,0,5,9,7,0,4,0,3,0,6,2] [] Required := by
  refine priced 10000 [(128,p 0x193149324a0e4c931439881cc3162882),(513,p 0xc98a499250726418a1cc4162882),(128,p 0xc98a495250726418a1cc4162882),(128,p 0xc98a495250722398a18c4162882),(129,p 0xc98a49525071e398a18c4162882),(128,p 0xc98a49325071e398a18c4162882),(128,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step144966 : Forces 13 101 11 [1,0,5,0,7,9,4,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144967 : Forces 13 101 11 [1,10,5,0,7,9,4,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step144968 : Forces 13 101 11 [1,0,5,10,7,9,4,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144969 : Forces 13 101 11 [1,0,5,0,7,9,4,10,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144970 : Forces 13 101 11 [1,0,5,0,7,9,4,0,3,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step84023 : Forces 13 101 10 [1,0,5,0,7,9,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144967⟩, True.intro⟩, step144968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144969⟩, True.intro⟩, step144970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84024 : Forces 13 101 10 [1,0,5,0,7,0,4,9,3,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84025 : Forces 13 101 10 [1,0,5,0,7,0,4,0,3,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40486 : Forces 13 101 9 [1,0,5,0,7,0,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step84020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84021⟩, True.intro⟩, step84022⟩, True.intro⟩, step84023⟩, True.intro⟩, step84024⟩, True.intro⟩, step84025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18284 : Forces 13 101 8 [1,0,5,0,7,0,4,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40486
  decide +kernel

theorem step84026 : Forces 13 101 10 [1,0,5,0,0,7,4,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step84027 : Forces 13 101 10 [1,9,5,0,0,7,4,0,3,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e68a41842082102),(834,p 0x193149264a0e25061e58841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step84028 : Forces 13 101 10 [1,0,5,9,0,7,4,0,3,0,6,2] [] Required := by
  refine priced 10000 [(161,p 0x19314932520e25062639481ca3162882),(162,p 0x1931492a4a0e25061e314814a3122082),(483,p 0x193149264a0e25061e314814a3122082),(323,p 0xc98a493250710830f18a4122082),(484,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step144971 : Forces 13 101 11 [1,0,5,0,9,7,4,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144972 : Forces 13 101 11 [1,10,5,0,9,7,4,0,3,0,6,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step144973 : Forces 13 101 11 [1,0,5,10,9,7,4,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144974 : Forces 13 101 11 [1,0,5,0,9,7,4,10,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step144975 : Forces 13 101 11 [1,0,5,0,9,7,4,0,3,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step84029 : Forces 13 101 10 [1,0,5,0,9,7,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144972⟩, True.intro⟩, step144973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144974⟩, True.intro⟩, step144975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84030 : Forces 13 101 10 [1,0,5,0,0,7,4,9,3,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step84031 : Forces 13 101 10 [1,0,5,0,0,7,4,0,3,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step40487 : Forces 13 101 9 [1,0,5,0,0,7,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step84026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84027⟩, True.intro⟩, step84028⟩, step84029⟩, True.intro⟩, True.intro⟩, step84030⟩, True.intro⟩, step84031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18285 : Forces 13 101 8 [1,0,5,0,0,7,4,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40487
  decide +kernel

theorem step18286 : Forces 13 101 8 [1,0,5,0,0,0,4,7,3,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41344d1883162882),(555,p 0x19314918a41344d1483122082),(556,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step18287 : Forces 13 101 8 [1,0,5,0,0,0,4,0,3,7,6,2] [] Required := by
  refine priced 10002 [(455,p 0xa9283913cf1483122082),(454,p 0xa9283913cd14830e1882),(455,p 0x992838f34b10830e1882),(909,p 0x26420e3cd14840e1882)] ?_
  decide +kernel

theorem step8448 : Forces 13 101 7 [1,0,5,0,0,0,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18282⟩, True.intro⟩, step18283⟩, step18284⟩, step18285⟩, True.intro⟩, step18286⟩, True.intro⟩, step18287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3228 : Forces 13 101 6 [1,0,5,0,0,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8442⟩, True.intro⟩, step8443⟩, step8444⟩, step8445⟩, True.intro⟩, step8446⟩, True.intro⟩, step8447⟩, step8448⟩, True.intro⟩
  decide +kernel

theorem step8449 : Forces 13 101 7 [1,0,0,5,0,0,4,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c9283934472905962882),(1,p 0x1964c52499283913c62904922082),(1,p 0x64c528990838f34529038e1882)] ?_
  decide +kernel

theorem step8450 : Forces 13 101 7 [1,6,0,5,0,0,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2629254a41c99e39482c518828c2),(417,p 0xcb2629254a41c99e394824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step8451 : Forces 13 101 7 [1,0,6,5,0,0,4,0,3,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step8452 : Forces 13 101 7 [1,0,0,5,6,0,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8453 : Forces 13 101 7 [1,0,0,5,0,6,4,0,3,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step8454 : Forces 13 101 7 [1,0,0,5,0,0,4,6,3,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8455 : Forces 13 101 7 [1,0,0,5,0,0,4,0,3,6,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18288 : Forces 13 101 8 [1,0,0,5,0,0,4,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step18289 : Forces 13 101 8 [1,7,0,5,0,0,4,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18290 : Forces 13 101 8 [1,0,7,5,0,0,4,0,3,0,6,2] [] Required := by
  refine priced 10003 [(97,p 0x32629264c41c9a239481ca3162882),(111,p 0x32629254941c9a239481ca3162882),(209,p 0x32629254941c99e39481ca3162882),(416,p 0x32629254941c99e314814a3122082),(209,p 0x3262924c941c89e314814a3122082),(486,p 0x325a924c941c896294814a3122082)] ?_
  decide +kernel

theorem step18291 : Forces 13 101 8 [1,0,0,5,7,0,4,0,3,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x32629264c41c99262873107962882),(555,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step18292 : Forces 13 101 8 [1,0,0,5,0,7,4,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x32629254a41c4a0c3c72905922082),(1,p 0x3262924c941c4a0c3c72905922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step18293 : Forces 13 101 8 [1,0,0,5,0,0,4,7,3,0,6,2] [] Required := by
  refine priced 10002 [(133,p 0x326292314818a3994c92907962882),(334,p 0x326292314818a3934c72905962882),(333,p 0x326292314818a3934472905922082),(467,p 0x44529448e1882),(1200,p 0x529438a1082)] ?_
  decide +kernel

theorem step18294 : Forces 13 101 8 [1,0,0,5,0,0,4,0,3,7,6,2] [] Required := by
  refine priced 10002 [(455,p 0xa9283913c72905922082),(454,p 0xa9283913c629058e1882),(455,p 0x992838f34529048e1882),(909,p 0x990838f34529038e1882)] ?_
  decide +kernel

theorem step8456 : Forces 13 101 7 [1,0,0,5,0,0,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18289⟩, step18290⟩, True.intro⟩, step18291⟩, step18292⟩, True.intro⟩, step18293⟩, True.intro⟩, step18294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3229 : Forces 13 101 6 [1,0,0,5,0,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8450⟩, step8451⟩, True.intro⟩, step8452⟩, step8453⟩, True.intro⟩, step8454⟩, True.intro⟩, step8455⟩, step8456⟩, True.intro⟩
  decide +kernel

end Pure13L101
