import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7991 : Forces 13 101 7 [1,0,5,0,0,0,3,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step38355 : Forces 13 101 9 [1,6,5,0,0,0,3,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step38356 : Forces 13 101 9 [1,6,5,8,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step80416 : Forces 13 101 10 [1,6,5,0,8,0,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80417 : Forces 13 101 10 [1,6,5,9,8,0,3,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step80418 : Forces 13 101 10 [1,6,5,0,8,9,3,0,4,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step80419 : Forces 13 101 10 [1,6,5,0,8,0,3,9,4,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step80420 : Forces 13 101 10 [1,6,5,0,8,0,3,0,4,9,0,2] [] Required := by
  refine priced 9998 [(312,p 0x3262d431692a520e4c831478c41852082902),(938,p 0x3262d431692a520e44731458a41842082102),(156,p 0x3262d43169264a0e3c731458a41842082102),(781,p 0xc5ac398c)] ?_
  decide +kernel

theorem step80421 : Forces 13 101 10 [1,6,5,0,8,0,3,0,4,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38357 : Forces 13 101 9 [1,6,5,0,8,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80417⟩, True.intro⟩, step80418⟩, True.intro⟩, step80419⟩, True.intro⟩, step80420⟩, step80421⟩, True.intro⟩
  decide +kernel

theorem step38358 : Forces 13 101 9 [1,6,5,0,0,8,3,0,4,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step38359 : Forces 13 101 9 [1,6,5,0,0,0,3,8,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step38360 : Forces 13 101 9 [1,6,5,0,0,0,3,0,4,8,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step80422 : Forces 13 101 10 [1,6,5,0,0,0,3,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step80423 : Forces 13 101 10 [1,6,5,9,0,0,3,0,4,0,8,2] [] Required := by
  refine priced 10000 [(513,p 0x193149264a0e4cf1ca40a51852882942),(769,p 0x64c52499283913c52902946),(769,p 0x2e52924c941c7962948),(513,p 0x318c)] ?_
  decide +kernel

theorem step383044 : Forces 13 101 14 [1,6,5,0,9,0,3,0,4,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step383045 : Forces 13 101 14 [1,6,5,13,9,0,3,0,4,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step421531 : Forces 13 101 15 [1,6,5,0,9,13,3,0,4,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421532 : Forces 13 101 15 [1,6,5,14,9,13,3,0,4,0,8,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step439940 : Forces 13 101 16 [1,6,5,0,9,13,3,14,4,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450950 : Forces 13 101 20 [1,6,5,15,9,13,3,14,4,0,8,2] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450951 : Forces 13 101 20 [1,6,5,15,9,13,3,14,4,19,8,2] [] Required := by
  refine collision 2 5 9 12 29 ?_
  decide +kernel

theorem step450732 : Forces 13 101 19 [1,6,5,15,9,13,3,14,4,0,8,2] [] Required := by
  refine splitGap ?_ step450950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450055 : Forces 13 101 18 [1,6,5,15,9,13,3,14,4,0,8,2] [] Required := by
  refine advance 7 9 ?_ step450732
  decide +kernel

theorem step447474 : Forces 13 101 17 [1,6,5,15,9,13,3,14,4,0,8,2] [] Required := by
  refine advance 6 8 ?_ step450055
  decide +kernel

theorem step439941 : Forces 13 101 16 [1,6,5,15,9,13,3,14,4,0,8,2] [] Required := by
  refine advance 5 7 ?_ step447474
  decide +kernel

theorem step439942 : Forces 13 101 16 [1,6,5,0,9,13,3,14,4,15,8,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step421533 : Forces 13 101 15 [1,6,5,0,9,13,3,14,4,0,8,2] [] Required := by
  refine splitGap ?_ step439940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421534 : Forces 13 101 15 [1,6,5,0,9,13,3,0,4,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step383046 : Forces 13 101 14 [1,6,5,0,9,13,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step421531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421533⟩, True.intro⟩, step421534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421535 : Forces 13 101 15 [1,6,5,0,9,0,3,13,4,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step421536 : Forces 13 101 15 [1,6,5,14,9,0,3,13,4,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x326292294826398a),(1,p 0xa528398c)] ?_
  decide +kernel

theorem step421537 : Forces 13 101 15 [1,6,5,0,9,14,3,13,4,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step421538 : Forces 13 101 15 [1,6,5,0,9,0,3,13,4,14,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step383047 : Forces 13 101 14 [1,6,5,0,9,0,3,13,4,0,8,2] [] Required := by
  refine splitGap ?_ step421535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421536⟩, True.intro⟩, step421537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383048 : Forces 13 101 14 [1,6,5,0,9,0,3,0,4,13,8,2] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step311939 : Forces 13 101 13 [1,6,5,0,9,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step383044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383045⟩, True.intro⟩, step383046⟩, True.intro⟩, step383047⟩, True.intro⟩, step383048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218782 : Forces 13 101 12 [1,6,5,0,9,0,3,0,4,0,8,2] [] Required := by
  refine advance 0 3 ?_ step311939
  decide +kernel

theorem step141107 : Forces 13 101 11 [1,6,5,0,9,0,3,0,4,0,8,2] [] Required := by
  refine advance 1 3 ?_ step218782
  decide +kernel

theorem step80424 : Forces 13 101 10 [1,6,5,0,9,0,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141107
  decide +kernel

theorem step80425 : Forces 13 101 10 [1,6,5,0,0,9,3,0,4,0,8,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step80426 : Forces 13 101 10 [1,6,5,0,0,0,3,9,4,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step80427 : Forces 13 101 10 [1,6,5,0,0,0,3,0,4,9,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x4c941c89e58a41842082102),(1428,p 0x44841c7962108)] ?_
  decide +kernel

theorem step38361 : Forces 13 101 9 [1,6,5,0,0,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step80422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80423⟩, step80424⟩, step80425⟩, True.intro⟩, step80426⟩, True.intro⟩, step80427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17205 : Forces 13 101 8 [1,6,5,0,0,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step38355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38356⟩, step38357⟩, step38358⟩, True.intro⟩, step38359⟩, True.intro⟩, step38360⟩, step38361⟩, True.intro⟩
  decide +kernel

theorem step7992 : Forces 13 101 7 [1,6,5,0,0,0,3,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17205
  decide +kernel

theorem step7993 : Forces 13 101 7 [1,0,5,6,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step17206 : Forces 13 101 8 [1,0,5,0,6,0,3,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step80428 : Forces 13 101 10 [1,7,5,0,6,0,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80429 : Forces 13 101 10 [1,7,5,9,6,0,3,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step80430 : Forces 13 101 10 [1,7,5,0,6,9,3,0,4,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80431 : Forces 13 101 10 [1,7,5,0,6,0,3,9,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step80432 : Forces 13 101 10 [1,7,5,0,6,0,3,0,4,9,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step141108 : Forces 13 101 11 [1,7,5,0,6,0,3,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step141109 : Forces 13 101 11 [1,7,5,10,6,0,3,0,4,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step141110 : Forces 13 101 11 [1,7,5,0,6,10,3,0,4,0,9,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step141111 : Forces 13 101 11 [1,7,5,0,6,0,3,10,4,0,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step141112 : Forces 13 101 11 [1,7,5,0,6,0,3,0,4,10,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a520e3c731458a41842082102),(1666,p 0x398c)] ?_
  decide +kernel

theorem step80433 : Forces 13 101 10 [1,7,5,0,6,0,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step141108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141109⟩, True.intro⟩, step141110⟩, True.intro⟩, step141111⟩, True.intro⟩, step141112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38362 : Forces 13 101 9 [1,7,5,0,6,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80429⟩, True.intro⟩, step80430⟩, True.intro⟩, step80431⟩, True.intro⟩, step80432⟩, step80433⟩, True.intro⟩
  decide +kernel

theorem step17207 : Forces 13 101 8 [1,7,5,0,6,0,3,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step38362
  decide +kernel

theorem step17208 : Forces 13 101 8 [1,0,5,7,6,0,3,0,4,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step17209 : Forces 13 101 8 [1,0,5,0,6,7,3,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17210 : Forces 13 101 8 [1,0,5,0,6,0,3,7,4,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step17211 : Forces 13 101 8 [1,0,5,0,6,0,3,0,4,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38363 : Forces 13 101 9 [1,0,5,0,6,0,3,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step38364 : Forces 13 101 9 [1,8,5,0,6,0,3,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38365 : Forces 13 101 9 [1,0,5,8,6,0,3,0,4,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314932620e44831441881cc3162882),(2,p 0xc98a493250722398a1cc4162882),(1,p 0x64a524992838f1cc5162882)] ?_
  decide +kernel

theorem step38366 : Forces 13 101 9 [1,0,5,0,6,8,3,0,4,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492e520e250612828f1c83162882),(666,p 0x64c524992838b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step38367 : Forces 13 101 9 [1,0,5,0,6,0,3,8,4,0,7,2] [] Required := by
  refine priced 9996 [(98,p 0x19314918a40c51cc98629320831e3882),(686,p 0x19314918a40c51c992628f1883162882),(1569,p 0xa1082)] ?_
  decide +kernel

theorem step38368 : Forces 13 101 9 [1,0,5,0,6,0,3,0,4,8,7,2] [] Required := by
  refine priced 10004 [(313,p 0x64c41c890628f1483162882),(625,p 0x4c941c78e628f14830e1882),(312,p 0x4c941c78e628b14830e1882),(625,p 0x4c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step17212 : Forces 13 101 8 [1,0,5,0,6,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step38363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38364⟩, True.intro⟩, step38365⟩, True.intro⟩, step38366⟩, True.intro⟩, step38367⟩, True.intro⟩, step38368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7994 : Forces 13 101 7 [1,0,5,0,6,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step17206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17207⟩, True.intro⟩, step17208⟩, True.intro⟩, step17209⟩, True.intro⟩, step17210⟩, True.intro⟩, step17211⟩, step17212⟩, True.intro⟩
  decide +kernel

theorem step17213 : Forces 13 101 8 [1,0,5,0,0,6,3,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step17214 : Forces 13 101 8 [1,7,5,0,0,6,3,0,4,0,0,2] [] Required := by
  refine priced 10004 [(390,p 0x65931492a520e25062678e41852082902),(129,p 0x6593149264a0e25061e68841842082102),(780,p 0x6593149264a0e25061e58841842082102),(130,p 0x6593149264a0e21061e58841842082102),(649,p 0x64a528294a)] ?_
  decide +kernel

theorem step17215 : Forces 13 101 8 [1,0,5,7,0,6,3,0,4,0,0,2] [] Required := by
  refine priced 10002 [(566,p 0x65931492a4a0e25061e39481ca3122082),(94,p 0x32c98a493250712830f18a4122082),(868,p 0x32c98a493250710830f18a4122082),(95,p 0xcaa52924c941c420c14a5122082),(37,p 0x6552949264a0e21060a1082),(95,p 0x316b264a0e21060a1082)] ?_
  decide +kernel

theorem step17216 : Forces 13 101 8 [1,0,5,0,7,6,3,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17217 : Forces 13 101 8 [1,0,5,0,0,6,3,7,4,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17218 : Forces 13 101 8 [1,0,5,0,0,6,3,0,4,7,0,2] [] Required := by
  refine priced 10003 [(278,p 0x64c5a862d264c41c620c54f1c831e3882),(833,p 0x64c5a862d24c941c420c3cd1083122082),(278,p 0x3262d4316926420e3c910830e1882)] ?_
  decide +kernel

theorem step17219 : Forces 13 101 8 [1,0,5,0,0,6,3,0,4,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7995 : Forces 13 101 7 [1,0,5,0,0,6,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step17213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17214⟩, True.intro⟩, step17215⟩, step17216⟩, True.intro⟩, True.intro⟩, step17217⟩, True.intro⟩, step17218⟩, step17219⟩, True.intro⟩
  decide +kernel

theorem step7996 : Forces 13 101 7 [1,0,5,0,0,0,3,6,4,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step7997 : Forces 13 101 7 [1,0,5,0,0,0,3,0,4,6,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step17220 : Forces 13 101 8 [1,0,5,0,0,0,3,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step17221 : Forces 13 101 8 [1,7,5,0,0,0,3,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17222 : Forces 13 101 8 [1,0,5,7,0,0,3,0,4,0,6,2] [] Required := by
  refine priced 10003 [(97,p 0x32629264c41c9a239481ca3162882),(111,p 0x32629254941c9a239481ca3162882),(209,p 0x32629254941c99e39481ca3162882),(416,p 0x32629254941c99e314814a3122082),(209,p 0x3262924c941c89e314814a3122082),(486,p 0x325a924c941c896294814a3122082)] ?_
  decide +kernel

theorem step80434 : Forces 13 101 10 [1,0,5,0,7,0,3,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218783 : Forces 13 101 12 [1,9,5,0,7,0,3,0,4,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218784 : Forces 13 101 12 [1,9,5,11,7,0,3,0,4,0,6,2] [] Required := by
  refine priced 10002 [(682,p 0x1931492a520e4c83143988),(227,p 0x1931492a520e4473143188),(227,p 0x193149264a0e4473143188),(228,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step218785 : Forces 13 101 12 [1,9,5,0,7,11,3,0,4,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218786 : Forces 13 101 12 [1,9,5,0,7,0,3,11,4,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step218787 : Forces 13 101 12 [1,9,5,0,7,0,3,0,4,11,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step141113 : Forces 13 101 11 [1,9,5,0,7,0,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step218783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218784⟩, True.intro⟩, step218785⟩, True.intro⟩, step218786⟩, True.intro⟩, step218787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80435 : Forces 13 101 10 [1,9,5,0,7,0,3,0,4,0,6,2] [] Required := by
  refine advance 0 2 ?_ step141113
  decide +kernel

theorem step80436 : Forces 13 101 10 [1,0,5,9,7,0,3,0,4,0,6,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step141114 : Forces 13 101 11 [1,0,5,0,7,9,3,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141115 : Forces 13 101 11 [1,10,5,0,7,9,3,0,4,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141116 : Forces 13 101 11 [1,0,5,10,7,9,3,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141117 : Forces 13 101 11 [1,0,5,0,7,9,3,10,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step141118 : Forces 13 101 11 [1,0,5,0,7,9,3,0,4,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step80437 : Forces 13 101 10 [1,0,5,0,7,9,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step141114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141115⟩, True.intro⟩, step141116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141117⟩, True.intro⟩, step141118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80438 : Forces 13 101 10 [1,0,5,0,7,0,3,9,4,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c992628f1883162882),(513,p 0x294a10630910830e1882),(256,p 0x14a50910830e1882)] ?_
  decide +kernel

theorem step80439 : Forces 13 101 10 [1,0,5,0,7,0,3,0,4,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38369 : Forces 13 101 9 [1,0,5,0,7,0,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step80434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80435⟩, True.intro⟩, step80436⟩, True.intro⟩, step80437⟩, True.intro⟩, step80438⟩, True.intro⟩, step80439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17223 : Forces 13 101 8 [1,0,5,0,7,0,3,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38369
  decide +kernel

theorem step80440 : Forces 13 101 10 [1,0,5,0,0,7,3,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step80441 : Forces 13 101 10 [1,9,5,0,0,7,3,0,4,0,6,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step80442 : Forces 13 101 10 [1,0,5,9,0,7,3,0,4,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step218788 : Forces 13 101 12 [1,0,5,0,9,7,3,0,4,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step218789 : Forces 13 101 12 [1,11,5,0,9,7,3,0,4,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step218790 : Forces 13 101 12 [1,0,5,11,9,7,3,0,4,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step218791 : Forces 13 101 12 [1,0,5,0,9,7,3,11,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step218792 : Forces 13 101 12 [1,0,5,0,9,7,3,0,4,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step141119 : Forces 13 101 11 [1,0,5,0,9,7,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step218788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218789⟩, True.intro⟩, step218790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218791⟩, True.intro⟩, step218792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80443 : Forces 13 101 10 [1,0,5,0,9,7,3,0,4,0,6,2] [] Required := by
  refine advance 5 7 ?_ step141119
  decide +kernel

theorem step80444 : Forces 13 101 10 [1,0,5,0,0,7,3,9,4,0,6,2] [] Required := by
  refine priced 9997 [(769,p 0xc98a48c520628e4cf1883162882),(769,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step80445 : Forces 13 101 10 [1,0,5,0,0,7,3,0,4,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step38370 : Forces 13 101 9 [1,0,5,0,0,7,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step80440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80441⟩, True.intro⟩, step80442⟩, step80443⟩, True.intro⟩, True.intro⟩, step80444⟩, True.intro⟩, step80445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17224 : Forces 13 101 8 [1,0,5,0,0,7,3,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38370
  decide +kernel

theorem step17225 : Forces 13 101 8 [1,0,5,0,0,0,3,7,4,0,6,2] [] Required := by
  refine priced 10004 [(426,p 0x326292314818a3954cf1c83162882),(319,p 0x326292314818a39344d1483162882),(638,p 0x14a5112c910830e1882),(372,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step17226 : Forces 13 101 8 [1,0,5,0,0,0,3,0,4,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step7998 : Forces 13 101 7 [1,0,5,0,0,0,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step17220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17221⟩, True.intro⟩, step17222⟩, step17223⟩, step17224⟩, True.intro⟩, step17225⟩, True.intro⟩, step17226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3100 : Forces 13 101 6 [1,0,5,0,0,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7992⟩, True.intro⟩, step7993⟩, step7994⟩, step7995⟩, True.intro⟩, step7996⟩, True.intro⟩, step7997⟩, step7998⟩, True.intro⟩
  decide +kernel

theorem step7999 : Forces 13 101 7 [1,0,0,5,0,0,3,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c9283934472905962882),(1,p 0x1964c52499283913c62904922082),(1,p 0x64c528990838f34529038e1882)] ?_
  decide +kernel

theorem step8000 : Forces 13 101 7 [1,6,0,5,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2629254a41c99e39482c518828c2),(417,p 0xcb2629254a41c99e394824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step8001 : Forces 13 101 7 [1,0,6,5,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step8002 : Forces 13 101 7 [1,0,0,5,6,0,3,0,4,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8003 : Forces 13 101 7 [1,0,0,5,0,6,3,0,4,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step8004 : Forces 13 101 7 [1,0,0,5,0,0,3,6,4,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8005 : Forces 13 101 7 [1,0,0,5,0,0,3,0,4,6,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17227 : Forces 13 101 8 [1,0,0,5,0,0,3,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step17228 : Forces 13 101 8 [1,7,0,5,0,0,3,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17229 : Forces 13 101 8 [1,0,7,5,0,0,3,0,4,0,6,2] [] Required := by
  refine priced 10003 [(97,p 0x32629264c41c9a239481ca3162882),(111,p 0x32629254941c9a239481ca3162882),(209,p 0x32629254941c99e39481ca3162882),(416,p 0x32629254941c99e314814a3122082),(209,p 0x3262924c941c89e314814a3122082),(486,p 0x325a924c941c896294814a3122082)] ?_
  decide +kernel

theorem step17230 : Forces 13 101 8 [1,0,0,5,7,0,3,0,4,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x32629264c41c99262873107962882),(555,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step17231 : Forces 13 101 8 [1,0,0,5,0,7,3,0,4,0,6,2] [] Required := by
  refine priced 10002 [(294,p 0x32629254941c4a0c3c72906962882),(882,p 0x32629254941c4a0c3c72904922082),(295,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step17232 : Forces 13 101 8 [1,0,0,5,0,0,3,7,4,0,6,2] [] Required := by
  refine priced 9996 [(261,p 0x326292314818a3994c929089e3882),(66,p 0x326292314818a3934472905962882),(392,p 0x326292314818a3933c72905962882),(65,p 0x19314918a4133c72905962882),(1111,p 0x38a1082)] ?_
  decide +kernel

theorem step17233 : Forces 13 101 8 [1,0,0,5,0,0,3,0,4,7,6,2] [] Required := by
  refine priced 10002 [(714,p 0xb9483913c72905922082),(357,p 0xa9483913c72905922082),(358,p 0x992838f3c62904922082),(357,p 0x10840f2c529038a1082)] ?_
  decide +kernel

theorem step8006 : Forces 13 101 7 [1,0,0,5,0,0,3,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step17227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17228⟩, step17229⟩, True.intro⟩, step17230⟩, step17231⟩, True.intro⟩, step17232⟩, True.intro⟩, step17233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3101 : Forces 13 101 6 [1,0,0,5,0,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8000⟩, step8001⟩, True.intro⟩, step8002⟩, step8003⟩, True.intro⟩, step8004⟩, True.intro⟩, step8005⟩, step8006⟩, True.intro⟩
  decide +kernel

end Pure13L101
