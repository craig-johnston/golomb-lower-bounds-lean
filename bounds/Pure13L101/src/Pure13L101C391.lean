import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5633 : Forces 13 101 7 [1,0,5,0,0,0,2,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step27492 : Forces 13 101 9 [1,6,5,0,0,0,2,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step27493 : Forces 13 101 9 [1,6,5,8,0,0,2,0,4,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step59299 : Forces 13 101 10 [1,6,5,0,8,0,2,0,4,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59300 : Forces 13 101 10 [1,6,5,9,8,0,2,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step59301 : Forces 13 101 10 [1,6,5,0,8,9,2,0,4,0,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step59302 : Forces 13 101 10 [1,6,5,0,8,0,2,9,4,0,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step59303 : Forces 13 101 10 [1,6,5,0,8,0,2,0,4,9,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e44831478a41852082902),(2,p 0xc98b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step59304 : Forces 13 101 10 [1,6,5,0,8,0,2,0,4,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27494 : Forces 13 101 9 [1,6,5,0,8,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step59299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59300⟩, True.intro⟩, step59301⟩, True.intro⟩, step59302⟩, True.intro⟩, step59303⟩, step59304⟩, True.intro⟩
  decide +kernel

theorem step27495 : Forces 13 101 9 [1,6,5,0,0,8,2,0,4,0,0,3] [] Required := by
  refine priced 9999 [(254,p 0x659314932620e29062678e41872083902),(424,p 0x6593149264a0e25061e68841842082102),(254,p 0x6593149264a0e25061e58841842082102),(424,p 0x6593149264a0e21061e58841842082102),(847,p 0xb5ac294a)] ?_
  decide +kernel

theorem step27496 : Forces 13 101 9 [1,6,5,0,0,0,2,8,4,0,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step27497 : Forces 13 101 9 [1,6,5,0,0,0,2,0,4,8,0,3] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step27498 : Forces 13 101 9 [1,6,5,0,0,0,2,0,4,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12570 : Forces 13 101 8 [1,6,5,0,0,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step27492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27493⟩, step27494⟩, step27495⟩, True.intro⟩, step27496⟩, True.intro⟩, step27497⟩, step27498⟩, True.intro⟩
  decide +kernel

theorem step5634 : Forces 13 101 7 [1,6,5,0,0,0,2,0,4,0,0,3] [] Required := by
  refine advance 0 2 ?_ step12570
  decide +kernel

theorem step5635 : Forces 13 101 7 [1,0,5,6,0,0,2,0,4,0,0,3] [] Required := by
  refine priced 5003 [(46,p 0xcb2629264c41caa6494820a31e3882),(61,p 0xcb2629254a41c9a239481ca3162882),(252,p 0xcb2629254a41c99e314814a3162882),(61,p 0x6593149264a0e44f18a4122082),(252,p 0x6593149264a0e44f14a4122082),(11,p 0x6552949264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step12571 : Forces 13 101 8 [1,0,5,0,6,0,2,0,4,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step12572 : Forces 13 101 8 [1,7,5,0,6,0,2,0,4,0,0,3] [] Required := by
  refine priced 10001 [(333,p 0x65931492e520e4c931478e41852082902),(334,p 0x65931492a520e4c831468a41852082902),(166,p 0x6593149264a0e3c731458a41842082102),(667,p 0x1964b524992838f1cc5162106),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step12573 : Forces 13 101 8 [1,0,5,7,6,0,2,0,4,0,0,3] [] Required := by
  refine priced 40 [(1,p 0x32c98a499310726498a1cc4162882),(2,p 0x32c98a495250722418a1cc4162882),(1,p 0x1964c524992839120c5161882),(1,p 0x1964a524992838f1cc50e1882),(1,p 0x1964a524890838f1cc50e1882),(1,p 0x316b0a1082),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step12574 : Forces 13 101 8 [1,0,5,0,6,7,2,0,4,0,0,3] [] Required := by
  refine priced 10005 [(227,p 0x659314932620e31061482911c831e3882),(228,p 0x65931492a520e250612828f1c831e3882),(681,p 0x32c98a493250710830b10830e1882),(455,p 0x32529410840e1882)] ?_
  decide +kernel

theorem step12575 : Forces 13 101 8 [1,0,5,0,6,0,2,7,4,0,0,3] [] Required := by
  refine priced 50 [(1,p 0x659314918a40c51c992628f1483162882),(4,p 0x32c98a48c520990628f1483162882),(2,p 0x3252941cc60e1882)] ?_
  decide +kernel

theorem step12576 : Forces 13 101 8 [1,0,5,0,6,0,2,0,4,7,0,3] [] Required := by
  refine priced 10002 [(196,p 0x64c5a862d264c41cb94628f1c831e3882),(370,p 0x64c5a862d254a41c88e628d1483122082),(316,p 0x64c5a862d254a41c78e628b1483122082),(371,p 0x64c5a862d24c941c78e628b1083122082),(174,p 0x64c5a862d24c941c78e628b10830e1882),(153,p 0xc96b50f1cc50e1882)] ?_
  decide +kernel

theorem step27499 : Forces 13 101 9 [1,0,5,0,6,0,2,0,4,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179215 : Forces 13 101 12 [1,8,5,0,6,0,2,0,4,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179216 : Forces 13 101 12 [1,8,5,11,6,0,2,0,4,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step179217 : Forces 13 101 12 [1,8,5,0,6,11,2,0,4,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179218 : Forces 13 101 12 [1,8,5,0,6,0,2,11,4,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step179219 : Forces 13 101 12 [1,8,5,0,6,0,2,0,4,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111702 : Forces 13 101 11 [1,8,5,0,6,0,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step179215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179216⟩, True.intro⟩, step179217⟩, True.intro⟩, step179218⟩, True.intro⟩, step179219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59305 : Forces 13 101 10 [1,8,5,0,6,0,2,0,4,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111702
  decide +kernel

theorem step27500 : Forces 13 101 9 [1,8,5,0,6,0,2,0,4,0,7,3] [] Required := by
  refine advance 0 2 ?_ step59305
  decide +kernel

theorem step27501 : Forces 13 101 9 [1,0,5,8,6,0,2,0,4,0,7,3] [] Required := by
  refine priced 102 [(3,p 0x19314932620e4c931441881cc3162882),(2,p 0xc98a499310722398a1cc4162882),(7,p 0xc98a493250722398a1cc4122082)] ?_
  decide +kernel

theorem step27502 : Forces 13 101 9 [1,0,5,0,6,8,2,0,4,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27503 : Forces 13 101 9 [1,0,5,0,6,0,2,8,4,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27504 : Forces 13 101 9 [1,0,5,0,6,0,2,0,4,8,7,3] [] Required := by
  refine priced 10000 [(312,p 0x64b41c992628f1c83162882),(313,p 0x5ca41c992628f1c83162882),(625,p 0x4c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step12577 : Forces 13 101 8 [1,0,5,0,6,0,2,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step27499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27500⟩, True.intro⟩, step27501⟩, True.intro⟩, step27502⟩, True.intro⟩, step27503⟩, True.intro⟩, step27504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5636 : Forces 13 101 7 [1,0,5,0,6,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step12571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12572⟩, True.intro⟩, step12573⟩, True.intro⟩, step12574⟩, True.intro⟩, step12575⟩, True.intro⟩, step12576⟩, step12577⟩, True.intro⟩
  decide +kernel

theorem step5637 : Forces 13 101 7 [1,0,5,0,0,6,2,0,4,0,0,3] [] Required := by
  refine priced 10001 [(40,p 0xcb2629264b41c520c4cf1c831e3882),(498,p 0xcb262924c941c4a0c44f1483122082),(309,p 0xcb262924c941c4a0c3cd1083122082),(148,p 0xcb262924c941c420c3cd1083122082),(309,p 0xcb262924c941c420c3cb1083122082),(363,p 0xcb25a924c941c420c3cb10830e1882),(121,p 0x3252941ca50e1882)] ?_
  decide +kernel

theorem step5638 : Forces 13 101 7 [1,0,5,0,0,0,2,6,4,0,0,3] [] Required := by
  refine priced 10000 [(153,p 0xcb26292314818a39955324831e3882),(204,p 0xcb26292314818a39344f1483162882),(204,p 0xcb26292314818a39344b1483162882),(204,p 0x659314918a41344b1483162882),(817,p 0xc94a50f2c910830e1882)] ?_
  decide +kernel

theorem step5639 : Forces 13 101 7 [1,0,5,0,0,0,2,0,4,6,0,3] [] Required := by
  refine priced 10002 [(196,p 0xc98b50c5a4c98839754f1c831e3882),(420,p 0xc98b50c5a4a9483913cd1483122082),(266,p 0xc98b50c5a4a94838f3cb1483122082),(421,p 0xc98b50c5a4992838f3cb1083122082),(224,p 0x3262d42d6922420e3cf10840e1882),(28,p 0xc96b50f1ca50e1882)] ?_
  decide +kernel

theorem step12578 : Forces 13 101 8 [1,0,5,0,0,0,2,0,4,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step12579 : Forces 13 101 8 [1,7,5,0,0,0,2,0,4,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c99e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step12580 : Forces 13 101 8 [1,0,5,7,0,0,2,0,4,0,6,3] [] Required := by
  refine priced 10002 [(285,p 0x32629264c41c9a239481ca3162882),(210,p 0x3262924c941c99e39481ca3162882),(241,p 0x3262924c941c89e294814a3122082),(525,p 0x3262924c941c89a294814a3122082),(241,p 0x2e52924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step27505 : Forces 13 101 9 [1,0,5,0,7,0,2,0,4,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step27506 : Forces 13 101 9 [1,8,5,0,7,0,2,0,4,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step27507 : Forces 13 101 9 [1,0,5,8,7,0,2,0,4,0,6,3] [] Required := by
  refine priced 102 [(3,p 0x19314932620e4c931441881cc3162882),(2,p 0xc98a499310722398a1cc4162882),(7,p 0xc98a493250722398a1cc4122082)] ?_
  decide +kernel

theorem step27508 : Forces 13 101 9 [1,0,5,0,7,8,2,0,4,0,6,3] [] Required := by
  refine priced 80 [(2,p 0x19314932620e290612828f1c83162882),(3,p 0x1931492a520e250612828f1c83162882),(5,p 0x64c524992838b14830e1882),(10,p 0xa1082)] ?_
  decide +kernel

theorem step27509 : Forces 13 101 9 [1,0,5,0,7,0,2,8,4,0,6,3] [] Required := by
  refine priced 10001 [(169,p 0x19314918a40c51cc96629320831e3882),(594,p 0x19314918a40c51c992628f1483162882),(1610,p 0xa1082)] ?_
  decide +kernel

theorem step27510 : Forces 13 101 9 [1,0,5,0,7,0,2,0,4,8,6,3] [] Required := by
  refine priced 10000 [(114,p 0x64c41c990628f1883162882),(454,p 0x64c41c890628f1883162882),(341,p 0x4c841c78e628b14830e1882),(682,p 0x44841c78e628b10830e1882),(341,p 0x44841c398c10840e1882)] ?_
  decide +kernel

theorem step12581 : Forces 13 101 8 [1,0,5,0,7,0,2,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step27505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27506⟩, True.intro⟩, step27507⟩, True.intro⟩, step27508⟩, True.intro⟩, step27509⟩, True.intro⟩, step27510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12582 : Forces 13 101 8 [1,0,5,0,0,7,2,0,4,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12583 : Forces 13 101 8 [1,0,5,0,0,0,2,7,4,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12584 : Forces 13 101 8 [1,0,5,0,0,0,2,0,4,7,6,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step5640 : Forces 13 101 7 [1,0,5,0,0,0,2,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step12578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12579⟩, True.intro⟩, step12580⟩, step12581⟩, step12582⟩, True.intro⟩, step12583⟩, True.intro⟩, step12584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2137 : Forces 13 101 6 [1,0,5,0,0,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step5633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5634⟩, True.intro⟩, step5635⟩, step5636⟩, step5637⟩, True.intro⟩, step5638⟩, True.intro⟩, step5639⟩, step5640⟩, True.intro⟩
  decide +kernel

theorem step2138 : Forces 13 101 6 [1,0,0,5,0,0,2,0,4,0,0,3] [] Required := by
  refine priced 16 [(1,p 0x1964c524a9483933c72905962882),(1,p 0x1964c524a9483933c72905922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5641 : Forces 13 101 7 [1,0,0,0,5,0,2,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step27511 : Forces 13 101 9 [1,6,0,0,5,0,2,0,4,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step27512 : Forces 13 101 9 [1,6,8,0,5,0,2,0,4,0,0,3] [] Required := by
  refine priced 13 [(1,p 0x65931492a520e4c831478a41852082902),(1,p 0x1964b524992838f1cc5162106)] ?_
  decide +kernel

theorem step27513 : Forces 13 101 9 [1,6,0,8,5,0,2,0,4,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step27514 : Forces 13 101 9 [1,6,0,0,5,8,2,0,4,0,0,3] [] Required := by
  refine priced 9995 [(526,p 0x659314932620e29061482913c718838c2),(263,p 0x1964c524992838d24318818c2),(1053,p 0x64a52818c6)] ?_
  decide +kernel

theorem step27515 : Forces 13 101 9 [1,6,0,0,5,0,2,8,4,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step27516 : Forces 13 101 9 [1,6,0,0,5,0,2,0,4,8,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c990628f2c518828c2),(416,p 0x64c5a862d254a41c88e628f2c418820c2),(834,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59306 : Forces 13 101 10 [1,6,0,0,5,0,2,0,4,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111703 : Forces 13 101 11 [1,6,9,0,5,0,2,0,4,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111704 : Forces 13 101 11 [1,6,9,10,5,0,2,0,4,0,8,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111705 : Forces 13 101 11 [1,6,9,0,5,10,2,0,4,0,8,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step111706 : Forces 13 101 11 [1,6,9,0,5,0,2,10,4,0,8,3] [] Required := by
  refine collision 0 3 6 9 16 ?_
  decide +kernel

theorem step111707 : Forces 13 101 11 [1,6,9,0,5,0,2,0,4,10,8,3] [] Required := by
  refine priced 10001 [(769,p 0x2a520e44731458a41852082902),(769,p 0x992838f1cc5162106),(770,p 0x22420e3c73142908)] ?_
  decide +kernel

theorem step59307 : Forces 13 101 10 [1,6,9,0,5,0,2,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step111703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111704⟩, True.intro⟩, step111705⟩, True.intro⟩, step111706⟩, True.intro⟩, step111707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59308 : Forces 13 101 10 [1,6,0,9,5,0,2,0,4,0,8,3] [] Required := by
  refine priced 16 [(1,p 0x1931492a520e4c831439882c518828c2),(1,p 0x1931492a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step59309 : Forces 13 101 10 [1,6,0,0,5,9,2,0,4,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59310 : Forces 13 101 10 [1,6,0,0,5,0,2,9,4,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59311 : Forces 13 101 10 [1,6,0,0,5,0,2,0,4,9,8,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27517 : Forces 13 101 9 [1,6,0,0,5,0,2,0,4,0,8,3] [] Required := by
  refine splitGap ?_ step59306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59307⟩, step59308⟩, True.intro⟩, step59309⟩, True.intro⟩, step59310⟩, True.intro⟩, step59311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12585 : Forces 13 101 8 [1,6,0,0,5,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step27511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27512⟩, step27513⟩, True.intro⟩, step27514⟩, True.intro⟩, step27515⟩, True.intro⟩, step27516⟩, step27517⟩, True.intro⟩
  decide +kernel

theorem step5642 : Forces 13 101 7 [1,6,0,0,5,0,2,0,4,0,0,3] [] Required := by
  refine advance 0 2 ?_ step12585
  decide +kernel

theorem step5643 : Forces 13 101 7 [1,0,6,0,5,0,2,0,4,0,0,3] [] Required := by
  refine priced 20 [(1,p 0xcb262925cb41c992628f1c83162882),(2,p 0xcb25a924c941c78e628b14830e1882),(2,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5644 : Forces 13 101 7 [1,0,0,6,5,0,2,0,4,0,0,3] [] Required := by
  refine priced 10004 [(755,p 0xcb2629264b41c99062873107962882),(236,p 0xcb262924c941c78e62873105922082),(47,p 0xcb262923c731438a1082)] ?_
  decide +kernel

theorem step5645 : Forces 13 101 7 [1,0,0,0,5,6,2,0,4,0,0,3] [] Required := by
  refine priced 9999 [(385,p 0xcb2629264c41c620c31052679e3882),(68,p 0xcb2629254941c4a0c25051e79e3882),(304,p 0x32c98a49321071e38e1882),(764,p 0x19294a1238e1882)] ?_
  decide +kernel

theorem step5646 : Forces 13 101 7 [1,0,0,0,5,0,2,6,4,0,0,3] [] Required := by
  refine priced 10004 [(99,p 0xcb26292314818a39930c52679a3082),(131,p 0xcb26292314818a39324c51e5962882),(592,p 0x659314918a41320c51e5962882),(132,p 0x659314918a41320c51a5962882),(132,p 0xc94a50631838e1882),(625,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5647 : Forces 13 101 7 [1,0,0,0,5,0,2,0,4,6,0,3] [] Required := by
  refine priced 10002 [(381,p 0xc98b50c5a4c98839528c51e7962882),(238,p 0xc98b50c5a4a94838f1cc51e5962882),(79,p 0xc98b50c5a4a94838f1cc51658e1882),(635,p 0xc98b50c5a4990838f1cc51658e1882),(96,p 0x3262d42d6910840f1cc51638a1082)] ?_
  decide +kernel

theorem step12586 : Forces 13 101 8 [1,0,0,0,5,0,2,0,4,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step111708 : Forces 13 101 11 [1,7,0,0,5,0,2,0,4,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179220 : Forces 13 101 12 [1,7,10,0,5,0,2,0,4,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179221 : Forces 13 101 12 [1,7,10,11,5,0,2,0,4,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step179222 : Forces 13 101 12 [1,7,10,0,5,11,2,0,4,0,6,3] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step179223 : Forces 13 101 12 [1,7,10,0,5,0,2,11,4,0,6,3] [] Required := by
  refine collision 1 3 6 9 17 ?_
  decide +kernel

theorem step179224 : Forces 13 101 12 [1,7,10,0,5,0,2,0,4,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step111709 : Forces 13 101 11 [1,7,10,0,5,0,2,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step179220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179221⟩, True.intro⟩, step179222⟩, True.intro⟩, step179223⟩, True.intro⟩, step179224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111710 : Forces 13 101 11 [1,7,0,10,5,0,2,0,4,0,6,3] [] Required := by
  refine priced 9999 [(117,p 0x19314932620e4c831439882c518828c2),(156,p 0x1931492e520e4c831439882c518828c2),(508,p 0x1931492a520e4c831439882c518828c2),(156,p 0x1931492a520e44731439882c518828c2),(313,p 0x193149264a0e3c731439882c318818c2)] ?_
  decide +kernel

theorem step179225 : Forces 13 101 12 [1,7,0,0,5,10,2,0,4,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356738 : Forces 13 101 14 [1,7,11,0,5,10,2,0,4,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356739 : Forces 13 101 14 [1,7,11,13,5,10,2,0,4,0,6,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step356740 : Forces 13 101 14 [1,7,11,0,5,10,2,13,4,0,6,3] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step356741 : Forces 13 101 14 [1,7,11,0,5,10,2,0,4,13,6,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step267090 : Forces 13 101 13 [1,7,11,0,5,10,2,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step356738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356740⟩, True.intro⟩, step356741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179226 : Forces 13 101 12 [1,7,11,0,5,10,2,0,4,0,6,3] [] Required := by
  refine advance 5 7 ?_ step267090
  decide +kernel

theorem step179227 : Forces 13 101 12 [1,7,0,11,5,10,2,0,4,0,6,3] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x64c5249928388418420a2c418820c2),(1380,p 0x5294)] ?_
  decide +kernel

theorem step179228 : Forces 13 101 12 [1,7,0,0,5,10,2,11,4,0,6,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step179229 : Forces 13 101 12 [1,7,0,0,5,10,2,0,4,11,6,3] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step111711 : Forces 13 101 11 [1,7,0,0,5,10,2,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step179225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179226⟩, step179227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179228⟩, True.intro⟩, step179229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111712 : Forces 13 101 11 [1,7,0,0,5,0,2,10,4,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step111713 : Forces 13 101 11 [1,7,0,0,5,0,2,0,4,10,6,3] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59312 : Forces 13 101 10 [1,7,0,0,5,0,2,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step111708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111709⟩, step111710⟩, True.intro⟩, step111711⟩, True.intro⟩, step111712⟩, True.intro⟩, step111713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27518 : Forces 13 101 9 [1,7,0,0,5,0,2,0,4,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59312
  decide +kernel

theorem step12587 : Forces 13 101 8 [1,7,0,0,5,0,2,0,4,0,6,3] [] Required := by
  refine advance 0 2 ?_ step27518
  decide +kernel

theorem step12588 : Forces 13 101 8 [1,0,7,0,5,0,2,0,4,0,6,3] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step12589 : Forces 13 101 8 [1,0,0,7,5,0,2,0,4,0,6,3] [] Required := by
  refine priced 10003 [(37,p 0x32629264c41ca92628931079e3882),(406,p 0x32629264c41c99262883105962882),(184,p 0x3262924c941c88e62873105962882),(591,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step12590 : Forces 13 101 8 [1,0,0,0,5,7,2,0,4,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12591 : Forces 13 101 8 [1,0,0,0,5,0,2,7,4,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12592 : Forces 13 101 8 [1,0,0,0,5,0,2,0,4,7,6,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step5648 : Forces 13 101 7 [1,0,0,0,5,0,2,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step12586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12587⟩, step12588⟩, step12589⟩, True.intro⟩, step12590⟩, True.intro⟩, step12591⟩, True.intro⟩, step12592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2139 : Forces 13 101 6 [1,0,0,0,5,0,2,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step5641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5642⟩, step5643⟩, step5644⟩, True.intro⟩, step5645⟩, True.intro⟩, step5646⟩, True.intro⟩, step5647⟩, step5648⟩, True.intro⟩
  decide +kernel

theorem step2140 : Forces 13 101 6 [1,0,0,0,0,5,2,0,4,0,0,3] [] Required := by
  refine priced 250 [(4,p 0x1964c524c98838c418ba679e3882),(3,p 0x1964c524c98838c418a9e79e3882),(2,p 0x1964c524992838941879a4922082),(18,p 0x1964c524992838841879a4922082),(2,p 0x1964c52499283884187964922082),(2,p 0xc94a50629438a1082),(11,p 0xc5ac38a1082),(2,p 0x316b0a1082)] ?_
  decide +kernel

theorem step2141 : Forces 13 101 6 [1,0,0,0,0,0,2,5,4,0,0,3] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462902d472a9a669a3082),(148,p 0x1964c524629029472699a6962882),(297,p 0x1964c524629029472689a5962882),(148,p 0xcb2629231482689a5962882),(370,p 0xcb2629231482689a5922082),(222,p 0x316b1a59238e1882),(371,p 0x316b1a59238a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step2142 : Forces 13 101 6 [1,0,0,0,0,0,2,0,4,5,0,3] [] Required := by
  refine priced 10002 [(254,p 0x19316a18b49931072a99e7962882),(355,p 0x19316a18b49529072279e5922082),(76,p 0x19316a18b49529071e79e5922082),(356,p 0x19316a18b49325071e79a4922082),(456,p 0x19316a18b49325071e79648e1882),(77,p 0x3c529438e1882)] ?_
  decide +kernel

end Pure13L101
