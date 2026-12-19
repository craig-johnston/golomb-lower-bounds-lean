import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5558 : Forces 13 101 7 [1,0,4,0,0,0,2,0,5,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step5559 : Forces 13 101 7 [1,6,4,0,0,0,2,0,5,0,0,3] [] Required := by
  refine priced 10000 [(435,p 0xcb2629254a41c9a268a41852082902),(869,p 0xcb262924c941c89e58a41842082102),(435,p 0x32b94a49325071e7922106),(435,p 0x316b1a294a)] ?_
  decide +kernel

theorem step5560 : Forces 13 101 7 [1,0,4,6,0,0,2,0,5,0,0,3] [] Required := by
  refine priced 5003 [(46,p 0xcb2629264c41caa6494820a31e3882),(61,p 0xcb2629254a41c9a239481ca3162882),(252,p 0xcb2629254a41c99e314814a3162882),(61,p 0x6593149264a0e44f18a4122082),(252,p 0x6593149264a0e44f14a4122082),(11,p 0x6552949264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step12470 : Forces 13 101 8 [1,0,4,0,6,0,2,0,5,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step59068 : Forces 13 101 10 [1,7,4,0,6,0,2,0,5,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59069 : Forces 13 101 10 [1,7,4,9,6,0,2,0,5,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step59070 : Forces 13 101 10 [1,7,4,0,6,9,2,0,5,0,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step59071 : Forces 13 101 10 [1,7,4,0,6,0,2,9,5,0,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step59072 : Forces 13 101 10 [1,7,4,0,6,0,2,0,5,9,0,3] [] Required := by
  refine priced 10002 [(86,p 0x3262d431692a520e4c831478a41852082902),(431,p 0x3262d431692a520e44731478a41852082902),(690,p 0x3262d431692a520e44731458a41842082102),(690,p 0x19316a22420e3c73142108)] ?_
  decide +kernel

theorem step59073 : Forces 13 101 10 [1,7,4,0,6,0,2,0,5,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27343 : Forces 13 101 9 [1,7,4,0,6,0,2,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step59068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59069⟩, True.intro⟩, step59070⟩, True.intro⟩, step59071⟩, True.intro⟩, step59072⟩, step59073⟩, True.intro⟩
  decide +kernel

theorem step12471 : Forces 13 101 8 [1,7,4,0,6,0,2,0,5,0,0,3] [] Required := by
  refine advance 0 2 ?_ step27343
  decide +kernel

theorem step12472 : Forces 13 101 8 [1,0,4,7,6,0,2,0,5,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step12473 : Forces 13 101 8 [1,0,4,0,6,7,2,0,5,0,0,3] [] Required := by
  refine priced 10005 [(227,p 0x659314932620e31061482911c831e3882),(228,p 0x65931492a520e250612828f1c831e3882),(681,p 0x32c98a493250710830b10830e1882),(455,p 0x32529410840e1882)] ?_
  decide +kernel

theorem step12474 : Forces 13 101 8 [1,0,4,0,6,0,2,7,5,0,0,3] [] Required := by
  refine priced 50 [(1,p 0x659314918a40c51c992628f1483162882),(4,p 0x32c98a48c520990628f1483162882),(2,p 0x3252941cc60e1882)] ?_
  decide +kernel

theorem step12475 : Forces 13 101 8 [1,0,4,0,6,0,2,0,5,7,0,3] [] Required := by
  refine priced 10002 [(196,p 0x64c5a862d264c41cb94628f1c831e3882),(370,p 0x64c5a862d254a41c88e628d1483122082),(316,p 0x64c5a862d254a41c78e628b1483122082),(371,p 0x64c5a862d24c941c78e628b1083122082),(174,p 0x64c5a862d24c941c78e628b10830e1882),(153,p 0xc96b50f1cc50e1882)] ?_
  decide +kernel

theorem step27344 : Forces 13 101 9 [1,0,4,0,6,0,2,0,5,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step178990 : Forces 13 101 12 [1,8,4,0,6,0,2,0,5,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178991 : Forces 13 101 12 [1,8,4,11,6,0,2,0,5,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step178992 : Forces 13 101 12 [1,8,4,0,6,11,2,0,5,0,7,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step178993 : Forces 13 101 12 [1,8,4,0,6,0,2,11,5,0,7,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step178994 : Forces 13 101 12 [1,8,4,0,6,0,2,0,5,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111508 : Forces 13 101 11 [1,8,4,0,6,0,2,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step178990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178991⟩, True.intro⟩, step178992⟩, True.intro⟩, step178993⟩, True.intro⟩, step178994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59074 : Forces 13 101 10 [1,8,4,0,6,0,2,0,5,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111508
  decide +kernel

theorem step27345 : Forces 13 101 9 [1,8,4,0,6,0,2,0,5,0,7,3] [] Required := by
  refine advance 0 2 ?_ step59074
  decide +kernel

theorem step27346 : Forces 13 101 9 [1,0,4,8,6,0,2,0,5,0,7,3] [] Required := by
  refine priced 102 [(3,p 0x19314932620e4c931441881cc3162882),(2,p 0xc98a499310722398a1cc4162882),(7,p 0xc98a493250722398a1cc4122082)] ?_
  decide +kernel

theorem step27347 : Forces 13 101 9 [1,0,4,0,6,8,2,0,5,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27348 : Forces 13 101 9 [1,0,4,0,6,0,2,8,5,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27349 : Forces 13 101 9 [1,0,4,0,6,0,2,0,5,8,7,3] [] Required := by
  refine priced 10000 [(312,p 0x64b41c992628f1c83162882),(313,p 0x5ca41c992628f1c83162882),(625,p 0x4c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step12476 : Forces 13 101 8 [1,0,4,0,6,0,2,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step27344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27345⟩, True.intro⟩, step27346⟩, True.intro⟩, step27347⟩, True.intro⟩, step27348⟩, True.intro⟩, step27349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5561 : Forces 13 101 7 [1,0,4,0,6,0,2,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step12470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12471⟩, True.intro⟩, step12472⟩, True.intro⟩, step12473⟩, True.intro⟩, step12474⟩, True.intro⟩, step12475⟩, step12476⟩, True.intro⟩
  decide +kernel

theorem step5562 : Forces 13 101 7 [1,0,4,0,0,6,2,0,5,0,0,3] [] Required := by
  refine priced 10001 [(40,p 0xcb2629264b41c520c4cf1c831e3882),(498,p 0xcb262924c941c4a0c44f1483122082),(309,p 0xcb262924c941c4a0c3cd1083122082),(148,p 0xcb262924c941c420c3cd1083122082),(309,p 0xcb262924c941c420c3cb1083122082),(363,p 0xcb25a924c941c420c3cb10830e1882),(121,p 0x3252941ca50e1882)] ?_
  decide +kernel

theorem step5563 : Forces 13 101 7 [1,0,4,0,0,0,2,6,5,0,0,3] [] Required := by
  refine priced 10000 [(153,p 0xcb26292314818a39955324831e3882),(204,p 0xcb26292314818a39344f1483162882),(204,p 0xcb26292314818a39344b1483162882),(204,p 0x659314918a41344b1483162882),(817,p 0xc94a50f2c910830e1882)] ?_
  decide +kernel

theorem step5564 : Forces 13 101 7 [1,0,4,0,0,0,2,0,5,6,0,3] [] Required := by
  refine priced 10002 [(196,p 0xc98b50c5a4c98839754f1c831e3882),(420,p 0xc98b50c5a4a9483913cd1483122082),(266,p 0xc98b50c5a4a94838f3cb1483122082),(421,p 0xc98b50c5a4992838f3cb1083122082),(224,p 0x3262d42d6922420e3cf10840e1882),(28,p 0xc96b50f1ca50e1882)] ?_
  decide +kernel

theorem step12477 : Forces 13 101 8 [1,0,4,0,0,0,2,0,5,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step12478 : Forces 13 101 8 [1,7,4,0,0,0,2,0,5,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c99e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step12479 : Forces 13 101 8 [1,0,4,7,0,0,2,0,5,0,6,3] [] Required := by
  refine priced 10002 [(285,p 0x32629264c41c9a239481ca3162882),(210,p 0x3262924c941c99e39481ca3162882),(241,p 0x3262924c941c89e294814a3122082),(525,p 0x3262924c941c89a294814a3122082),(241,p 0x2e52924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step27350 : Forces 13 101 9 [1,0,4,0,7,0,2,0,5,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step27351 : Forces 13 101 9 [1,8,4,0,7,0,2,0,5,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step27352 : Forces 13 101 9 [1,0,4,8,7,0,2,0,5,0,6,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step27353 : Forces 13 101 9 [1,0,4,0,7,8,2,0,5,0,6,3] [] Required := by
  refine priced 80 [(2,p 0x19314932620e290612828f1c83162882),(3,p 0x1931492a520e250612828f1c83162882),(5,p 0x64c524992838b14830e1882),(10,p 0xa1082)] ?_
  decide +kernel

theorem step27354 : Forces 13 101 9 [1,0,4,0,7,0,2,8,5,0,6,3] [] Required := by
  refine priced 10001 [(169,p 0x19314918a40c51cc96629320831e3882),(594,p 0x19314918a40c51c992628f1483162882),(1610,p 0xa1082)] ?_
  decide +kernel

theorem step27355 : Forces 13 101 9 [1,0,4,0,7,0,2,0,5,8,6,3] [] Required := by
  refine priced 10000 [(114,p 0x64c41c990628f1883162882),(454,p 0x64c41c890628f1883162882),(341,p 0x4c841c78e628b14830e1882),(682,p 0x44841c78e628b10830e1882),(341,p 0x44841c398c10840e1882)] ?_
  decide +kernel

theorem step12480 : Forces 13 101 8 [1,0,4,0,7,0,2,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step27350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27351⟩, True.intro⟩, step27352⟩, True.intro⟩, step27353⟩, True.intro⟩, step27354⟩, True.intro⟩, step27355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12481 : Forces 13 101 8 [1,0,4,0,0,7,2,0,5,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12482 : Forces 13 101 8 [1,0,4,0,0,0,2,7,5,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12483 : Forces 13 101 8 [1,0,4,0,0,0,2,0,5,7,6,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step5565 : Forces 13 101 7 [1,0,4,0,0,0,2,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step12477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12478⟩, True.intro⟩, step12479⟩, step12480⟩, step12481⟩, True.intro⟩, step12482⟩, True.intro⟩, step12483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2114 : Forces 13 101 6 [1,0,4,0,0,0,2,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step5558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5559⟩, True.intro⟩, step5560⟩, step5561⟩, step5562⟩, True.intro⟩, step5563⟩, True.intro⟩, step5564⟩, step5565⟩, True.intro⟩
  decide +kernel

theorem step5566 : Forces 13 101 7 [1,0,4,0,0,0,2,0,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f1483162882),(1,p 0x19316a3299283913cd1083122082),(1,p 0x64c5a89a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step5567 : Forces 13 101 7 [1,6,4,0,0,0,2,0,0,5,0,3] [] Required := by
  refine priced 10001 [(48,p 0xc98b5195ca41c9a278e41852082902),(191,p 0xc98b5195ca41c8a258a41852082902),(96,p 0xc98b51954a41c8a258a41852082902),(191,p 0xc98b51954a41c89e58a41852082902),(240,p 0xc98b51954a41c89e58a41842082102),(287,p 0xc98b51554941c89e58a41842082102),(143,p 0xc98b5154c841c89e58841842082102),(861,p 0x3262d455121071e7922106)] ?_
  decide +kernel

theorem step5568 : Forces 13 101 7 [1,0,4,6,0,0,2,0,0,5,0,3] [] Required := by
  refine priced 10002 [(219,p 0xc98b51964c41caa241481ca3162882),(395,p 0xc98b51954a41c89e39481ca3162882),(175,p 0xc98b51954a41c89e314814a3122082),(88,p 0xc98b51954a41c89e294814a3122082),(176,p 0x64c5a8ca64a0e44f14a4122082),(614,p 0x19316a26890838f14a50e1882)] ?_
  decide +kernel

theorem step5569 : Forces 13 101 7 [1,0,4,0,6,0,2,0,0,5,0,3] [] Required := by
  refine priced 10002 [(222,p 0xc98b51964c41c990628f1c83162882),(334,p 0xc98b51954a41c890628b1483162882),(333,p 0xc98b51954a41c890628b1483122082),(889,p 0xc98b51544841c78e628b10830e1882)] ?_
  decide +kernel

theorem step5570 : Forces 13 101 7 [1,0,4,0,0,6,2,0,0,5,0,3] [] Required := by
  refine priced 9999 [(221,p 0xc98b51964c41c620c4d120831e3882),(44,p 0xc98b51964a41c520c4cf1c831e3882),(635,p 0xc98b5194c941c420c3cd1083122082),(177,p 0xc98b5174c841c420c3c910830e1882),(191,p 0xc98b51544841c420c3c910830e1882),(192,p 0xc98b51544841c420c34910830e1882),(192,p 0x19316a2a421034910830e1882)] ?_
  decide +kernel

theorem step5571 : Forces 13 101 7 [1,0,4,0,0,0,2,6,0,5,0,3] [] Required := by
  refine priced 5001 [(130,p 0xc98b51931281893954511c83162882),(292,p 0xc98b519292814939144b1483122082),(65,p 0xc98b51529281293913cb1483122082),(65,p 0xc98b51525281293913cb1483122082),(65,p 0xc98b51525281293913cb10830e1882),(292,p 0xc98b50f2c910830e1882)] ?_
  decide +kernel

theorem step5572 : Forces 13 101 7 [1,0,4,0,0,0,2,0,6,5,0,3] [] Required := by
  refine priced 10002 [(196,p 0xc98b50c5a4c98839754f1c831e3882),(420,p 0xc98b50c5a4a9483913cd1483122082),(266,p 0xc98b50c5a4a94838f3cb1483122082),(421,p 0xc98b50c5a4992838f3cb1083122082),(224,p 0x3262d42d6922420e3cf10840e1882),(28,p 0xc96b50f1ca50e1882)] ?_
  decide +kernel

theorem step5573 : Forces 13 101 7 [1,0,4,0,0,0,2,0,0,5,6,3] [] Required := by
  refine priced 10001 [(440,p 0x32c98839344f1c83162882),(104,p 0x32c98839144f1883162882),(26,p 0x32c9883913cb1483122082),(674,p 0x2e890838f3cb10830e1882),(699,p 0x26890838f2c910830e1882)] ?_
  decide +kernel

theorem step2115 : Forces 13 101 6 [1,0,4,0,0,0,2,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step5566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5567⟩, True.intro⟩, step5568⟩, step5569⟩, step5570⟩, True.intro⟩, step5571⟩, step5572⟩, True.intro⟩, step5573⟩, True.intro⟩
  decide +kernel

theorem step5574 : Forces 13 101 7 [1,0,4,0,0,0,2,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step5575 : Forces 13 101 7 [1,6,4,0,0,0,2,0,0,0,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x6574c941c79e58a41842082102),(1666,p 0x154d121071e294a)] ?_
  decide +kernel

theorem step5576 : Forces 13 101 7 [1,0,4,6,0,0,2,0,0,0,5,3] [] Required := by
  refine priced 10005 [(280,p 0x65964c41c9a2394814a3162882),(217,p 0x6594c941c89e314814a3122082),(776,p 0x6574c941c89e314814a3122082),(187,p 0x32ba64a0e44f18a4122082),(31,p 0x32aa64a0e44b14a4122082),(124,p 0x329a2420e3cb14a40e1882),(31,p 0x529444841c398c)] ?_
  decide +kernel

theorem step12484 : Forces 13 101 8 [1,0,4,0,6,0,2,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step12485 : Forces 13 101 8 [1,7,4,0,6,0,2,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12486 : Forces 13 101 8 [1,0,4,7,6,0,2,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step12487 : Forces 13 101 8 [1,0,4,0,6,7,2,0,0,0,5,3] [] Required := by
  refine priced 10000 [(357,p 0x32cb2620e29061282911c831e3882),(714,p 0x195d3250710830b14830e1882),(358,p 0xcaa890838b10830e1882),(357,p 0x1525290e1882)] ?_
  decide +kernel

theorem step111509 : Forces 13 101 11 [1,0,4,0,6,0,2,7,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step266935 : Forces 13 101 13 [1,10,4,0,6,0,2,7,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step266936 : Forces 13 101 13 [1,10,4,12,6,0,2,7,0,0,5,3] [] Required := by
  refine priced 5000 [(156,p 0x1964c4a05a4e4483143988),(469,p 0x1964a4a04a4e4483143988)] ?_
  decide +kernel

theorem step266937 : Forces 13 101 13 [1,10,4,0,6,12,2,7,0,0,5,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step266938 : Forces 13 101 13 [1,10,4,0,6,0,2,7,12,0,5,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478e41852082902)] ?_
  decide +kernel

theorem step356638 : Forces 13 101 14 [1,10,4,0,6,0,2,7,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step356639 : Forces 13 101 14 [1,10,4,13,6,0,2,7,0,12,5,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step356640 : Forces 13 101 14 [1,10,4,0,6,13,2,7,0,12,5,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step356641 : Forces 13 101 14 [1,10,4,0,6,0,2,7,13,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step266939 : Forces 13 101 13 [1,10,4,0,6,0,2,7,0,12,5,3] [] Required := by
  refine splitGap ?_ step356638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356639⟩, True.intro⟩, step356640⟩, True.intro⟩, True.intro⟩, step356641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178995 : Forces 13 101 12 [1,10,4,0,6,0,2,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step266935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266936⟩, True.intro⟩, step266937⟩, True.intro⟩, True.intro⟩, step266938⟩, step266939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111510 : Forces 13 101 11 [1,10,4,0,6,0,2,7,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step178995
  decide +kernel

theorem step111511 : Forces 13 101 11 [1,0,4,10,6,0,2,7,0,0,5,3] [] Required := by
  refine priced 80 [(5,p 0x1964c4a05a4e4c831441881cc3162882),(4,p 0x65525281293911cc5162882),(2,p 0x65325280e1882)] ?_
  decide +kernel

theorem step111512 : Forces 13 101 11 [1,0,4,0,6,10,2,7,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step111513 : Forces 13 101 11 [1,0,4,0,6,0,2,7,10,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step111514 : Forces 13 101 11 [1,0,4,0,6,0,2,7,0,10,5,3] [] Required := by
  refine priced 10003 [(667,p 0xc98940c49c99062911c83162882),(333,p 0xa92940949c890628b14830e1882)] ?_
  decide +kernel

theorem step59075 : Forces 13 101 10 [1,0,4,0,6,0,2,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step111509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step111510⟩, True.intro⟩, step111511⟩, True.intro⟩, step111512⟩, True.intro⟩, True.intro⟩, step111513⟩, step111514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27356 : Forces 13 101 9 [1,0,4,0,6,0,2,7,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step59075
  decide +kernel

theorem step12488 : Forces 13 101 8 [1,0,4,0,6,0,2,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27356
  decide +kernel

theorem step59076 : Forces 13 101 10 [1,0,4,0,6,0,2,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step178996 : Forces 13 101 12 [1,9,4,0,6,0,2,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178997 : Forces 13 101 12 [1,9,4,11,6,0,2,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step178998 : Forces 13 101 12 [1,9,4,0,6,11,2,0,7,0,5,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178999 : Forces 13 101 12 [1,9,4,0,6,0,2,11,7,0,5,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step179000 : Forces 13 101 12 [1,9,4,0,6,0,2,0,7,11,5,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111515 : Forces 13 101 11 [1,9,4,0,6,0,2,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step178996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178997⟩, True.intro⟩, step178998⟩, True.intro⟩, step178999⟩, True.intro⟩, step179000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59077 : Forces 13 101 10 [1,9,4,0,6,0,2,0,7,0,5,3] [] Required := by
  refine advance 0 2 ?_ step111515
  decide +kernel

theorem step59078 : Forces 13 101 10 [1,0,4,9,6,0,2,0,7,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step59079 : Forces 13 101 10 [1,0,4,0,6,9,2,0,7,0,5,3] [] Required := by
  refine priced 10002 [(313,p 0x193149325a0e250612828f1c83162882),(234,p 0x193149264a0e250610828f1c83162882),(859,p 0xc98a493250710830b14830e1882),(1094,p 0xa1082)] ?_
  decide +kernel

theorem step59080 : Forces 13 101 10 [1,0,4,0,6,0,2,9,7,0,5,3] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step59081 : Forces 13 101 10 [1,0,4,0,6,0,2,0,7,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27357 : Forces 13 101 9 [1,0,4,0,6,0,2,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step59076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59077⟩, True.intro⟩, step59078⟩, True.intro⟩, step59079⟩, True.intro⟩, step59080⟩, True.intro⟩, step59081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12489 : Forces 13 101 8 [1,0,4,0,6,0,2,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27357
  decide +kernel

theorem step59082 : Forces 13 101 10 [1,0,4,0,6,0,2,0,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step59083 : Forces 13 101 10 [1,9,4,0,6,0,2,0,0,7,5,3] [] Required := by
  refine priced 10000 [(833,p 0xba64a0e3c731458a41842082102),(834,p 0xaa2420e1cc6162106),(1666,p 0x2a89083873182108),(834,p 0x2689083873182108)] ?_
  decide +kernel

theorem step59084 : Forces 13 101 10 [1,0,4,9,6,0,2,0,0,7,5,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step59085 : Forces 13 101 10 [1,0,4,0,6,9,2,0,0,7,5,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step59086 : Forces 13 101 10 [1,0,4,0,6,0,2,9,0,7,5,3] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c990628f1c83162882),(1,p 0xa4a478c628b10830e1882),(1,p 0x94a4398c10840e1882)] ?_
  decide +kernel

theorem step59087 : Forces 13 101 10 [1,0,4,0,6,0,2,0,9,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27358 : Forces 13 101 9 [1,0,4,0,6,0,2,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step59082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59083⟩, True.intro⟩, step59084⟩, True.intro⟩, step59085⟩, True.intro⟩, step59086⟩, step59087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12490 : Forces 13 101 8 [1,0,4,0,6,0,2,0,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step27358
  decide +kernel

theorem step5577 : Forces 13 101 7 [1,0,4,0,6,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step12484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12485⟩, True.intro⟩, step12486⟩, True.intro⟩, step12487⟩, True.intro⟩, step12488⟩, step12489⟩, step12490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5578 : Forces 13 101 7 [1,0,4,0,0,6,2,0,0,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5579 : Forces 13 101 7 [1,0,4,0,0,0,2,6,0,0,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step12491 : Forces 13 101 8 [1,0,4,0,0,0,2,0,6,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step12492 : Forces 13 101 8 [1,7,4,0,0,0,2,0,6,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12493 : Forces 13 101 8 [1,0,4,7,0,0,2,0,6,0,5,3] [] Required := by
  refine priced 10002 [(285,p 0x32629264c41c9a239481ca3162882),(210,p 0x3262924c941c99e39481ca3162882),(241,p 0x3262924c941c89e294814a3122082),(525,p 0x3262924c941c89a294814a3122082),(241,p 0x2e52924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step59088 : Forces 13 101 10 [1,0,4,0,7,0,2,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179001 : Forces 13 101 12 [1,9,4,0,7,0,2,0,6,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179002 : Forces 13 101 12 [1,9,4,11,7,0,2,0,6,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step179003 : Forces 13 101 12 [1,9,4,0,7,11,2,0,6,0,5,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179004 : Forces 13 101 12 [1,9,4,0,7,0,2,11,6,0,5,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step179005 : Forces 13 101 12 [1,9,4,0,7,0,2,0,6,11,5,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111516 : Forces 13 101 11 [1,9,4,0,7,0,2,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step179001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179002⟩, True.intro⟩, step179003⟩, True.intro⟩, step179004⟩, True.intro⟩, step179005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59089 : Forces 13 101 10 [1,9,4,0,7,0,2,0,6,0,5,3] [] Required := by
  refine advance 0 2 ?_ step111516
  decide +kernel

theorem step59090 : Forces 13 101 10 [1,0,4,9,7,0,2,0,6,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step59091 : Forces 13 101 10 [1,0,4,0,7,9,2,0,6,0,5,3] [] Required := by
  refine priced 10002 [(313,p 0x193149325a0e250612828f1c83162882),(234,p 0x193149264a0e250610828f1c83162882),(859,p 0xc98a493250710830b14830e1882),(1094,p 0xa1082)] ?_
  decide +kernel

theorem step59092 : Forces 13 101 10 [1,0,4,0,7,0,2,9,6,0,5,3] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step59093 : Forces 13 101 10 [1,0,4,0,7,0,2,0,6,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27359 : Forces 13 101 9 [1,0,4,0,7,0,2,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step59088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59089⟩, True.intro⟩, step59090⟩, True.intro⟩, step59091⟩, True.intro⟩, step59092⟩, True.intro⟩, step59093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12494 : Forces 13 101 8 [1,0,4,0,7,0,2,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step27359
  decide +kernel

theorem step12495 : Forces 13 101 8 [1,0,4,0,0,7,2,0,6,0,5,3] [] Required := by
  refine priced 10001 [(714,p 0x3262924c941c4a0c3cf1483122082),(357,p 0x3262924c941c4a0c3cb1483122082),(715,p 0x325a924c941c420c3cb10830e1882),(357,p 0x14a50a1082)] ?_
  decide +kernel

theorem step12496 : Forces 13 101 8 [1,0,4,0,0,0,2,7,6,0,5,3] [] Required := by
  refine priced 5000 [(254,p 0x326292314818a3954cf1c83162882),(117,p 0x326292314818a39344b1483162882),(293,p 0x14a5112c910830e1882),(215,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step12497 : Forces 13 101 8 [1,0,4,0,0,0,2,0,6,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step5580 : Forces 13 101 7 [1,0,4,0,0,0,2,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step12491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12492⟩, True.intro⟩, step12493⟩, step12494⟩, step12495⟩, True.intro⟩, step12496⟩, True.intro⟩, step12497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5581 : Forces 13 101 7 [1,0,4,0,0,0,2,0,0,6,5,3] [] Required := by
  refine priced 10000 [(392,p 0x32c98839344f1c83162882),(294,p 0x3299283913cb1483122082),(294,p 0x3299283913cb14830e1882),(393,p 0x2a890838f3cb10830e1882),(588,p 0x26890838f2c910830e1882)] ?_
  decide +kernel

theorem step2116 : Forces 13 101 6 [1,0,4,0,0,0,2,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step5574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5575⟩, True.intro⟩, step5576⟩, step5577⟩, step5578⟩, True.intro⟩, step5579⟩, step5580⟩, step5581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2117 : Forces 13 101 6 [1,0,0,4,0,0,2,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c9283934472905962882),(1,p 0x32cb299283913c62904922082),(1,p 0x32ca6990838f34529038e1882)] ?_
  decide +kernel

end Pure13L101
