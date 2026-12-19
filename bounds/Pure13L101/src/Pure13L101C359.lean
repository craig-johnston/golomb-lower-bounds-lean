import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step634 : Forces 13 101 5 [1,0,0,0,0,0,2,0,3,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2c98a49925072689e5962882),(1,p 0xcb2c98a49325072279a4922082),(1,p 0x32c98a51321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step635 : Forces 13 101 5 [1,4,0,0,0,0,2,0,3,0,0,0] [] Required := by
  refine priced 10001 [(714,p 0x65964c524b94839344f2c518828c2),(715,p 0x65964b52499083913cb24418818c2),(1428,p 0x325ad6),(3572,p 0x6318)] ?_
  decide +kernel

theorem step636 : Forces 13 101 5 [1,0,4,0,0,0,2,0,3,0,0,0] [] Required := by
  refine priced 10 [(1,p 0x65964c52499283913cb1483122082),(1,p 0x65964a52499283913cb14830e1882)] ?_
  decide +kernel

theorem step637 : Forces 13 101 5 [1,0,0,4,0,0,2,0,3,0,0,0] [] Required := by
  refine priced 10002 [(376,p 0x65964c524c9683934482906962882),(93,p 0x65964c524c9683934482905962882),(329,p 0x65964c52499283913c72905922082),(376,p 0x65964c52499283913c62904922082),(141,p 0x1964c528890838f2c52904922082),(93,p 0x1964b528421018c60a1082),(282,p 0x192d6b0a1082),(423,p 0x64b5ac1084)] ?_
  decide +kernel

theorem step638 : Forces 13 101 5 [1,0,0,0,4,0,2,0,3,0,0,0] [] Required := by
  refine priced 10002 [(273,p 0x65964c524c98839324c51e79e3882),(318,p 0x65964c524b96839324c51e5962882),(45,p 0x65964c524992838f1cc51e5962882),(546,p 0x65964c524992838f1cc51648e1882),(363,p 0x19316b1238a1082),(91,p 0x64b5ac38a1082),(364,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step639 : Forces 13 101 5 [1,0,0,0,0,4,2,0,3,0,0,0] [] Required := by
  refine priced 10002 [(238,p 0x65964c524c94838a41899e69a3082),(119,p 0x65964c524c92838941899e69a3082),(595,p 0x65964c524a92838941879a4922082),(238,p 0x65964c524992838841879a4922082),(120,p 0xcb2c98a48942079a38e1882),(119,p 0xc98b58629438a1082),(238,p 0x64c5ac38a1082),(119,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step640 : Forces 13 101 5 [1,0,0,0,0,0,2,4,3,0,0,0] [] Required := by
  refine priced 10005 [(39,p 0x65964c524629031472e99e5962882),(827,p 0x32cb2629231482689e5962882),(38,p 0x32cb2629231482689a5922082),(138,p 0x32cb2629231482689a4922082),(48,p 0x32cb262923148266924922082),(56,p 0x19316b2269238e1882),(219,p 0xc98b58631838e1882)] ?_
  decide +kernel

theorem step641 : Forces 13 101 5 [1,0,0,0,0,0,2,0,3,4,0,0] [] Required := by
  refine priced 10000 [(312,p 0x659316a18b49931072a99e79a3082),(147,p 0x659316a18b49729071e79a4922082),(607,p 0x659316a18b49525071e79a4922082),(148,p 0x659316a18b49525071e79a48e1882),(147,p 0x1964c5a862d229081e79648e1882),(74,p 0x1964c5a85ad221081e69238e1882),(6,p 0xc96b58529438e1882),(62,p 0x325ad614a50a1082),(6,p 0x631814a50a1082),(360,p 0x318c0a1082)] ?_
  decide +kernel

theorem step642 : Forces 13 101 5 [1,0,0,0,0,0,2,0,3,0,4,0] [] Required := by
  refine priced 10000 [(465,p 0x64c62cc98a4972d072699e6962882),(116,p 0x64c62cc98a49325072679a5922082),(117,p 0x64c62cc98a49325072279a5922082),(232,p 0x64c62cc98a49325072279a4922082),(117,p 0x64c62cc98a4932507227964922082),(116,p 0x64c62cc98a49325071e7964922082),(232,p 0x64c62cc96a49325071e79648e1882),(582,p 0x318c0a1082)] ?_
  decide +kernel

theorem step2052 : Forces 13 101 6 [1,0,0,0,0,0,2,0,3,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32c98a49925072689e5962882),(1,p 0x32c98a49325072279a4922082),(1,p 0xc98a51321071e69638e1882)] ?_
  decide +kernel

theorem step12351 : Forces 13 101 8 [1,5,0,0,0,0,2,0,3,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12352 : Forces 13 101 8 [1,5,7,0,0,0,2,0,3,0,0,4] [] Required := by
  refine priced 10002 [(588,p 0xcb2629254a41c9a278a41852082902),(785,p 0xcb262924c941c89e58841842082102),(196,p 0xcae52924c941c79e2108),(392,p 0xb5ac294a)] ?_
  decide +kernel

theorem step12353 : Forces 13 101 8 [1,5,0,7,0,0,2,0,3,0,0,4] [] Required := by
  refine priced 10002 [(76,p 0xcb2629264c41c9a239482c518828c2),(227,p 0xcb2629254a41c9a239482c518828c2),(455,p 0xcb2629254a41c99e39482c518828c2),(227,p 0xcb2629254a41c99e394824418820c2),(303,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step12354 : Forces 13 101 8 [1,5,0,0,7,0,2,0,3,0,0,4] [] Required := by
  refine priced 9998 [(769,p 0xcb2629254a41c990628f2c518828c2),(385,p 0xcb262924c941c78e628b24318818c2),(384,p 0xcb252924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step12355 : Forces 13 101 8 [1,5,0,0,0,7,2,0,3,0,0,4] [] Required := by
  refine priced 10000 [(102,p 0xcb2629264c41c620c5533c718838c2),(40,p 0xcb2629264a41c520c4cf3c618830c2),(163,p 0xcb262924c941c4a0c3cf24418820c2),(1077,p 0xcb262924c941c4a0c3cd24418820c2),(488,p 0xc94a50629418c6),(20,p 0x18b58529418c6)] ?_
  decide +kernel

theorem step12356 : Forces 13 101 8 [1,5,0,0,0,0,2,7,3,0,0,4] [] Required := by
  refine priced 9999 [(465,p 0xcb26292314816a3954cf2c518828c2),(465,p 0x659314918a41344f2c518828c2),(233,p 0xc94a5112c91c318818c2)] ?_
  decide +kernel

theorem step12357 : Forces 13 101 8 [1,5,0,0,0,0,2,0,3,7,0,4] [] Required := by
  refine priced 9997 [(77,p 0xc98b50c5a4c9883954cf2c518828c2),(461,p 0xc98b50c5a4a94839344f2c518828c2),(77,p 0xc98b50c5a4a9483913cd2c418820c2),(385,p 0xc98b50c5a499283913cd24418820c2),(77,p 0xc98b50c5a499283913cb24418820c2),(461,p 0xc98b50b5a4992838f3cb24318818c2)] ?_
  decide +kernel

theorem step27019 : Forces 13 101 9 [1,5,0,0,0,0,2,0,3,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27020 : Forces 13 101 9 [1,5,8,0,0,0,2,0,3,0,7,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c99e58a41842082102)] ?_
  decide +kernel

theorem step27021 : Forces 13 101 9 [1,5,0,8,0,0,2,0,3,0,7,4] [] Required := by
  refine priced 10000 [(333,p 0x3262925cb41c9a239482c518828c2),(334,p 0x32629254a41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step58611 : Forces 13 101 10 [1,5,0,0,8,0,2,0,3,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110942 : Forces 13 101 11 [1,5,9,0,8,0,2,0,3,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step110943 : Forces 13 101 11 [1,5,9,10,8,0,2,0,3,0,7,4] [] Required := by
  refine priced 122 [(7,p 0x32629264a41c99262873103186),(1,p 0x19314932520e4483143988),(2,p 0x193149264a0e3c73143988),(5,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step355831 : Forces 13 101 14 [1,5,9,0,8,10,2,0,3,0,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step355832 : Forces 13 101 14 [1,5,9,13,8,10,2,0,3,0,7,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step355833 : Forces 13 101 14 [1,5,9,0,8,10,2,13,3,0,7,4] [] Required := by
  refine collision 4 6 6 9 18 ?_
  decide +kernel

theorem step355834 : Forces 13 101 14 [1,5,9,0,8,10,2,0,3,13,7,4] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step266083 : Forces 13 101 13 [1,5,9,0,8,10,2,0,3,0,7,4] [] Required := by
  refine splitGap ?_ step355831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355833⟩, True.intro⟩, step355834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178161 : Forces 13 101 12 [1,5,9,0,8,10,2,0,3,0,7,4] [] Required := by
  refine advance 5 7 ?_ step266083
  decide +kernel

theorem step110944 : Forces 13 101 11 [1,5,9,0,8,10,2,0,3,0,7,4] [] Required := by
  refine advance 10 12 ?_ step178161
  decide +kernel

theorem step110945 : Forces 13 101 11 [1,5,9,0,8,0,2,10,3,0,7,4] [] Required := by
  refine collision 0 3 6 9 15 ?_
  decide +kernel

theorem step110946 : Forces 13 101 11 [1,5,9,0,8,0,2,0,3,10,7,4] [] Required := by
  refine priced 10000 [(588,p 0x2e520e44831478a41852082902),(588,p 0x992838f1cc51a2106),(589,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step58612 : Forces 13 101 10 [1,5,9,0,8,0,2,0,3,0,7,4] [] Required := by
  refine splitGap ?_ step110942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110943⟩, True.intro⟩, step110944⟩, True.intro⟩, step110945⟩, True.intro⟩, step110946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58613 : Forces 13 101 10 [1,5,0,9,8,0,2,0,3,0,7,4] [] Required := by
  refine priced 9996 [(121,p 0x19314932620e64a31449883c718838c2),(303,p 0x1931492e5a0e4c831439882c518828c2),(606,p 0x1931492a520e44731439882c518828c2),(182,p 0xa528398c)] ?_
  decide +kernel

theorem step58614 : Forces 13 101 10 [1,5,0,0,8,9,2,0,3,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58615 : Forces 13 101 10 [1,5,0,0,8,0,2,9,3,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58616 : Forces 13 101 10 [1,5,0,0,8,0,2,0,3,9,7,4] [] Required := by
  refine priced 50 [(1,p 0x64c41c992628f2c518828c2),(3,p 0x54a41c890628f2c518828c2),(2,p 0x4c941c78e628b24318818c2),(2,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27022 : Forces 13 101 9 [1,5,0,0,8,0,2,0,3,0,7,4] [] Required := by
  refine splitGap ?_ step58611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58612⟩, step58613⟩, True.intro⟩, step58614⟩, True.intro⟩, step58615⟩, True.intro⟩, step58616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27023 : Forces 13 101 9 [1,5,0,0,0,8,2,0,3,0,7,4] [] Required := by
  refine priced 10002 [(714,p 0x32629254a41c4a0c44f2c418820c2),(715,p 0x3262924c941c420c3cd24418820c2),(714,p 0x529418c6)] ?_
  decide +kernel

theorem step27024 : Forces 13 101 9 [1,5,0,0,0,0,2,8,3,0,7,4] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27025 : Forces 13 101 9 [1,5,0,0,0,0,2,0,3,8,7,4] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step12358 : Forces 13 101 8 [1,5,0,0,0,0,2,0,3,0,7,4] [] Required := by
  refine splitGap ?_ step27019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27020⟩, step27021⟩, step27022⟩, step27023⟩, True.intro⟩, step27024⟩, True.intro⟩, step27025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5465 : Forces 13 101 7 [1,5,0,0,0,0,2,0,3,0,0,4] [] Required := by
  refine splitGap ?_ step12351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12352⟩, step12353⟩, step12354⟩, step12355⟩, True.intro⟩, step12356⟩, True.intro⟩, step12357⟩, step12358⟩, True.intro⟩
  decide +kernel

theorem step2053 : Forces 13 101 6 [1,5,0,0,0,0,2,0,3,0,0,4] [] Required := by
  refine advance 0 2 ?_ step5465
  decide +kernel

theorem step2054 : Forces 13 101 6 [1,0,5,0,0,0,2,0,3,0,0,4] [] Required := by
  refine priced 6 [(1,p 0x1964c52499283933cb1483122082)] ?_
  decide +kernel

theorem step2055 : Forces 13 101 6 [1,0,0,5,0,0,2,0,3,0,0,4] [] Required := by
  refine priced 10000 [(1111,p 0x1964c524b9483933c72905962882),(556,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2056 : Forces 13 101 6 [1,0,0,0,5,0,2,0,3,0,0,4] [] Required := by
  refine priced 9996 [(169,p 0x1964c524c98839528c52279e3882),(113,p 0x1964c524c98839324c51e6962882),(339,p 0x1964c524b94839320c51e6962882),(537,p 0x1964c524992838f1cc51658e1882),(254,p 0xb5ac38a1082),(848,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2057 : Forces 13 101 6 [1,0,0,0,0,5,2,0,3,0,0,4] [] Required := by
  refine priced 250 [(4,p 0x1964c524c98838c418ba679e3882),(3,p 0x1964c524c98838c418a9e79e3882),(2,p 0x1964c524992838941879a4922082),(18,p 0x1964c524992838841879a4922082),(2,p 0x1964c52499283884187964922082),(2,p 0xc94a50629438a1082),(11,p 0xc5ac38a1082),(2,p 0x316b0a1082)] ?_
  decide +kernel

theorem step2058 : Forces 13 101 6 [1,0,0,0,0,0,2,5,3,0,0,4] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462902d472a9a669a3082),(148,p 0x1964c524629029472699a6962882),(297,p 0x1964c524629029472689a5962882),(148,p 0xcb2629231482689a5962882),(370,p 0xcb2629231482689a5922082),(222,p 0x316b1a59238e1882),(371,p 0x316b1a59238a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step2059 : Forces 13 101 6 [1,0,0,0,0,0,2,0,3,5,0,4] [] Required := by
  refine priced 9996 [(120,p 0x19316a18b49931072eaa679e3882),(392,p 0x19316a18b49529072279a5922082),(90,p 0x19316a18b49529072279a4922082),(121,p 0x19316a18b49525072279a4922082),(241,p 0x19316a18b49325072279a4922082),(391,p 0x19316a18b49325071e7964922082),(91,p 0x19316a18b49325071e79638e1882),(120,p 0x19316a18b49325071e79638a1082)] ?_
  decide +kernel

theorem step5466 : Forces 13 101 7 [1,0,0,0,0,0,2,0,3,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step27026 : Forces 13 101 9 [1,6,0,0,0,0,2,0,3,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27027 : Forces 13 101 9 [1,6,8,0,0,0,2,0,3,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c99e58a41842082102)] ?_
  decide +kernel

theorem step27028 : Forces 13 101 9 [1,6,0,8,0,0,2,0,3,0,5,4] [] Required := by
  refine priced 10000 [(333,p 0x3262925cb41c9a239482c518828c2),(334,p 0x32629254a41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step110947 : Forces 13 101 11 [1,6,0,0,8,0,2,0,3,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178162 : Forces 13 101 12 [1,6,10,0,8,0,2,0,3,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178163 : Forces 13 101 12 [1,6,10,11,8,0,2,0,3,0,5,4] [] Required := by
  refine priced 10000 [(317,p 0x32629264c41c99262873103186),(477,p 0x193149264a0e4c83143988),(555,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step266084 : Forces 13 101 13 [1,6,10,0,8,11,2,0,3,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step266085 : Forces 13 101 13 [1,6,10,12,8,11,2,0,3,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step266086 : Forces 13 101 13 [1,6,10,0,8,11,2,12,3,0,5,4] [] Required := by
  refine collision 0 3 6 9 17 ?_
  decide +kernel

theorem step266087 : Forces 13 101 13 [1,6,10,0,8,11,2,0,3,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step178164 : Forces 13 101 12 [1,6,10,0,8,11,2,0,3,0,5,4] [] Required := by
  refine splitGap ?_ step266084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266086⟩, True.intro⟩, step266087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178165 : Forces 13 101 12 [1,6,10,0,8,0,2,11,3,0,5,4] [] Required := by
  refine collision 1 3 6 9 16 ?_
  decide +kernel

theorem step178166 : Forces 13 101 12 [1,6,10,0,8,0,2,0,3,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step110948 : Forces 13 101 11 [1,6,10,0,8,0,2,0,3,0,5,4] [] Required := by
  refine splitGap ?_ step178162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178163⟩, True.intro⟩, step178164⟩, True.intro⟩, step178165⟩, True.intro⟩, step178166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110949 : Forces 13 101 11 [1,6,0,10,8,0,2,0,3,0,5,4] [] Required := by
  refine priced 10003 [(426,p 0x1931492e520e4c831439882c518828c2),(425,p 0x1931492a520e4c731439882c518828c2),(213,p 0x1931492a4a0e4c731439882c418820c2),(213,p 0x193149264a0e3c7314318824318818c2)] ?_
  decide +kernel

theorem step178167 : Forces 13 101 12 [1,6,0,0,8,10,2,0,3,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step178168 : Forces 13 101 12 [1,6,11,0,8,10,2,0,3,0,5,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step178169 : Forces 13 101 12 [1,6,0,11,8,10,2,0,3,0,5,4] [] Required := by
  refine priced 9999 [(103,p 0xc98a499310718830c4144a083c718838c2),(153,p 0xc98a49931071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step178170 : Forces 13 101 12 [1,6,0,0,8,10,2,11,3,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step178171 : Forces 13 101 12 [1,6,0,0,8,10,2,0,3,11,5,4] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step110950 : Forces 13 101 11 [1,6,0,0,8,10,2,0,3,0,5,4] [] Required := by
  refine splitGap ?_ step178167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178168⟩, step178169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178170⟩, True.intro⟩, step178171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110951 : Forces 13 101 11 [1,6,0,0,8,0,2,10,3,0,5,4] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step110952 : Forces 13 101 11 [1,6,0,0,8,0,2,0,3,10,5,4] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step58617 : Forces 13 101 10 [1,6,0,0,8,0,2,0,3,0,5,4] [] Required := by
  refine splitGap ?_ step110947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110948⟩, step110949⟩, True.intro⟩, step110950⟩, True.intro⟩, step110951⟩, True.intro⟩, step110952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27029 : Forces 13 101 9 [1,6,0,0,8,0,2,0,3,0,5,4] [] Required := by
  refine advance 10 12 ?_ step58617
  decide +kernel

theorem step27030 : Forces 13 101 9 [1,6,0,0,0,8,2,0,3,0,5,4] [] Required := by
  refine priced 10002 [(714,p 0x32629254a41c4a0c44f2c418820c2),(715,p 0x3262924c941c420c3cd24418820c2),(714,p 0x529418c6)] ?_
  decide +kernel

theorem step27031 : Forces 13 101 9 [1,6,0,0,0,0,2,8,3,0,5,4] [] Required := by
  refine priced 10000 [(672,p 0x326292314818a3954d134518828c2),(168,p 0xc94a4933cb24418820c2),(84,p 0x14a5112c924318818c2),(421,p 0x52942c924318818c2),(84,p 0x52942c91c318818c2)] ?_
  decide +kernel

theorem step27032 : Forces 13 101 9 [1,6,0,0,0,0,2,0,3,8,5,4] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12359 : Forces 13 101 8 [1,6,0,0,0,0,2,0,3,0,5,4] [] Required := by
  refine splitGap ?_ step27026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27027⟩, step27028⟩, step27029⟩, step27030⟩, True.intro⟩, step27031⟩, True.intro⟩, step27032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5467 : Forces 13 101 7 [1,6,0,0,0,0,2,0,3,0,5,4] [] Required := by
  refine advance 0 2 ?_ step12359
  decide +kernel

theorem step5468 : Forces 13 101 7 [1,0,6,0,0,0,2,0,3,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x64c52499283933cb1483122082)] ?_
  decide +kernel

theorem step5469 : Forces 13 101 7 [1,0,0,6,0,0,2,0,3,0,5,4] [] Required := by
  refine priced 16 [(1,p 0x64c524b9483933c72905962882),(1,p 0x64c524a9283933c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step5470 : Forces 13 101 7 [1,0,0,0,6,0,2,0,3,0,5,4] [] Required := by
  refine priced 10000 [(208,p 0x64c524c98839324c51e7962882),(417,p 0x64c524b94839324c51e7962882),(625,p 0x64c524992838f1cc51658e1882)] ?_
  decide +kernel

theorem step5471 : Forces 13 101 7 [1,0,0,0,0,6,2,0,3,0,5,4] [] Required := by
  refine priced 50 [(2,p 0x64c524a92838941889e5922082),(4,p 0x64c524992838941879a4922082),(1,p 0x64c524992838841879a4922082),(1,p 0x64c524992838841879a48e1882),(2,p 0x629438a1082)] ?_
  decide +kernel

theorem step5472 : Forces 13 101 7 [1,0,0,0,0,0,2,6,3,0,5,4] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step5473 : Forces 13 101 7 [1,0,0,0,0,0,2,0,3,6,5,4] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step2060 : Forces 13 101 6 [1,0,0,0,0,0,2,0,3,0,5,4] [] Required := by
  refine splitGap ?_ step5466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5467⟩, step5468⟩, step5469⟩, step5470⟩, step5471⟩, True.intro⟩, step5472⟩, True.intro⟩, step5473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step643 : Forces 13 101 5 [1,0,0,0,0,0,2,0,3,0,0,4] [] Required := by
  refine splitGap ?_ step2052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2053⟩, step2054⟩, step2055⟩, step2056⟩, step2057⟩, True.intro⟩, step2058⟩, True.intro⟩, step2059⟩, step2060⟩, True.intro⟩
  decide +kernel

theorem step132 : Forces 13 101 4 [1,0,0,0,0,0,2,0,3,0,0,0] [] Required := by
  refine splitGap ?_ step634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step635⟩, step636⟩, step637⟩, step638⟩, step639⟩, True.intro⟩, step640⟩, True.intro⟩, step641⟩, step642⟩, step643⟩
  decide +kernel

theorem step644 : Forces 13 101 5 [1,0,0,0,0,0,2,0,0,3,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb262d465925072689e5962882),(1,p 0xcb262d465325072279a4922082),(1,p 0xcb262d44d321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step645 : Forces 13 101 5 [1,4,0,0,0,0,2,0,0,3,0,0] [] Required := by
  refine priced 10001 [(714,p 0x659316a32b94839344f2c518828c2),(715,p 0x659316a2e99083913cb24418818c2),(1428,p 0x325ad6),(3572,p 0x6318)] ?_
  decide +kernel

theorem step646 : Forces 13 101 5 [1,0,4,0,0,0,2,0,0,3,0,0] [] Required := by
  refine priced 10000 [(48,p 0x659316a32c9683954d120831a3082),(104,p 0x659316a32c9683954cf1c831a3082),(48,p 0x659316a32c96839544f1c831a3082),(19,p 0x659316a32c96839144f1c83162882),(200,p 0x659316a32c96839144d1883162882),(200,p 0x659316a32c94839144d1883162882),(19,p 0x659316a32b94839144d1883162882),(19,p 0x659316a32b9083913cd1483162882),(57,p 0x659316a32b9083913cb1483122082),(38,p 0x659316a32a9083913cb1483122082),(19,p 0x659316a2aa90839134b1483122082),(915,p 0x659316a2a890838f34910830e1882)] ?_
  decide +kernel

theorem step647 : Forces 13 101 5 [1,0,0,4,0,0,2,0,0,3,0,0] [] Required := by
  refine priced 10002 [(376,p 0x659316a32c9683934482906962882),(93,p 0x659316a32c9683934482905962882),(329,p 0x659316a3299283913c72905922082),(376,p 0x659316a3299283913c62904922082),(141,p 0x659316a26890838f2c52904922082),(93,p 0x1964b5a8421018c60a1082),(282,p 0x192d6b0a1082),(423,p 0x64b5ac1084)] ?_
  decide +kernel

theorem step648 : Forces 13 101 5 [1,0,0,0,4,0,2,0,0,3,0,0] [] Required := by
  refine priced 9999 [(563,p 0x659316a32c94839120c51e6962882),(188,p 0x659316a32c94839120c51e5962882),(47,p 0x659316a2e990838f1cc51a38e1882),(610,p 0x659316a2a990838f1cc51638e1882),(47,p 0x659316a2a890838f1cc51638e1882),(141,p 0x659316a2a890838d18c51638e1882),(47,p 0x1964c5a8a90840d18c51638e1882),(94,p 0xcb262d421081a318a10840a1082),(117,p 0x318c0a1082)] ?_
  decide +kernel

theorem step649 : Forces 13 101 5 [1,0,0,0,0,4,2,0,0,3,0,0] [] Required := by
  refine priced 10 [(1,p 0x659316a2ea90838841879a4922082),(1,p 0x659316a2ea90838841879a48e1882)] ?_
  decide +kernel

theorem step650 : Forces 13 101 5 [1,0,0,0,0,0,2,4,0,3,0,0] [] Required := by
  refine priced 10002 [(246,p 0x659316a3262503127269a25962882),(529,p 0x659316a325a502d27268a25962882),(17,p 0x659316a264a502527227964922082),(106,p 0x659316a264a5025272279648e1882),(17,p 0x659316a264a5025272259648e1882),(317,p 0xcb262d425292259248e1882),(388,p 0x19316b1a59238e1882),(193,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step651 : Forces 13 101 5 [1,0,0,0,0,0,2,0,4,3,0,0] [] Required := by
  refine priced 10000 [(312,p 0x659316a18b49931072a99e79a3082),(147,p 0x659316a18b49729071e79a4922082),(607,p 0x659316a18b49525071e79a4922082),(148,p 0x659316a18b49525071e79a48e1882),(147,p 0x1964c5a862d229081e79648e1882),(74,p 0x1964c5a85ad221081e69238e1882),(6,p 0xc96b58529438e1882),(62,p 0x325ad614a50a1082),(6,p 0x631814a50a1082),(360,p 0x318c0a1082)] ?_
  decide +kernel

theorem step652 : Forces 13 101 5 [1,0,0,0,0,0,2,0,0,3,4,0] [] Required := by
  refine priced 10005 [(313,p 0x64c62c631465931072a89e7962882),(156,p 0x64c62c631465729072279a5922082),(625,p 0x64c62c631465121071e79648e1882),(469,p 0x64c62c63145d121071e59648e1882),(312,p 0x64c62c63144d121071e59638a1082),(469,p 0x19318b18c51121071e59638a1082),(312,p 0x19318b18c51121071a59238a1082)] ?_
  decide +kernel

theorem step2061 : Forces 13 101 6 [1,0,0,0,0,0,2,0,0,3,0,4] [5] Required := by
  refine priced 18 [(1,p 0x3262d465925072689e5962882),(1,p 0x3262d465325072279a4922082),(1,p 0x3262d44d321071e69638e1882)] ?_
  decide +kernel

theorem step12360 : Forces 13 101 8 [1,5,0,0,0,0,2,0,0,3,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12361 : Forces 13 101 8 [1,5,7,0,0,0,2,0,0,3,0,4] [] Required := by
  refine priced 10000 [(588,p 0xc98b51954a41c9a278a41852082902),(294,p 0xc98b51954a41c8a278a41852082902),(1177,p 0xc98b51544841c7962108)] ?_
  decide +kernel

theorem step27033 : Forces 13 101 9 [1,5,0,7,0,0,2,0,0,3,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step27034 : Forces 13 101 9 [1,5,8,7,0,0,2,0,0,3,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step27035 : Forces 13 101 9 [1,5,0,7,8,0,2,0,0,3,0,4] [] Required := by
  refine priced 10000 [(435,p 0x64c5a8caa520e44831439882c518828c2),(435,p 0x64c5a8caa520e44831439882c418820c2),(362,p 0x64c5a8caa520e44731439882c418820c2),(72,p 0x64c5a8aa2420e44731439882c418820c2)] ?_
  decide +kernel

theorem step27036 : Forces 13 101 9 [1,5,0,7,0,8,2,0,0,3,0,4] [] Required := by
  refine priced 10000 [(769,p 0x64c5a8caa520e210622394824418820c2),(257,p 0x64c5a8ca64a0e21061e394824418820c2),(128,p 0x64c5a8ca64a0e21061e314824418820c2),(256,p 0x64c5a8ba2420e21061e314824418820c2),(385,p 0x64c5a8aa2420e21061a294824318818c2)] ?_
  decide +kernel

theorem step27037 : Forces 13 101 9 [1,5,0,7,0,0,2,8,0,3,0,4] [] Required := by
  refine priced 9999 [(288,p 0x64c5a8c98940c49caa2414834518828c2),(577,p 0x64c5a8c96940a49c8a239482c518828c2),(385,p 0x3262d4292922294a24318818c2),(385,p 0x3262d43c529418c6)] ?_
  decide +kernel

theorem step27038 : Forces 13 101 9 [1,5,0,7,0,0,2,0,8,3,0,4] [] Required := by
  refine priced 9998 [(59,p 0x64c5a862d264c41ccae51483c718838c2),(355,p 0x64c5a862d264b41c89e39482c518828c2),(59,p 0x64c5a862d254a41c89e394824418820c2),(888,p 0x64c5a862d24c941c89e314824418820c2),(59,p 0x64c5a862d24c941c89e314824318818c2)] ?_
  decide +kernel

theorem step58618 : Forces 13 101 10 [1,5,0,7,0,0,2,0,0,3,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step58619 : Forces 13 101 10 [1,5,9,7,0,0,2,0,0,3,8,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step58620 : Forces 13 101 10 [1,5,0,7,9,0,2,0,0,3,8,4] [] Required := by
  refine priced 16 [(1,p 0xcaa520e44831439882c518828c2),(1,p 0xcaa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step58621 : Forces 13 101 10 [1,5,0,7,0,9,2,0,0,3,8,4] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step58622 : Forces 13 101 10 [1,5,0,7,0,0,2,9,0,3,8,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step58623 : Forces 13 101 10 [1,5,0,7,0,0,2,0,9,3,8,4] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step27039 : Forces 13 101 9 [1,5,0,7,0,0,2,0,0,3,8,4] [] Required := by
  refine splitGap ?_ step58618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58619⟩, True.intro⟩, step58620⟩, step58621⟩, True.intro⟩, step58622⟩, step58623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12362 : Forces 13 101 8 [1,5,0,7,0,0,2,0,0,3,0,4] [] Required := by
  refine splitGap ?_ step27033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27034⟩, True.intro⟩, step27035⟩, step27036⟩, True.intro⟩, step27037⟩, step27038⟩, True.intro⟩, step27039⟩, True.intro⟩
  decide +kernel

theorem step12363 : Forces 13 101 8 [1,5,0,0,7,0,2,0,0,3,0,4] [] Required := by
  refine priced 10000 [(833,p 0xc98b5195cb41c890628f2c518828c2),(834,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12364 : Forces 13 101 8 [1,5,0,0,0,7,2,0,0,3,0,4] [] Required := by
  refine priced 10000 [(147,p 0xc98b5195cb41c520c44f2c418820c2),(441,p 0xc98b51954a41c420c44f2c418820c2),(588,p 0xc98b5194c941c420c3cd24418820c2),(589,p 0xc98b51544841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step12365 : Forces 13 101 8 [1,5,0,0,0,0,2,7,0,3,0,4] [] Required := by
  refine priced 10003 [(25,p 0xc98b519312818939545144718838c2),(492,p 0xc98b51931281893954512c518828c2),(345,p 0xc98b519292814939144f2c518828c2),(690,p 0xc98b50f2c91c318818c2)] ?_
  decide +kernel

theorem step12366 : Forces 13 101 8 [1,5,0,0,0,0,2,0,7,3,0,4] [] Required := by
  refine priced 10002 [(39,p 0xc98b50c5a4c9883975513c718838c2),(271,p 0xc98b50c5a4c98839544f2c518828c2),(233,p 0xc98b50c5a4a9483913cf2c518828c2),(426,p 0xc98b50c5a499283913cd24418820c2),(581,p 0xc98b50b5a4990838f3cb24318818c2)] ?_
  decide +kernel

theorem step27040 : Forces 13 101 9 [1,5,0,0,0,0,2,0,0,3,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27041 : Forces 13 101 9 [1,5,8,0,0,0,2,0,0,3,7,4] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step58624 : Forces 13 101 10 [1,5,0,8,0,0,2,0,0,3,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step58625 : Forces 13 101 10 [1,5,9,8,0,0,2,0,0,3,7,4] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step58626 : Forces 13 101 10 [1,5,0,8,9,0,2,0,0,3,7,4] [] Required := by
  refine priced 10 [(1,p 0xcaa520e44831439882c518828c2),(1,p 0x2a890838731818c6)] ?_
  decide +kernel

theorem step58627 : Forces 13 101 10 [1,5,0,8,0,9,2,0,0,3,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58628 : Forces 13 101 10 [1,5,0,8,0,0,2,9,0,3,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step58629 : Forces 13 101 10 [1,5,0,8,0,0,2,0,9,3,7,4] [] Required := by
  refine priced 10003 [(476,p 0x5cb41c89e39482c518828c2),(953,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step27042 : Forces 13 101 9 [1,5,0,8,0,0,2,0,0,3,7,4] [] Required := by
  refine splitGap ?_ step58624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58625⟩, True.intro⟩, step58626⟩, step58627⟩, True.intro⟩, step58628⟩, step58629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27043 : Forces 13 101 9 [1,5,0,0,8,0,2,0,0,3,7,4] [] Required := by
  refine priced 10000 [(833,p 0x195cb41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27044 : Forces 13 101 9 [1,5,0,0,0,8,2,0,0,3,7,4] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step27045 : Forces 13 101 9 [1,5,0,0,0,0,2,8,0,3,7,4] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step27046 : Forces 13 101 9 [1,5,0,0,0,0,2,0,8,3,7,4] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step12367 : Forces 13 101 8 [1,5,0,0,0,0,2,0,0,3,7,4] [] Required := by
  refine splitGap ?_ step27040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27041⟩, step27042⟩, step27043⟩, step27044⟩, True.intro⟩, step27045⟩, step27046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5474 : Forces 13 101 7 [1,5,0,0,0,0,2,0,0,3,0,4] [] Required := by
  refine splitGap ?_ step12360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12361⟩, step12362⟩, step12363⟩, step12364⟩, True.intro⟩, step12365⟩, step12366⟩, True.intro⟩, step12367⟩, True.intro⟩
  decide +kernel

theorem step2062 : Forces 13 101 6 [1,5,0,0,0,0,2,0,0,3,0,4] [] Required := by
  refine advance 0 2 ?_ step5474
  decide +kernel

theorem step2063 : Forces 13 101 6 [1,0,5,0,0,0,2,0,0,3,0,4] [] Required := by
  refine priced 9999 [(323,p 0x19316a32c96839344f1c83162882),(322,p 0x19316a32b94839144d1883162882),(161,p 0x19316a32a94839144b1483122082),(968,p 0x19316a2a890838f34910830e1882)] ?_
  decide +kernel

theorem step2064 : Forces 13 101 6 [1,0,0,5,0,0,2,0,0,3,0,4] [] Required := by
  refine priced 16 [(2,p 0x19316a32a9483913c72905922082),(1,p 0x64c5a8890838f2c529048a1082)] ?_
  decide +kernel

theorem step2065 : Forces 13 101 6 [1,0,0,0,5,0,2,0,0,3,0,4] [] Required := by
  refine priced 10001 [(278,p 0x19316a32c98839120c51e5962882),(555,p 0x19316a32b94839120c51e5962882),(834,p 0x19316a2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step2066 : Forces 13 101 6 [1,0,0,0,0,5,2,0,0,3,0,4] [] Required := by
  refine priced 10000 [(57,p 0x19316a32c98838c418aa289e3882),(113,p 0x19316a32c94838a41889e4922082),(341,p 0x19316a32a92838841889e4922082),(682,p 0x19316a32992838841879a4922082),(568,p 0x19316a2a890838841879648e1882),(114,p 0xa1082)] ?_
  decide +kernel

theorem step2067 : Forces 13 101 6 [1,0,0,0,0,0,2,5,0,3,0,4] [] Required := by
  refine priced 10002 [(484,p 0x19316a3262503127268a25962882),(403,p 0x19316a2a52502527228965922082),(565,p 0x19316a264a5025272269648e1882),(483,p 0x316b1a59238a1082),(81,p 0xc5ac59238a1082),(161,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2068 : Forces 13 101 6 [1,0,0,0,0,0,2,0,5,3,0,4] [] Required := by
  refine priced 9996 [(120,p 0x19316a18b49931072eaa679e3882),(392,p 0x19316a18b49529072279a5922082),(90,p 0x19316a18b49529072279a4922082),(121,p 0x19316a18b49525072279a4922082),(241,p 0x19316a18b49325072279a4922082),(391,p 0x19316a18b49325071e7964922082),(91,p 0x19316a18b49325071e79638e1882),(120,p 0x19316a18b49325071e79638a1082)] ?_
  decide +kernel

theorem step2069 : Forces 13 101 6 [1,0,0,0,0,0,2,0,0,3,5,4] [] Required := by
  refine priced 9998 [(161,p 0x65931072689e5962882),(484,p 0x65729072289e5922082),(1129,p 0x5d121071e69648e1882),(81,p 0x55121071e59638a1082),(403,p 0x1121071e59638a1082),(161,p 0x1121071e59238a1082)] ?_
  decide +kernel

theorem step653 : Forces 13 101 5 [1,0,0,0,0,0,2,0,0,3,0,4] [] Required := by
  refine splitGap ?_ step2061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2062⟩, step2063⟩, step2064⟩, step2065⟩, step2066⟩, True.intro⟩, step2067⟩, step2068⟩, True.intro⟩, step2069⟩, True.intro⟩
  decide +kernel

theorem step133 : Forces 13 101 4 [1,0,0,0,0,0,2,0,0,3,0,0] [] Required := by
  refine splitGap ?_ step644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step645⟩, step646⟩, step647⟩, step648⟩, step649⟩, True.intro⟩, step650⟩, step651⟩, True.intro⟩, step652⟩, step653⟩
  decide +kernel

theorem step654 : Forces 13 101 5 [1,0,0,0,0,0,2,0,0,0,3,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c59965925072689e5962882),(1,p 0xc98c59965325072279a4922082),(1,p 0xc98c5994d321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
