import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4533 : Forces 13 101 7 [1,0,2,0,0,5,0,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step4534 : Forces 13 101 7 [1,6,2,0,0,5,0,0,4,0,0,3] [] Required := by
  refine priced 40 [(1,p 0xcb2629265528e62678e41862083102),(1,p 0xcb2629255324e61e58a41842082102),(6,p 0x32b94a4933c73986922106),(4,p 0xc94a5133c73986922106)] ?_
  decide +kernel

theorem step4535 : Forces 13 101 7 [1,0,2,6,0,5,0,0,4,0,0,3] [] Required := by
  refine priced 16 [(2,p 0xcb2629255324e61e314818a3122082),(1,p 0x1954a52499e39cc18a50e1882)] ?_
  decide +kernel

theorem step4536 : Forces 13 101 7 [1,0,2,0,6,5,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(522,p 0xcb2629265524e612728f1c831a3082),(150,p 0xcb2629265524e612728d1883162882),(298,p 0xcb262924d11ce60e728b14830e1882),(448,p 0xcae52924cf1ce60e1882),(149,p 0xc94a5111ce70e1882)] ?_
  decide +kernel

theorem step4537 : Forces 13 101 7 [1,0,2,0,0,5,6,0,4,0,0,3] [] Required := by
  refine priced 10000 [(625,p 0xcb2629254941c4a0c44d1883122082),(208,p 0xcb2629254941c4a0c3cd1883122082),(209,p 0xcb262924c941c4a0c3cd1883122082),(208,p 0xcb262924c941c4a0c3cb1483122082),(208,p 0xcb262924c941c420c3c910830e1882),(417,p 0x32529414a50e1882)] ?_
  decide +kernel

theorem step4538 : Forces 13 101 7 [1,0,2,0,0,5,0,6,4,0,0,3] [] Required := by
  refine priced 9999 [(443,p 0xcb2629231482a49cc44d18831a3082),(63,p 0xcb2629231482a49cc44d1883122082),(443,p 0xcb2629231482649cc44d1883122082),(317,p 0x65729492641cc34910830e1882),(316,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step4539 : Forces 13 101 7 [1,0,2,0,0,5,0,0,4,6,0,3] [] Required := by
  refine priced 10002 [(358,p 0xc98b50c5a4caa51cc4cf1c831a3082),(64,p 0xc98b50c5a4caa49cc3cd1883162882),(26,p 0xc98b50c5a4aa641cc3cd1883162882),(64,p 0xc98b50c5a4aa641cc3cd1883122082),(460,p 0xc98b50c5a4aa641cc3cb1083122082),(256,p 0xc98b50c5a4a9e39cc3c910830e1882),(127,p 0xc98b50c5a4a9e39cc34910830e1882),(256,p 0x64c5a889e39cc34910830e1882)] ?_
  decide +kernel

theorem step11303 : Forces 13 101 8 [1,0,2,0,0,5,0,0,4,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step11304 : Forces 13 101 8 [1,7,2,0,0,5,0,0,4,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step11305 : Forces 13 101 8 [1,0,2,7,0,5,0,0,4,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step24963 : Forces 13 101 9 [1,0,2,0,7,5,0,0,4,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step24964 : Forces 13 101 9 [1,8,2,0,7,5,0,0,4,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24965 : Forces 13 101 9 [1,0,2,8,7,5,0,0,4,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step24966 : Forces 13 101 9 [1,0,2,0,7,5,8,0,4,0,6,3] [] Required := by
  refine priced 10004 [(667,p 0x1931492e520e250612828f1c83162882),(222,p 0xc98a493250710830b14830e1882),(167,p 0x64c524992838b14830e1882),(222,p 0x64b524992838910830e1882),(555,p 0x294a0e1882)] ?_
  decide +kernel

theorem step24967 : Forces 13 101 9 [1,0,2,0,7,5,0,8,4,0,6,3] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step24968 : Forces 13 101 9 [1,0,2,0,7,5,0,0,4,8,6,3] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step11306 : Forces 13 101 8 [1,0,2,0,7,5,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step24963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24964⟩, True.intro⟩, step24965⟩, True.intro⟩, True.intro⟩, step24966⟩, step24967⟩, True.intro⟩, step24968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11307 : Forces 13 101 8 [1,0,2,0,0,5,7,0,4,0,6,3] [] Required := by
  refine priced 10001 [(1190,p 0x32629254941c4a0c3cd1883122082),(239,p 0x325a924c941c420c3c910830e1882),(476,p 0xa528421018a50e1882)] ?_
  decide +kernel

theorem step11308 : Forces 13 101 8 [1,0,2,0,0,5,0,7,4,0,6,3] [] Required := by
  refine priced 16 [(2,p 0x3262922d482649cc44d1883122082),(1,p 0xe1882)] ?_
  decide +kernel

theorem step11309 : Forces 13 101 8 [1,0,2,0,0,5,0,0,4,7,6,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step4540 : Forces 13 101 7 [1,0,2,0,0,5,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step11303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11304⟩, True.intro⟩, step11305⟩, step11306⟩, True.intro⟩, step11307⟩, step11308⟩, True.intro⟩, step11309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1597 : Forces 13 101 6 [1,0,2,0,0,5,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step4533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4534⟩, True.intro⟩, step4535⟩, step4536⟩, True.intro⟩, step4537⟩, step4538⟩, True.intro⟩, step4539⟩, step4540⟩, True.intro⟩
  decide +kernel

theorem step4541 : Forces 13 101 7 [1,0,2,0,0,0,5,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step4542 : Forces 13 101 7 [1,6,2,0,0,0,5,0,4,0,0,3] [] Required := by
  refine priced 10004 [(455,p 0xcb2629254a41c99e68c41852082902),(909,p 0xcb262924c941c89e58a41842082102),(454,p 0x32a94a49321071e314a),(455,p 0x62d621081a294a)] ?_
  decide +kernel

theorem step4543 : Forces 13 101 7 [1,0,2,6,0,0,5,0,4,0,0,3] [] Required := by
  refine priced 10004 [(198,p 0xcb2629264c41cba2414820a31a3082),(39,p 0xcb2629264b41c99e39481ca3162882),(237,p 0xcb262925ca41c89e314818a3162882),(40,p 0xcb262925c941c89e314818a3122082),(277,p 0xcb262924c941c89e314814a3122082),(39,p 0xcb262924c941c89a314814a3122082),(296,p 0xcb252924c841c89a294814a3122082),(317,p 0x659294926420e44d14a4122082)] ?_
  decide +kernel

theorem step11310 : Forces 13 101 8 [1,0,2,0,6,0,5,0,4,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step11311 : Forces 13 101 8 [1,7,2,0,6,0,5,0,4,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831468a41852082902),(1,p 0x64a528318c),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step11312 : Forces 13 101 8 [1,0,2,7,6,0,5,0,4,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step11313 : Forces 13 101 8 [1,0,2,0,6,7,5,0,4,0,0,3] [] Required := by
  refine priced 10000 [(286,p 0x659314932620e2d0614828f1c831a3082),(428,p 0x659314932520e250612828f1c831a3082),(476,p 0x65729490e1882),(239,p 0x316b0e1882)] ?_
  decide +kernel

theorem step11314 : Forces 13 101 8 [1,0,2,0,6,0,5,7,4,0,0,3] [] Required := by
  refine priced 10000 [(42,p 0x659314918a40c51cb94628f1c83162882),(127,p 0x659314918a40c51c992628f1c83162882),(541,p 0x659314918a40a51c992628f1c83162882),(42,p 0x659314918a40a51c992628f1883162882),(127,p 0x659314918a40a51c990628b1483162882),(742,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step11315 : Forces 13 101 8 [1,0,2,0,6,0,5,0,4,7,0,3] [] Required := by
  refine priced 9998 [(333,p 0x64c5a862d264c41ca94628f1c831a3082),(223,p 0x64c5a862d254941c78e628b1483162882),(888,p 0x64c5a862d24c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step24969 : Forces 13 101 9 [1,0,2,0,6,0,5,0,4,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step24970 : Forces 13 101 9 [1,8,2,0,6,0,5,0,4,0,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step24971 : Forces 13 101 9 [1,0,2,8,6,0,5,0,4,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step24972 : Forces 13 101 9 [1,0,2,0,6,8,5,0,4,0,7,3] [] Required := by
  refine priced 10004 [(667,p 0x1931492e520e250612828f1c83162882),(222,p 0xc98a493250710830b14830e1882),(167,p 0x64c524992838b14830e1882),(222,p 0x64b524992838910830e1882),(555,p 0x294a0e1882)] ?_
  decide +kernel

theorem step24973 : Forces 13 101 9 [1,0,2,0,6,0,5,8,4,0,7,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51ca92628f1883162882),(526,p 0x19314918a40b51c990628d1883162882),(395,p 0xb52888c628910830e1882),(527,p 0xc630910830e1882)] ?_
  decide +kernel

theorem step24974 : Forces 13 101 9 [1,0,2,0,6,0,5,0,4,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11316 : Forces 13 101 8 [1,0,2,0,6,0,5,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step24969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24970⟩, True.intro⟩, step24971⟩, True.intro⟩, step24972⟩, True.intro⟩, step24973⟩, True.intro⟩, step24974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4544 : Forces 13 101 7 [1,0,2,0,6,0,5,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step11310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11311⟩, True.intro⟩, step11312⟩, True.intro⟩, step11313⟩, True.intro⟩, step11314⟩, True.intro⟩, step11315⟩, step11316⟩, True.intro⟩
  decide +kernel

theorem step4545 : Forces 13 101 7 [1,0,2,0,0,6,5,0,4,0,0,3] [] Required := by
  refine priced 10000 [(625,p 0xcb2629254941c4a0c44d1883122082),(208,p 0xcb2629254941c4a0c3cd1883122082),(209,p 0xcb262924c941c4a0c3cd1883122082),(208,p 0xcb262924c941c4a0c3cb1483122082),(208,p 0xcb262924c941c420c3c910830e1882),(417,p 0x32529414a50e1882)] ?_
  decide +kernel

theorem step4546 : Forces 13 101 7 [1,0,2,0,0,0,5,6,4,0,0,3] [] Required := by
  refine priced 10003 [(667,p 0xcb26292314818a3954cf1883162882),(296,p 0x32a94a4933491083122082),(222,p 0x32a94a48d2c91083122082),(296,p 0xc94a50d2c910830e1882)] ?_
  decide +kernel

theorem step4547 : Forces 13 101 7 [1,0,2,0,0,0,5,0,4,6,0,3] [] Required := by
  refine priced 10000 [(86,p 0xc98b50c5a4c98839554f1c831e3882),(517,p 0xc98b50c5a4a9483913cd1483122082),(345,p 0xc98b50c5a499283913cd1083122082),(518,p 0xc98b50c5a499283913cb1083122082),(172,p 0xc98b50b5a4992838f3c910830e1882)] ?_
  decide +kernel

theorem step11317 : Forces 13 101 8 [1,0,2,0,0,0,5,0,4,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step11318 : Forces 13 101 8 [1,7,2,0,0,0,5,0,4,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step11319 : Forces 13 101 8 [1,0,2,7,0,0,5,0,4,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step24975 : Forces 13 101 9 [1,0,2,0,7,0,5,0,4,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step24976 : Forces 13 101 9 [1,8,2,0,7,0,5,0,4,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step24977 : Forces 13 101 9 [1,0,2,8,7,0,5,0,4,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step24978 : Forces 13 101 9 [1,0,2,0,7,8,5,0,4,0,6,3] [] Required := by
  refine priced 10004 [(667,p 0x1931492e520e250612828f1c83162882),(222,p 0xc98a493250710830b14830e1882),(167,p 0x64c524992838b14830e1882),(222,p 0x64b524992838910830e1882),(555,p 0x294a0e1882)] ?_
  decide +kernel

theorem step24979 : Forces 13 101 9 [1,0,2,0,7,0,5,8,4,0,6,3] [] Required := by
  refine priced 10000 [(263,p 0x19314918a40c51ca92628f1883162882),(526,p 0x19314918a40b51c990628d1883162882),(395,p 0xb52888c628910830e1882),(527,p 0xc630910830e1882)] ?_
  decide +kernel

theorem step24980 : Forces 13 101 9 [1,0,2,0,7,0,5,0,4,8,6,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11320 : Forces 13 101 8 [1,0,2,0,7,0,5,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step24975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24976⟩, True.intro⟩, step24977⟩, True.intro⟩, step24978⟩, True.intro⟩, step24979⟩, True.intro⟩, step24980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11321 : Forces 13 101 8 [1,0,2,0,0,7,5,0,4,0,6,3] [] Required := by
  refine priced 9999 [(317,p 0x3262925ca41c4a0c4cf1c83162882),(556,p 0x3262924c941c4a0c3cb1483122082),(317,p 0x3262924c941c420c3cb1483122082),(318,p 0x3262924c941c420c3cb10830e1882),(238,p 0x14a50e1882)] ?_
  decide +kernel

theorem step11322 : Forces 13 101 8 [1,0,2,0,0,0,5,7,4,0,6,3] [] Required := by
  refine priced 10005 [(560,p 0x326292314818a3954cf1c83162882),(224,p 0x326292314816a39344b1483162882),(261,p 0x14a5112c910830e1882),(186,p 0xf2c910830e1882),(299,p 0x2c910830e1882),(186,p 0x14a50e1882)] ?_
  decide +kernel

theorem step11323 : Forces 13 101 8 [1,0,2,0,0,0,5,0,4,7,6,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step4548 : Forces 13 101 7 [1,0,2,0,0,0,5,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step11317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11318⟩, True.intro⟩, step11319⟩, step11320⟩, step11321⟩, True.intro⟩, step11322⟩, True.intro⟩, step11323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1598 : Forces 13 101 6 [1,0,2,0,0,0,5,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step4541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4542⟩, True.intro⟩, step4543⟩, step4544⟩, step4545⟩, True.intro⟩, step4546⟩, True.intro⟩, step4547⟩, step4548⟩, True.intro⟩
  decide +kernel

theorem step1599 : Forces 13 101 6 [1,0,2,0,0,0,0,5,4,0,0,3] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462905d54d318831a3082),(148,p 0x1964c52462905534cd1883162882),(297,p 0x1964c524629055344d1483162882),(148,p 0x1964c52462904d344d1483162882),(370,p 0x1964c52462904d344d1483122082),(222,p 0x18b58f34b10840e1882),(371,p 0x18b58f34b10840a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step1600 : Forces 13 101 6 [1,0,2,0,0,0,0,0,4,5,0,3] [] Required := by
  refine priced 10009 [(313,p 0x19316a18b49965554f1c831e3882),(625,p 0x19316a18b49544f3cb1483122082),(625,p 0x19316a16b49544f34910830e1882)] ?_
  decide +kernel

theorem step4549 : Forces 13 101 7 [1,0,2,0,0,0,0,0,4,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step4550 : Forces 13 101 7 [1,6,2,0,0,0,0,0,4,0,5,3] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step4551 : Forces 13 101 7 [1,0,2,6,0,0,0,0,4,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step11324 : Forces 13 101 8 [1,0,2,0,6,0,0,0,4,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step11325 : Forces 13 101 8 [1,7,2,0,6,0,0,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11326 : Forces 13 101 8 [1,0,2,7,6,0,0,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step55361 : Forces 13 101 10 [1,0,2,0,6,7,0,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55362 : Forces 13 101 10 [1,9,2,0,6,7,0,0,4,0,5,3] [] Required := by
  refine priced 10001 [(882,p 0x1931492e992730739468c41852082902),(589,p 0x325a924cf1ce6122106),(1764,p 0x2239ce),(883,p 0x39ce)] ?_
  decide +kernel

theorem step55363 : Forces 13 101 10 [1,0,2,9,6,7,0,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107205 : Forces 13 101 11 [1,0,2,0,6,7,9,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107206 : Forces 13 101 11 [1,10,2,0,6,7,9,0,4,0,5,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107207 : Forces 13 101 11 [1,0,2,10,6,7,9,0,4,0,5,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step107208 : Forces 13 101 11 [1,0,2,0,6,7,9,10,4,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step107209 : Forces 13 101 11 [1,0,2,0,6,7,9,0,4,10,5,3] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step55364 : Forces 13 101 10 [1,0,2,0,6,7,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step107205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107206⟩, True.intro⟩, step107207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107208⟩, True.intro⟩, step107209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55365 : Forces 13 101 10 [1,0,2,0,6,7,0,9,4,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step55366 : Forces 13 101 10 [1,0,2,0,6,7,0,0,4,9,5,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step24981 : Forces 13 101 9 [1,0,2,0,6,7,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step55361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55362⟩, True.intro⟩, step55363⟩, True.intro⟩, True.intro⟩, step55364⟩, step55365⟩, True.intro⟩, step55366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11327 : Forces 13 101 8 [1,0,2,0,6,7,0,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24981
  decide +kernel

theorem step55367 : Forces 13 101 10 [1,0,2,0,6,0,7,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55368 : Forces 13 101 10 [1,9,2,0,6,0,7,0,4,0,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step55369 : Forces 13 101 10 [1,0,2,9,6,0,7,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107210 : Forces 13 101 11 [1,0,2,0,6,9,7,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step405828 : Forces 13 101 15 [1,10,2,0,6,9,7,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405829 : Forces 13 101 15 [1,10,2,14,6,9,7,0,4,0,5,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step449316 : Forces 13 101 18 [1,10,2,0,6,9,7,14,4,0,5,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449317 : Forces 13 101 18 [1,10,2,17,6,9,7,14,4,0,5,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step449318 : Forces 13 101 18 [1,10,2,0,6,9,7,14,4,17,5,3] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step444713 : Forces 13 101 17 [1,10,2,0,6,9,7,14,4,0,5,3] [] Required := by
  refine splitGap ?_ step449316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432893 : Forces 13 101 16 [1,10,2,0,6,9,7,14,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step444713
  decide +kernel

theorem step405830 : Forces 13 101 15 [1,10,2,0,6,9,7,14,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step432893
  decide +kernel

theorem step405831 : Forces 13 101 15 [1,10,2,0,6,9,7,0,4,14,5,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step352935 : Forces 13 101 14 [1,10,2,0,6,9,7,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step405828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405830⟩, True.intro⟩, step405831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261930 : Forces 13 101 13 [1,10,2,0,6,9,7,0,4,0,5,3] [] Required := by
  refine advance 0 3 ?_ step352935
  decide +kernel

theorem step173667 : Forces 13 101 12 [1,10,2,0,6,9,7,0,4,0,5,3] [] Required := by
  refine advance 1 3 ?_ step261930
  decide +kernel

theorem step107211 : Forces 13 101 11 [1,10,2,0,6,9,7,0,4,0,5,3] [] Required := by
  refine advance 0 2 ?_ step173667
  decide +kernel

theorem step107212 : Forces 13 101 11 [1,0,2,10,6,9,7,0,4,0,5,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step107213 : Forces 13 101 11 [1,0,2,0,6,9,7,10,4,0,5,3] [] Required := by
  refine priced 10002 [(411,p 0x326292314814a38d1883162882),(222,p 0x19314918a40d1883162882),(126,p 0x19314916a40d1483162882),(159,p 0x192d4914a40b1483162882),(633,p 0x18a50910830e1882),(31,p 0x294a0e1882)] ?_
  decide +kernel

theorem step107214 : Forces 13 101 11 [1,0,2,0,6,9,7,0,4,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55370 : Forces 13 101 10 [1,0,2,0,6,9,7,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step107210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107211⟩, True.intro⟩, step107212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107213⟩, True.intro⟩, step107214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55371 : Forces 13 101 10 [1,0,2,0,6,0,7,9,4,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55372 : Forces 13 101 10 [1,0,2,0,6,0,7,0,4,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24982 : Forces 13 101 9 [1,0,2,0,6,0,7,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step55367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55368⟩, True.intro⟩, step55369⟩, True.intro⟩, step55370⟩, True.intro⟩, step55371⟩, True.intro⟩, step55372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11328 : Forces 13 101 8 [1,0,2,0,6,0,7,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24982
  decide +kernel

theorem step11329 : Forces 13 101 8 [1,0,2,0,6,0,0,7,4,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11330 : Forces 13 101 8 [1,0,2,0,6,0,0,0,4,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step4552 : Forces 13 101 7 [1,0,2,0,6,0,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step11324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11325⟩, True.intro⟩, step11326⟩, True.intro⟩, step11327⟩, step11328⟩, step11329⟩, True.intro⟩, step11330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11331 : Forces 13 101 8 [1,0,2,0,0,6,0,0,4,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step11332 : Forces 13 101 8 [1,7,2,0,0,6,0,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11333 : Forces 13 101 8 [1,0,2,7,0,6,0,0,4,0,5,3] [] Required := by
  refine priced 10002 [(66,p 0x32629265324e62239481ca3162882),(399,p 0x32629265324e61e314818a3122082),(67,p 0x32629255324e61e314818a3122082),(348,p 0x3262924d324e61e314818a3122082),(100,p 0x3262924d320e61e314814a3122082),(216,p 0x3252924d320e61e314814a3122082),(133,p 0x19294926990730f18a4122082),(316,p 0x1929492688e730d14a4122082)] ?_
  decide +kernel

theorem step55373 : Forces 13 101 10 [1,0,2,0,7,6,0,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55374 : Forces 13 101 10 [1,9,2,0,7,6,0,0,4,0,5,3] [] Required := by
  refine priced 10001 [(882,p 0x1931492e992730739468c41852082902),(589,p 0x325a924cf1ce6122106),(1764,p 0x2239ce),(883,p 0x39ce)] ?_
  decide +kernel

theorem step55375 : Forces 13 101 10 [1,0,2,9,7,6,0,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107215 : Forces 13 101 11 [1,0,2,0,7,6,9,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107216 : Forces 13 101 11 [1,10,2,0,7,6,9,0,4,0,5,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107217 : Forces 13 101 11 [1,0,2,10,7,6,9,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107218 : Forces 13 101 11 [1,0,2,0,7,6,9,10,4,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step107219 : Forces 13 101 11 [1,0,2,0,7,6,9,0,4,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55376 : Forces 13 101 10 [1,0,2,0,7,6,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step107215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107216⟩, True.intro⟩, step107217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107218⟩, True.intro⟩, step107219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55377 : Forces 13 101 10 [1,0,2,0,7,6,0,9,4,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step55378 : Forces 13 101 10 [1,0,2,0,7,6,0,0,4,9,5,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step24983 : Forces 13 101 9 [1,0,2,0,7,6,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step55373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55374⟩, True.intro⟩, step55375⟩, True.intro⟩, True.intro⟩, step55376⟩, step55377⟩, True.intro⟩, step55378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11334 : Forces 13 101 8 [1,0,2,0,7,6,0,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24983
  decide +kernel

theorem step55379 : Forces 13 101 10 [1,0,2,0,0,6,7,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55380 : Forces 13 101 10 [1,9,2,0,0,6,7,0,4,0,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step55381 : Forces 13 101 10 [1,0,2,9,0,6,7,0,4,0,5,3] [] Required := by
  refine priced 10002 [(111,p 0x19314932620e2d0626494824a31e3882),(222,p 0x193149264a0e25061e314818a3122082),(1000,p 0xc98a493250710830f18a4122082),(223,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step107220 : Forces 13 101 11 [1,0,2,0,9,6,7,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107221 : Forces 13 101 11 [1,10,2,0,9,6,7,0,4,0,5,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step107222 : Forces 13 101 11 [1,0,2,10,9,6,7,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107223 : Forces 13 101 11 [1,0,2,0,9,6,7,10,4,0,5,3] [] Required := by
  refine priced 10002 [(411,p 0x326292314814a38d1883162882),(222,p 0x19314918a40d1883162882),(126,p 0x19314916a40d1483162882),(159,p 0x192d4914a40b1483162882),(633,p 0x18a50910830e1882),(31,p 0x294a0e1882)] ?_
  decide +kernel

theorem step107224 : Forces 13 101 11 [1,0,2,0,9,6,7,0,4,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55382 : Forces 13 101 10 [1,0,2,0,9,6,7,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step107220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107221⟩, True.intro⟩, step107222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107223⟩, True.intro⟩, step107224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55383 : Forces 13 101 10 [1,0,2,0,0,6,7,9,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step55384 : Forces 13 101 10 [1,0,2,0,0,6,7,0,4,9,5,3] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step24984 : Forces 13 101 9 [1,0,2,0,0,6,7,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step55379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55380⟩, True.intro⟩, step55381⟩, step55382⟩, True.intro⟩, True.intro⟩, step55383⟩, True.intro⟩, step55384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11335 : Forces 13 101 8 [1,0,2,0,0,6,7,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24984
  decide +kernel

theorem step11336 : Forces 13 101 8 [1,0,2,0,0,6,0,7,4,0,5,3] [] Required := by
  refine priced 16 [(2,p 0x3262922d482649cc44d1883122082),(1,p 0xe1882)] ?_
  decide +kernel

theorem step11337 : Forces 13 101 8 [1,0,2,0,0,6,0,0,4,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step4553 : Forces 13 101 7 [1,0,2,0,0,6,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step11331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11332⟩, True.intro⟩, step11333⟩, step11334⟩, True.intro⟩, step11335⟩, step11336⟩, True.intro⟩, step11337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11338 : Forces 13 101 8 [1,0,2,0,0,0,6,0,4,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step11339 : Forces 13 101 8 [1,7,2,0,0,0,6,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11340 : Forces 13 101 8 [1,0,2,7,0,0,6,0,4,0,5,3] [] Required := by
  refine priced 10002 [(154,p 0x32629264c41c9a239481ca3162882),(231,p 0x32629254941c9a239481ca3162882),(384,p 0x32629254941c99e314814a3122082),(385,p 0x3262924c941c89e314814a3122082),(384,p 0x192949264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step55385 : Forces 13 101 10 [1,0,2,0,7,0,6,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55386 : Forces 13 101 10 [1,9,2,0,7,0,6,0,4,0,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step55387 : Forces 13 101 10 [1,0,2,9,7,0,6,0,4,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step107225 : Forces 13 101 11 [1,0,2,0,7,9,6,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step405832 : Forces 13 101 15 [1,10,2,0,7,9,6,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405833 : Forces 13 101 15 [1,10,2,14,7,9,6,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step449319 : Forces 13 101 18 [1,10,2,0,7,9,6,14,4,0,5,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449320 : Forces 13 101 18 [1,10,2,17,7,9,6,14,4,0,5,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step449321 : Forces 13 101 18 [1,10,2,0,7,9,6,14,4,17,5,3] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step444714 : Forces 13 101 17 [1,10,2,0,7,9,6,14,4,0,5,3] [] Required := by
  refine splitGap ?_ step449319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432894 : Forces 13 101 16 [1,10,2,0,7,9,6,14,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step444714
  decide +kernel

theorem step405834 : Forces 13 101 15 [1,10,2,0,7,9,6,14,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step432894
  decide +kernel

theorem step405835 : Forces 13 101 15 [1,10,2,0,7,9,6,0,4,14,5,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step352936 : Forces 13 101 14 [1,10,2,0,7,9,6,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step405832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405834⟩, True.intro⟩, step405835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261931 : Forces 13 101 13 [1,10,2,0,7,9,6,0,4,0,5,3] [] Required := by
  refine advance 0 3 ?_ step352936
  decide +kernel

theorem step173668 : Forces 13 101 12 [1,10,2,0,7,9,6,0,4,0,5,3] [] Required := by
  refine advance 1 3 ?_ step261931
  decide +kernel

theorem step107226 : Forces 13 101 11 [1,10,2,0,7,9,6,0,4,0,5,3] [] Required := by
  refine advance 0 2 ?_ step173668
  decide +kernel

theorem step107227 : Forces 13 101 11 [1,0,2,10,7,9,6,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107228 : Forces 13 101 11 [1,0,2,0,7,9,6,10,4,0,5,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step107229 : Forces 13 101 11 [1,0,2,0,7,9,6,0,4,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55388 : Forces 13 101 10 [1,0,2,0,7,9,6,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step107225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107226⟩, True.intro⟩, step107227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107228⟩, True.intro⟩, step107229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55389 : Forces 13 101 10 [1,0,2,0,7,0,6,9,4,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55390 : Forces 13 101 10 [1,0,2,0,7,0,6,0,4,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24985 : Forces 13 101 9 [1,0,2,0,7,0,6,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step55385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55386⟩, True.intro⟩, step55387⟩, True.intro⟩, step55388⟩, True.intro⟩, step55389⟩, True.intro⟩, step55390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11341 : Forces 13 101 8 [1,0,2,0,7,0,6,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24985
  decide +kernel

theorem step55391 : Forces 13 101 10 [1,0,2,0,0,7,6,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55392 : Forces 13 101 10 [1,9,2,0,0,7,6,0,4,0,5,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step55393 : Forces 13 101 10 [1,0,2,9,0,7,6,0,4,0,5,3] [] Required := by
  refine priced 10002 [(111,p 0x19314932620e2d0626494824a31e3882),(222,p 0x193149264a0e25061e314818a3122082),(1000,p 0xc98a493250710830f18a4122082),(223,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step107230 : Forces 13 101 11 [1,0,2,0,9,7,6,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107231 : Forces 13 101 11 [1,10,2,0,9,7,6,0,4,0,5,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step107232 : Forces 13 101 11 [1,0,2,10,9,7,6,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107233 : Forces 13 101 11 [1,0,2,0,9,7,6,10,4,0,5,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step107234 : Forces 13 101 11 [1,0,2,0,9,7,6,0,4,10,5,3] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step55394 : Forces 13 101 10 [1,0,2,0,9,7,6,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step107230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107231⟩, True.intro⟩, step107232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107233⟩, True.intro⟩, step107234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55395 : Forces 13 101 10 [1,0,2,0,0,7,6,9,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step55396 : Forces 13 101 10 [1,0,2,0,0,7,6,0,4,9,5,3] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step24986 : Forces 13 101 9 [1,0,2,0,0,7,6,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step55391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55392⟩, True.intro⟩, step55393⟩, step55394⟩, True.intro⟩, True.intro⟩, step55395⟩, True.intro⟩, step55396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11342 : Forces 13 101 8 [1,0,2,0,0,7,6,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24986
  decide +kernel

theorem step11343 : Forces 13 101 8 [1,0,2,0,0,0,6,7,4,0,5,3] [] Required := by
  refine priced 10005 [(560,p 0x326292314818a3954cf1c83162882),(224,p 0x326292314816a39344b1483162882),(261,p 0x14a5112c910830e1882),(186,p 0xf2c910830e1882),(299,p 0x2c910830e1882),(186,p 0x14a50e1882)] ?_
  decide +kernel

theorem step11344 : Forces 13 101 8 [1,0,2,0,0,0,6,0,4,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step4554 : Forces 13 101 7 [1,0,2,0,0,0,6,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step11338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11339⟩, True.intro⟩, step11340⟩, step11341⟩, step11342⟩, True.intro⟩, step11343⟩, True.intro⟩, step11344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4555 : Forces 13 101 7 [1,0,2,0,0,0,0,6,4,0,5,3] [] Required := by
  refine priced 10004 [(125,p 0x64c52462905534cd1883162882),(722,p 0x64c52462904d344d1883162882),(125,p 0x64c52462904d344b1483122082),(7,p 0x64c52462904d34491083122082),(103,p 0x64c52462904d13491083122082),(8,p 0x64c5245a904d13491083122082),(77,p 0x52944d12c91083122082),(326,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step4556 : Forces 13 101 7 [1,0,2,0,0,0,0,0,4,6,5,3] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step1601 : Forces 13 101 6 [1,0,2,0,0,0,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step4549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4550⟩, True.intro⟩, step4551⟩, step4552⟩, step4553⟩, step4554⟩, step4555⟩, True.intro⟩, step4556⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
