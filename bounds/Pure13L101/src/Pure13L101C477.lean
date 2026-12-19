import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6117 : Forces 13 101 7 [1,0,4,0,0,5,0,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step6118 : Forces 13 101 7 [1,6,4,0,0,5,0,0,2,0,0,3] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step6119 : Forces 13 101 7 [1,0,4,6,0,5,0,0,2,0,0,3] [] Required := by
  refine priced 500 [(18,p 0xcb2629265324e61e394818a3162882),(6,p 0xcb2629255324e61e394818a3162882),(10,p 0xcb2629255324e61e314818a3122082),(8,p 0xcb2629255324e61e314814a3122082),(10,p 0xcb262924d324e61e314814a3122082),(2,p 0x659314926990730f18a4122082),(8,p 0x659314926990730d18a4122082),(10,p 0x6592d4926990730d18a4122082),(5,p 0x62d64cf1ce60e1882)] ?_
  decide +kernel

theorem step6120 : Forces 13 101 7 [1,0,4,0,6,5,0,0,2,0,0,3] [] Required := by
  refine priced 9999 [(642,p 0xcb2629265524e612728f1c831a3082),(336,p 0xcb262924d31ce60e728b10830e1882),(28,p 0x195ca52499e39cc1ce50e1882),(419,p 0x32b94a4931ce70e1882),(28,p 0x32a94a4931ce70e1882),(83,p 0xcaa52921ce70e1882)] ?_
  decide +kernel

theorem step6121 : Forces 13 101 7 [1,0,4,0,0,5,6,0,2,0,0,3] [] Required := by
  refine priced 10005 [(164,p 0xcb2629264b41c520c4cf1c831a3082),(1018,p 0xcb262924c941c4a0c3cd1483122082),(36,p 0xcb262924c941c4a0c3cb10830e1882),(200,p 0xcb262924c941c4a0c3c910830e1882),(37,p 0xcb262924c941c420c3c910830e1882),(290,p 0x32529418a50e1882)] ?_
  decide +kernel

theorem step6122 : Forces 13 101 7 [1,0,4,0,0,5,0,6,2,0,0,3] [] Required := by
  refine priced 9997 [(882,p 0xcb2629231482a49cc4cd1883162882),(147,p 0xcb262922d482649cc3491083122082),(295,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step6123 : Forces 13 101 7 [1,0,4,0,0,5,0,0,2,6,0,3] [] Required := by
  refine priced 10000 [(165,p 0xc98b50c5a4cb259cc54f1c831a3082),(334,p 0xc98b50c5a4caa51cc3cd1883162882),(96,p 0xc98b50c5a4aa641cc3cd1483122082),(328,p 0xc98b50c5a4aa641cc3cd1083122082),(25,p 0xc98b50c5a49a641cc3cd1083122082),(96,p 0xc98b50c5a499e39cc3cd1083122082),(328,p 0xc98b50c5a499e39cc34b10830e1882),(274,p 0x2d6b1e39cc18a50e1882)] ?_
  decide +kernel

theorem step13120 : Forces 13 101 8 [1,0,4,0,0,5,0,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step13121 : Forces 13 101 8 [1,7,4,0,0,5,0,0,2,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x32629255324e61e68c41842082102),(1,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step13122 : Forces 13 101 8 [1,0,4,7,0,5,0,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step28710 : Forces 13 101 9 [1,0,4,0,7,5,0,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step28711 : Forces 13 101 9 [1,8,4,0,7,5,0,0,2,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28712 : Forces 13 101 9 [1,0,4,8,7,5,0,0,2,0,6,3] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step28713 : Forces 13 101 9 [1,0,4,0,7,5,8,0,2,0,6,3] [] Required := by
  refine priced 10004 [(556,p 0x193149325a0e290612828f1c831a3082),(69,p 0x64c524992838f1883162882),(486,p 0x64c524992838b10830e1882),(972,p 0xa1082)] ?_
  decide +kernel

theorem step28714 : Forces 13 101 9 [1,0,4,0,7,5,0,8,2,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e612728d1883122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step28715 : Forces 13 101 9 [1,0,4,0,7,5,0,0,2,8,6,3] [] Required := by
  refine priced 10000 [(48,p 0x65728e612729120831a3082),(104,p 0x65728e612728f1c831a3082),(48,p 0x65728e610728f1c831a3082),(19,p 0x65720e610728f1c83162882),(200,p 0x65720e610728d1883162882),(200,p 0x65520e610728d1883162882),(19,p 0x5d520e610728d1883162882),(19,p 0x5d120e60e728d1483162882),(57,p 0x5d120e60e728b1483122082),(38,p 0x55120e60e728b1483122082),(19,p 0x2a890730b1483122082),(915,p 0x2288e730910830e1882)] ?_
  decide +kernel

theorem step13123 : Forces 13 101 8 [1,0,4,0,7,5,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28711⟩, True.intro⟩, step28712⟩, True.intro⟩, True.intro⟩, step28713⟩, step28714⟩, True.intro⟩, step28715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13124 : Forces 13 101 8 [1,0,4,0,0,5,7,0,2,0,6,3] [] Required := by
  refine priced 10004 [(179,p 0x32629264b41c520c4cf1c831a3082),(1071,p 0x32629254941c4a0c3cd1483122082),(179,p 0x2a529218a50e1882),(535,p 0x14a50a1082)] ?_
  decide +kernel

theorem step13125 : Forces 13 101 8 [1,0,4,0,0,5,0,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13126 : Forces 13 101 8 [1,0,4,0,0,5,0,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step6124 : Forces 13 101 7 [1,0,4,0,0,5,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step13120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13121⟩, True.intro⟩, step13122⟩, step13123⟩, True.intro⟩, step13124⟩, step13125⟩, True.intro⟩, step13126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2361 : Forces 13 101 6 [1,0,4,0,0,5,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step6117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6118⟩, True.intro⟩, step6119⟩, step6120⟩, True.intro⟩, step6121⟩, step6122⟩, True.intro⟩, step6123⟩, step6124⟩, True.intro⟩
  decide +kernel

theorem step6125 : Forces 13 101 7 [1,0,4,0,0,0,5,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step6126 : Forces 13 101 7 [1,6,4,0,0,0,5,0,2,0,0,3] [] Required := by
  refine priced 10001 [(189,p 0xcb2629254a41c9a278c41852082902),(188,p 0xcb2629254941c99e68a41852082902),(944,p 0xcb2629254941c99e58a41842082102),(94,p 0xcb262924c941c79e58a41842082102),(755,p 0x316b1a294a),(472,p 0x294a)] ?_
  decide +kernel

theorem step6127 : Forces 13 101 7 [1,0,4,6,0,0,5,0,2,0,0,3] [] Required := by
  refine priced 5003 [(46,p 0xcb2629264c41caa6494820a31e3882),(61,p 0xcb2629254a41c9a239481ca3162882),(252,p 0xcb2629254a41c99e314814a3162882),(61,p 0x6593149264a0e44f18a4122082),(252,p 0x6593149264a0e44f14a4122082),(11,p 0x6552949264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step13127 : Forces 13 101 8 [1,0,4,0,6,0,5,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step13128 : Forces 13 101 8 [1,7,4,0,6,0,5,0,2,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0x65931492e520e4c931478c41852082902),(222,p 0x6593149264a0e3c731458a41842082102),(444,p 0x1964c524992838f1cc5162106),(1334,p 0x5ad6)] ?_
  decide +kernel

theorem step13129 : Forces 13 101 8 [1,0,4,7,6,0,5,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step13130 : Forces 13 101 8 [1,0,4,0,6,7,5,0,2,0,0,3] [] Required := by
  refine priced 10000 [(513,p 0x65931492e520e250612828f1c83162882),(256,p 0x32c98a493250710830d1083122082),(769,p 0x1964b524992838b10830e1882),(321,p 0x316b0e1882)] ?_
  decide +kernel

theorem step13131 : Forces 13 101 8 [1,0,4,0,6,0,5,7,2,0,0,3] [] Required := by
  refine priced 50 [(1,p 0x659314918a40c51c992628f1483162882),(4,p 0x32c98a48c520990628f1483162882),(2,p 0x3252941cc60e1882)] ?_
  decide +kernel

theorem step13132 : Forces 13 101 8 [1,0,4,0,6,0,5,0,2,7,0,3] [] Required := by
  refine priced 10002 [(196,p 0x64c5a862d264c41cb94628f1c831e3882),(370,p 0x64c5a862d254a41c88e628d1483122082),(316,p 0x64c5a862d254a41c78e628b1483122082),(371,p 0x64c5a862d24c941c78e628b1083122082),(174,p 0x64c5a862d24c941c78e628b10830e1882),(153,p 0xc96b50f1cc50e1882)] ?_
  decide +kernel

theorem step28716 : Forces 13 101 9 [1,0,4,0,6,0,5,0,2,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step181913 : Forces 13 101 12 [1,8,4,0,6,0,5,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181914 : Forces 13 101 12 [1,8,4,11,6,0,5,0,2,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step408824 : Forces 13 101 15 [1,8,4,0,6,11,5,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408825 : Forces 13 101 15 [1,8,4,14,6,11,5,0,2,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step408826 : Forces 13 101 15 [1,8,4,0,6,11,5,14,2,0,7,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step408827 : Forces 13 101 15 [1,8,4,0,6,11,5,0,2,14,7,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step358690 : Forces 13 101 14 [1,8,4,0,6,11,5,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408826⟩, True.intro⟩, step408827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269706 : Forces 13 101 13 [1,8,4,0,6,11,5,0,2,0,7,3] [] Required := by
  refine advance 0 3 ?_ step358690
  decide +kernel

theorem step181915 : Forces 13 101 12 [1,8,4,0,6,11,5,0,2,0,7,3] [] Required := by
  refine advance 1 3 ?_ step269706
  decide +kernel

theorem step181916 : Forces 13 101 12 [1,8,4,0,6,0,5,11,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181917 : Forces 13 101 12 [1,8,4,0,6,0,5,0,2,11,7,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113984 : Forces 13 101 11 [1,8,4,0,6,0,5,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181914⟩, True.intro⟩, step181915⟩, True.intro⟩, step181916⟩, True.intro⟩, step181917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61235 : Forces 13 101 10 [1,8,4,0,6,0,5,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113984
  decide +kernel

theorem step28717 : Forces 13 101 9 [1,8,4,0,6,0,5,0,2,0,7,3] [] Required := by
  refine advance 0 2 ?_ step61235
  decide +kernel

theorem step28718 : Forces 13 101 9 [1,0,4,8,6,0,5,0,2,0,7,3] [] Required := by
  refine priced 10001 [(155,p 0x19314932620e54931439881cc3162882),(260,p 0x193149325a0e4c931439881cc3162882),(155,p 0x193149325a0e4c9314398818c3162882),(259,p 0xc98a49325071e398a1cc4162882),(52,p 0xc98a49325071e398a1cc40e1882),(259,p 0xc98a49325071e398a18c40e1882)] ?_
  decide +kernel

theorem step28719 : Forces 13 101 9 [1,0,4,0,6,8,5,0,2,0,7,3] [] Required := by
  refine priced 10004 [(556,p 0x193149325a0e290612828f1c831a3082),(69,p 0x64c524992838f1883162882),(486,p 0x64c524992838b10830e1882),(972,p 0xa1082)] ?_
  decide +kernel

theorem step28720 : Forces 13 101 9 [1,0,4,0,6,0,5,8,2,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step28721 : Forces 13 101 9 [1,0,4,0,6,0,5,0,2,8,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13133 : Forces 13 101 8 [1,0,4,0,6,0,5,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step28716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28717⟩, True.intro⟩, step28718⟩, True.intro⟩, step28719⟩, True.intro⟩, step28720⟩, True.intro⟩, step28721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6128 : Forces 13 101 7 [1,0,4,0,6,0,5,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step13127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13128⟩, True.intro⟩, step13129⟩, True.intro⟩, step13130⟩, True.intro⟩, step13131⟩, True.intro⟩, step13132⟩, step13133⟩, True.intro⟩
  decide +kernel

theorem step6129 : Forces 13 101 7 [1,0,4,0,0,6,5,0,2,0,0,3] [] Required := by
  refine priced 10005 [(164,p 0xcb2629264b41c520c4cf1c831a3082),(1018,p 0xcb262924c941c4a0c3cd1483122082),(36,p 0xcb262924c941c4a0c3cb10830e1882),(200,p 0xcb262924c941c4a0c3c910830e1882),(37,p 0xcb262924c941c420c3c910830e1882),(290,p 0x32529418a50e1882)] ?_
  decide +kernel

theorem step6130 : Forces 13 101 7 [1,0,4,0,0,0,5,6,2,0,0,3] [] Required := by
  refine priced 10000 [(153,p 0xcb26292314818a39955324831e3882),(204,p 0xcb26292314818a39344f1483162882),(204,p 0xcb26292314818a39344b1483162882),(204,p 0x659314918a41344b1483162882),(817,p 0xc94a50f2c910830e1882)] ?_
  decide +kernel

theorem step6131 : Forces 13 101 7 [1,0,4,0,0,0,5,0,2,6,0,3] [] Required := by
  refine priced 10002 [(196,p 0xc98b50c5a4c98839754f1c831e3882),(420,p 0xc98b50c5a4a9483913cd1483122082),(266,p 0xc98b50c5a4a94838f3cb1483122082),(421,p 0xc98b50c5a4992838f3cb1083122082),(224,p 0x3262d42d6922420e3cf10840e1882),(28,p 0xc96b50f1ca50e1882)] ?_
  decide +kernel

theorem step13134 : Forces 13 101 8 [1,0,4,0,0,0,5,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step13135 : Forces 13 101 8 [1,7,4,0,0,0,5,0,2,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c99e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step13136 : Forces 13 101 8 [1,0,4,7,0,0,5,0,2,0,6,3] [] Required := by
  refine priced 10000 [(169,p 0x32629264c41c9a639481ca31e3882),(170,p 0x32629264b41c9a239481ca3162882),(1017,p 0x3262924c941c89e294814a3122082),(127,p 0x264a0e18c60e1882)] ?_
  decide +kernel

theorem step28722 : Forces 13 101 9 [1,0,4,0,7,0,5,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step28723 : Forces 13 101 9 [1,8,4,0,7,0,5,0,2,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28724 : Forces 13 101 9 [1,0,4,8,7,0,5,0,2,0,6,3] [] Required := by
  refine priced 10001 [(155,p 0x19314932620e54931439881cc3162882),(260,p 0x193149325a0e4c931439881cc3162882),(155,p 0x193149325a0e4c9314398818c3162882),(259,p 0xc98a49325071e398a1cc4162882),(52,p 0xc98a49325071e398a1cc40e1882),(259,p 0xc98a49325071e398a18c40e1882)] ?_
  decide +kernel

theorem step28725 : Forces 13 101 9 [1,0,4,0,7,8,5,0,2,0,6,3] [] Required := by
  refine priced 10004 [(556,p 0x193149325a0e290612828f1c831a3082),(69,p 0x64c524992838f1883162882),(486,p 0x64c524992838b10830e1882),(972,p 0xa1082)] ?_
  decide +kernel

theorem step28726 : Forces 13 101 9 [1,0,4,0,7,0,5,8,2,0,6,3] [] Required := by
  refine priced 10001 [(625,p 0x19314918a40a51c992628f1883162882),(417,p 0x64c52478e628b1483122082),(208,p 0x64c52478e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step28727 : Forces 13 101 9 [1,0,4,0,7,0,5,0,2,8,6,3] [] Required := by
  refine priced 10001 [(625,p 0x64a41c992628f1883162882),(417,p 0x4c941c78e628b1483122082),(208,p 0x4c941c78e628b10830e1882),(625,p 0x18c60a1082)] ?_
  decide +kernel

theorem step13137 : Forces 13 101 8 [1,0,4,0,7,0,5,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28723⟩, True.intro⟩, step28724⟩, True.intro⟩, step28725⟩, True.intro⟩, step28726⟩, True.intro⟩, step28727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13138 : Forces 13 101 8 [1,0,4,0,0,7,5,0,2,0,6,3] [] Required := by
  refine priced 10000 [(174,p 0x32629264b41c520c4cf1c831a3082),(896,p 0x3262924c941c4a0c3cd1483122082),(398,p 0x3262924c941c420c3cb10830e1882),(49,p 0x172949264a0e3c910830e1882),(274,p 0x14a50e1882)] ?_
  decide +kernel

theorem step13139 : Forces 13 101 8 [1,0,4,0,0,0,5,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13140 : Forces 13 101 8 [1,0,4,0,0,0,5,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step6132 : Forces 13 101 7 [1,0,4,0,0,0,5,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step13134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13135⟩, True.intro⟩, step13136⟩, step13137⟩, step13138⟩, True.intro⟩, step13139⟩, True.intro⟩, step13140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2362 : Forces 13 101 6 [1,0,4,0,0,0,5,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step6125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6126⟩, True.intro⟩, step6127⟩, step6128⟩, step6129⟩, True.intro⟩, step6130⟩, True.intro⟩, step6131⟩, step6132⟩, True.intro⟩
  decide +kernel

theorem step2363 : Forces 13 101 6 [1,0,4,0,0,0,0,5,2,0,0,3] [] Required := by
  refine priced 10003 [(867,p 0x1964c52462905534cd1883162882),(133,p 0x1964c52462904d334b1083122082),(67,p 0x3252944d32c910830e1882),(66,p 0x64a52878c630910830e1882),(67,p 0xc5ac78c630910830e1882),(267,p 0xc5ac318c10840e1882)] ?_
  decide +kernel

theorem step2364 : Forces 13 101 6 [1,0,4,0,0,0,0,0,2,5,0,3] [] Required := by
  refine priced 10009 [(313,p 0x19316a18b49965554f1c831e3882),(625,p 0x19316a18b49544f3cb1483122082),(625,p 0x19316a16b49544f34910830e1882)] ?_
  decide +kernel

end Pure13L101
