import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4405 : Forces 13 101 7 [1,0,2,0,0,5,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step4406 : Forces 13 101 7 [1,6,2,0,0,5,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4407 : Forces 13 101 7 [1,0,2,6,0,5,0,0,0,0,3,4] [] Required := by
  refine priced 10003 [(198,p 0x6596592ce622414820a31a3082),(39,p 0x65965724e61e39481ca3162882),(237,p 0x6595d520e61e314818a3162882),(40,p 0x6595d320e61e314818a3122082),(277,p 0x6594d320e61e314814a3122082),(39,p 0x6594d320e61a314814a3122082),(296,p 0x6554d120e61a294814a3122082),(317,p 0x32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step24769 : Forces 13 101 9 [1,0,2,0,6,5,0,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step24770 : Forces 13 101 9 [1,8,2,0,6,5,0,0,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step24771 : Forces 13 101 9 [1,0,2,8,6,5,0,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step24772 : Forces 13 101 9 [1,0,2,0,6,5,8,0,0,0,3,4] [] Required := by
  refine priced 10006 [(91,p 0x32cb2620e2d0614828f1c831a3082),(364,p 0x32cb2520e250612828f1c831a3082),(909,p 0x195d3210710830b14830e1882),(454,p 0x55321080e1882)] ?_
  decide +kernel

theorem step55136 : Forces 13 101 10 [1,0,2,0,6,5,0,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55137 : Forces 13 101 10 [1,9,2,0,6,5,0,8,0,0,3,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55138 : Forces 13 101 10 [1,0,2,9,6,5,0,8,0,0,3,4] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55139 : Forces 13 101 10 [1,0,2,0,6,5,9,8,0,0,3,4] [] Required := by
  refine priced 10001 [(85,p 0x1964c4a0624e312618929120831a3082),(169,p 0x1964c4a05a4e25261292911c831a3082),(339,p 0x1964c4a04a4e252612928f1883162882),(1187,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55140 : Forces 13 101 10 [1,0,2,0,6,5,0,8,9,0,3,4] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55141 : Forces 13 101 10 [1,0,2,0,6,5,0,8,0,9,3,4] [] Required := by
  refine priced 10002 [(333,p 0xc98941320e610728d1883162882),(334,p 0xc96941320e610728d1883122082),(1000,p 0xb92941120e60e728b14830e1882),(333,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step24773 : Forces 13 101 9 [1,0,2,0,6,5,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step55136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55137⟩, True.intro⟩, step55138⟩, True.intro⟩, True.intro⟩, step55139⟩, True.intro⟩, step55140⟩, step55141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55142 : Forces 13 101 10 [1,0,2,0,6,5,0,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55143 : Forces 13 101 10 [1,9,2,0,6,5,0,0,8,0,3,4] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55144 : Forces 13 101 10 [1,0,2,9,6,5,0,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55145 : Forces 13 101 10 [1,0,2,0,6,5,9,0,8,0,3,4] [] Required := by
  refine priced 10006 [(556,p 0x19314932520e250612828f1c831a3082),(1111,p 0x64a524990838910830e1882)] ?_
  decide +kernel

theorem step55146 : Forces 13 101 10 [1,0,2,0,6,5,0,9,8,0,3,4] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55147 : Forces 13 101 10 [1,0,2,0,6,5,0,0,8,9,3,4] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step24774 : Forces 13 101 9 [1,0,2,0,6,5,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step55142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55143⟩, True.intro⟩, step55144⟩, True.intro⟩, True.intro⟩, step55145⟩, step55146⟩, True.intro⟩, step55147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24775 : Forces 13 101 9 [1,0,2,0,6,5,0,0,0,8,3,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step11111 : Forces 13 101 8 [1,0,2,0,6,5,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step24769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24770⟩, True.intro⟩, step24771⟩, True.intro⟩, True.intro⟩, step24772⟩, step24773⟩, step24774⟩, step24775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4408 : Forces 13 101 7 [1,0,2,0,6,5,0,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11111
  decide +kernel

theorem step4409 : Forces 13 101 7 [1,0,2,0,0,5,6,0,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c4a0c3cd1883122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step4410 : Forces 13 101 7 [1,0,2,0,0,5,0,6,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x65931282649cc44d1883162882),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step24776 : Forces 13 101 9 [1,0,2,0,0,5,0,0,6,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step24777 : Forces 13 101 9 [1,8,2,0,0,5,0,0,6,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x16a5133c73986922106)] ?_
  decide +kernel

theorem step24778 : Forces 13 101 9 [1,0,2,8,0,5,0,0,6,0,3,4] [] Required := by
  refine priced 10002 [(1333,p 0x32629255324e61e314818a3122082),(334,p 0xb52899e39cc18a5122082)] ?_
  decide +kernel

theorem step55148 : Forces 13 101 10 [1,0,2,0,8,5,0,0,6,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55149 : Forces 13 101 10 [1,9,2,0,8,5,0,0,6,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730739468c41852082902),(1,p 0x2d4a2239ce),(2,p 0x2239ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step55150 : Forces 13 101 10 [1,0,2,9,8,5,0,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107078 : Forces 13 101 11 [1,0,2,0,8,5,9,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107079 : Forces 13 101 11 [1,10,2,0,8,5,9,0,6,0,3,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107080 : Forces 13 101 11 [1,0,2,10,8,5,9,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107081 : Forces 13 101 11 [1,0,2,0,8,5,9,10,6,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step107082 : Forces 13 101 11 [1,0,2,0,8,5,9,0,6,10,3,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step55151 : Forces 13 101 10 [1,0,2,0,8,5,9,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step107078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107079⟩, True.intro⟩, step107080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107081⟩, True.intro⟩, step107082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55152 : Forces 13 101 10 [1,0,2,0,8,5,0,9,6,0,3,4] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55153 : Forces 13 101 10 [1,0,2,0,8,5,0,0,6,9,3,4] [] Required := by
  refine priced 10000 [(48,p 0x65728e612729120831a3082),(104,p 0x65728e612728f1c831a3082),(48,p 0x65728e610728f1c831a3082),(19,p 0x65720e610728f1c83162882),(200,p 0x65720e610728d1883162882),(200,p 0x65520e610728d1883162882),(19,p 0x5d520e610728d1883162882),(19,p 0x5d120e60e728d1483162882),(57,p 0x5d120e60e728b1483122082),(38,p 0x55120e60e728b1483122082),(19,p 0x2a890730b1483122082),(915,p 0x2288e730910830e1882)] ?_
  decide +kernel

theorem step24779 : Forces 13 101 9 [1,0,2,0,8,5,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step55148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55149⟩, True.intro⟩, step55150⟩, True.intro⟩, True.intro⟩, step55151⟩, step55152⟩, True.intro⟩, step55153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55154 : Forces 13 101 10 [1,0,2,0,0,5,8,0,6,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55155 : Forces 13 101 10 [1,9,2,0,0,5,8,0,6,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step55156 : Forces 13 101 10 [1,0,2,9,0,5,8,0,6,0,3,4] [] Required := by
  refine priced 10002 [(111,p 0x19314932620e2d0626494824a31e3882),(222,p 0x193149264a0e25061e314818a3122082),(1000,p 0xc98a493250710830f18a4122082),(223,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step107083 : Forces 13 101 11 [1,0,2,0,9,5,8,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107084 : Forces 13 101 11 [1,10,2,0,9,5,8,0,6,0,3,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step107085 : Forces 13 101 11 [1,0,2,10,9,5,8,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107086 : Forces 13 101 11 [1,0,2,0,9,5,8,10,6,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step107087 : Forces 13 101 11 [1,0,2,0,9,5,8,0,6,10,3,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step55157 : Forces 13 101 10 [1,0,2,0,9,5,8,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step107083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107084⟩, True.intro⟩, step107085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107086⟩, True.intro⟩, step107087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55158 : Forces 13 101 10 [1,0,2,0,0,5,8,9,6,0,3,4] [] Required := by
  refine priced 10001 [(10,p 0xc98a48c520628e4cf1c83162882),(98,p 0x64c524529044f1c83162882),(188,p 0x64c524529044d1483122082),(532,p 0x64c524529044b1483122082),(99,p 0x325a9244b1483122082),(187,p 0x325a923cb1483122082),(346,p 0x325a923cb1483121882),(187,p 0x325a923cb1083121882),(20,p 0x62941ca50e1882),(118,p 0x14a50e1082)] ?_
  decide +kernel

theorem step55159 : Forces 13 101 10 [1,0,2,0,0,5,8,0,6,9,3,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41c520c4d120831a3082),(104,p 0x64b41c520c4cf1c831a3082),(48,p 0x64b41c520c44f1c831a3082),(19,p 0x64b41c420c44f1c83162882),(200,p 0x64b41c420c44d1883162882),(200,p 0x64a41c420c44d1883162882),(19,p 0x5ca41c420c44d1883162882),(19,p 0x5c841c420c3cd1483162882),(57,p 0x5c841c420c3cb1483122082),(38,p 0x54841c420c3cb1483122082),(19,p 0x54841c420c34b1483122082),(915,p 0x22420e34910830e1882)] ?_
  decide +kernel

theorem step24780 : Forces 13 101 9 [1,0,2,0,0,5,8,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step55154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55155⟩, True.intro⟩, step55156⟩, step55157⟩, True.intro⟩, True.intro⟩, step55158⟩, True.intro⟩, step55159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24781 : Forces 13 101 9 [1,0,2,0,0,5,0,8,6,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d1883122082),(1,p 0x32629229482649cc3cd1883122082),(1,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step24782 : Forces 13 101 9 [1,0,2,0,0,5,0,0,6,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step11112 : Forces 13 101 8 [1,0,2,0,0,5,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step24776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24777⟩, True.intro⟩, step24778⟩, step24779⟩, True.intro⟩, step24780⟩, step24781⟩, True.intro⟩, step24782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4411 : Forces 13 101 7 [1,0,2,0,0,5,0,0,6,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11112
  decide +kernel

theorem step4412 : Forces 13 101 7 [1,0,2,0,0,5,0,0,0,6,3,4] [] Required := by
  refine priced 10000 [(247,p 0x32cae49cc44d1883122082),(40,p 0x32ca641cc44d1883122082),(94,p 0x32ba641cc44d1883122082),(507,p 0x32ba241cc44d1883122082),(40,p 0x32ba241cc3cd1483122082),(93,p 0x329a241cc3cd1083122082),(40,p 0x329a239cc3cd1083122082),(174,p 0x328a239cc3c910830e1882),(561,p 0x268a239cc34910830e1882),(173,p 0x2689e39cc34910830e1882)] ?_
  decide +kernel

theorem step1552 : Forces 13 101 6 [1,0,2,0,0,5,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step4405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4406⟩, True.intro⟩, step4407⟩, step4408⟩, True.intro⟩, step4409⟩, step4410⟩, step4411⟩, step4412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4413 : Forces 13 101 7 [1,0,2,0,0,0,5,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step4414 : Forces 13 101 7 [1,6,2,0,0,0,5,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4415 : Forces 13 101 7 [1,0,2,6,0,0,5,0,0,0,3,4] [] Required := by
  refine priced 10004 [(198,p 0x65964c41cba2414820a31a3082),(39,p 0x65964b41c99e39481ca3162882),(237,p 0x6595ca41c89e314818a3162882),(40,p 0x6595c941c89e314818a3122082),(277,p 0x6594c941c89e314814a3122082),(39,p 0x6594c941c89a314814a3122082),(296,p 0x6554c841c89a294814a3122082),(317,p 0x32aa6420e44d14a4122082)] ?_
  decide +kernel

theorem step24783 : Forces 13 101 9 [1,0,2,0,6,0,5,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step24784 : Forces 13 101 9 [1,8,2,0,6,0,5,0,0,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x32ba64a0e44731458a41842082102),(833,p 0x174c8420318c),(833,p 0x4c8420318c)] ?_
  decide +kernel

theorem step24785 : Forces 13 101 9 [1,0,2,8,6,0,5,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step24786 : Forces 13 101 9 [1,0,2,0,6,8,5,0,0,0,3,4] [] Required := by
  refine priced 10002 [(278,p 0x32ca64a0e250610828f1c83162882),(278,p 0x19653250710830b14830e1882),(1111,p 0x195d3250710830b14830e1882),(555,p 0xba6890838910830e1882)] ?_
  decide +kernel

theorem step55160 : Forces 13 101 10 [1,0,2,0,6,0,5,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55161 : Forces 13 101 10 [1,9,2,0,6,0,5,8,0,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x195c94a04a4e44731458a41842082102),(1666,p 0x5494a4318c)] ?_
  decide +kernel

theorem step55162 : Forces 13 101 10 [1,0,2,9,6,0,5,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step55163 : Forces 13 101 10 [1,0,2,0,6,9,5,8,0,0,3,4] [] Required := by
  refine priced 10001 [(85,p 0x1964c4a0624e312618929120831a3082),(169,p 0x1964c4a05a4e25261292911c831a3082),(339,p 0x1964c4a04a4e252612928f1883162882),(1187,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55164 : Forces 13 101 10 [1,0,2,0,6,0,5,8,9,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55165 : Forces 13 101 10 [1,0,2,0,6,0,5,8,0,9,3,4] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c890628d1883162882),(1,p 0x5c94a088e628b14830e1882),(1,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step24787 : Forces 13 101 9 [1,0,2,0,6,0,5,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step55160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55161⟩, True.intro⟩, step55162⟩, True.intro⟩, step55163⟩, True.intro⟩, True.intro⟩, step55164⟩, step55165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55166 : Forces 13 101 10 [1,0,2,0,6,0,5,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55167 : Forces 13 101 10 [1,9,2,0,6,0,5,0,8,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step55168 : Forces 13 101 10 [1,0,2,9,6,0,5,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107088 : Forces 13 101 11 [1,0,2,0,6,9,5,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107089 : Forces 13 101 11 [1,10,2,0,6,9,5,0,8,0,3,4] [] Required := by
  refine priced 9998 [(714,p 0xc98a495250712830841478e41852082902),(357,p 0xc96a4932107162906),(3215,p 0xa5284210)] ?_
  decide +kernel

theorem step107090 : Forces 13 101 11 [1,0,2,10,6,9,5,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107091 : Forces 13 101 11 [1,0,2,0,6,9,5,10,8,0,3,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step107092 : Forces 13 101 11 [1,0,2,0,6,9,5,0,8,10,3,4] [] Required := by
  refine priced 10000 [(48,p 0x325a0e290612829120831a3082),(104,p 0x325a0e290612828f1c831a3082),(48,p 0x325a0e290610828f1c831a3082),(19,p 0x325a0e210610828f1c83162882),(200,p 0x325a0e210610828d1883162882),(200,p 0x32520e210610828d1883162882),(19,p 0x2e520e210610828d1883162882),(19,p 0x17210710830d1483162882),(57,p 0x17210710830b1483122082),(57,p 0x15210710830b1483122082),(915,p 0x890838910830e1882)] ?_
  decide +kernel

theorem step55169 : Forces 13 101 10 [1,0,2,0,6,9,5,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step107088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107089⟩, True.intro⟩, step107090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107091⟩, True.intro⟩, step107092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55170 : Forces 13 101 10 [1,0,2,0,6,0,5,9,8,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55171 : Forces 13 101 10 [1,0,2,0,6,0,5,0,8,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24788 : Forces 13 101 9 [1,0,2,0,6,0,5,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step55166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55167⟩, True.intro⟩, step55168⟩, True.intro⟩, step55169⟩, True.intro⟩, step55170⟩, True.intro⟩, step55171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24789 : Forces 13 101 9 [1,0,2,0,6,0,5,0,0,8,3,4] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11113 : Forces 13 101 8 [1,0,2,0,6,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step24783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24784⟩, True.intro⟩, step24785⟩, True.intro⟩, step24786⟩, True.intro⟩, step24787⟩, step24788⟩, step24789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4416 : Forces 13 101 7 [1,0,2,0,6,0,5,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11113
  decide +kernel

theorem step4417 : Forces 13 101 7 [1,0,2,0,0,6,5,0,0,0,3,4] [] Required := by
  refine priced 10000 [(476,p 0x6594c941c4a0c44d1883122082),(238,p 0x6594c941c4a0c3cd1483122082),(238,p 0x6594c941c420c3cd1483122082),(238,p 0x6594c941c420c3cb1483122082),(715,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step24790 : Forces 13 101 9 [1,0,2,0,0,0,5,6,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step24791 : Forces 13 101 9 [1,8,2,0,0,0,5,6,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step24792 : Forces 13 101 9 [1,0,2,8,0,0,5,6,0,0,3,4] [] Required := by
  refine priced 10002 [(312,p 0x32c98940c49caa2414820a3162882),(782,p 0x32b92940949c89e294814a3122082),(156,p 0x32b92940949c89a294814a3122082),(156,p 0x195494a089a294814a3122082),(157,p 0x195494a0896294814a3122082)] ?_
  decide +kernel

theorem step55172 : Forces 13 101 10 [1,0,2,0,8,0,5,6,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step55173 : Forces 13 101 10 [1,9,2,0,8,0,5,6,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step55174 : Forces 13 101 10 [1,0,2,9,8,0,5,6,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step55175 : Forces 13 101 10 [1,0,2,0,8,9,5,6,0,0,3,4] [] Required := by
  refine priced 10001 [(85,p 0x1964c4a0624e312618929120831a3082),(169,p 0x1964c4a05a4e25261292911c831a3082),(339,p 0x1964c4a04a4e252612928f1883162882),(1187,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55176 : Forces 13 101 10 [1,0,2,0,8,0,5,6,9,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55177 : Forces 13 101 10 [1,0,2,0,8,0,5,6,0,9,3,4] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c890628d1883162882),(1,p 0x5c94a088e628b14830e1882),(1,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step24793 : Forces 13 101 9 [1,0,2,0,8,0,5,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step55172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55173⟩, True.intro⟩, step55174⟩, True.intro⟩, step55175⟩, True.intro⟩, True.intro⟩, step55176⟩, step55177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24794 : Forces 13 101 9 [1,0,2,0,0,8,5,6,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x32c98940c49c624c4d120831a3082),(953,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step24795 : Forces 13 101 9 [1,0,2,0,0,0,5,6,8,0,3,4] [] Required := by
  refine priced 10000 [(263,p 0x326292314818a3954cf1883162882),(526,p 0x326292314816a39344d1883162882),(395,p 0x16a51134910830e1882),(527,p 0xd2c910830e1882)] ?_
  decide +kernel

theorem step24796 : Forces 13 101 9 [1,0,2,0,0,0,5,6,0,8,3,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11114 : Forces 13 101 8 [1,0,2,0,0,0,5,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step24790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24791⟩, True.intro⟩, step24792⟩, step24793⟩, step24794⟩, True.intro⟩, True.intro⟩, step24795⟩, step24796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4418 : Forces 13 101 7 [1,0,2,0,0,0,5,6,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11114
  decide +kernel

theorem step24797 : Forces 13 101 9 [1,0,2,0,0,0,5,0,6,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step24798 : Forces 13 101 9 [1,8,2,0,0,0,5,0,6,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a)] ?_
  decide +kernel

theorem step24799 : Forces 13 101 9 [1,0,2,8,0,0,5,0,6,0,3,4] [] Required := by
  refine priced 10002 [(190,p 0x32629264b41c9a239481ca3162882),(245,p 0x32629254941c9a239481ca3162882),(108,p 0x3262924c941c99e314814a3122082),(544,p 0x3262924c941c99e294814a3122082),(109,p 0x3262924c941c89e294814a3122082),(217,p 0x325a924c941c796294814a3122082),(109,p 0x192d49264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step55178 : Forces 13 101 10 [1,0,2,0,8,0,5,0,6,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55179 : Forces 13 101 10 [1,9,2,0,8,0,5,0,6,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step55180 : Forces 13 101 10 [1,0,2,9,8,0,5,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107093 : Forces 13 101 11 [1,0,2,0,8,9,5,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107094 : Forces 13 101 11 [1,10,2,0,8,9,5,0,6,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x64c524992838841858a41842082102),(1666,p 0x4210)] ?_
  decide +kernel

theorem step107095 : Forces 13 101 11 [1,0,2,10,8,9,5,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107096 : Forces 13 101 11 [1,0,2,0,8,9,5,10,6,0,3,4] [] Required := by
  refine priced 10002 [(411,p 0x326292314814a38d1883162882),(222,p 0x19314918a40d1883162882),(126,p 0x19314916a40d1483162882),(159,p 0x192d4914a40b1483162882),(633,p 0x18a50910830e1882),(31,p 0x294a0e1882)] ?_
  decide +kernel

theorem step107097 : Forces 13 101 11 [1,0,2,0,8,9,5,0,6,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step55181 : Forces 13 101 10 [1,0,2,0,8,9,5,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step107093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107094⟩, True.intro⟩, step107095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107096⟩, True.intro⟩, step107097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55182 : Forces 13 101 10 [1,0,2,0,8,0,5,9,6,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55183 : Forces 13 101 10 [1,0,2,0,8,0,5,0,6,9,3,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step24800 : Forces 13 101 9 [1,0,2,0,8,0,5,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step55178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55179⟩, True.intro⟩, step55180⟩, True.intro⟩, step55181⟩, True.intro⟩, step55182⟩, True.intro⟩, step55183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24801 : Forces 13 101 9 [1,0,2,0,0,8,5,0,6,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3cb1483122082)] ?_
  decide +kernel

theorem step24802 : Forces 13 101 9 [1,0,2,0,0,0,5,8,6,0,3,4] [] Required := by
  refine priced 10000 [(263,p 0x326292314818a3954cf1883162882),(526,p 0x326292314816a39344d1883162882),(395,p 0x16a51134910830e1882),(527,p 0xd2c910830e1882)] ?_
  decide +kernel

theorem step24803 : Forces 13 101 9 [1,0,2,0,0,0,5,0,6,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step11115 : Forces 13 101 8 [1,0,2,0,0,0,5,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step24797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24798⟩, True.intro⟩, step24799⟩, step24800⟩, step24801⟩, True.intro⟩, step24802⟩, True.intro⟩, step24803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4419 : Forces 13 101 7 [1,0,2,0,0,0,5,0,6,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11115
  decide +kernel

theorem step4420 : Forces 13 101 7 [1,0,2,0,0,0,5,0,0,6,3,4] [] Required := by
  refine priced 10001 [(227,p 0x32c96839344f1c83162882),(455,p 0x32c96839144f1883162882),(1136,p 0x2a890838f34910830e1882)] ?_
  decide +kernel

theorem step1553 : Forces 13 101 6 [1,0,2,0,0,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step4413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4414⟩, True.intro⟩, step4415⟩, step4416⟩, step4417⟩, True.intro⟩, step4418⟩, step4419⟩, step4420⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
