import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25008 : Forces 13 101 9 [1,0,2,0,5,0,0,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step25009 : Forces 13 101 9 [1,8,2,0,5,0,0,0,6,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629265344731468a41852082902),(1,p 0x89e318c),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step25010 : Forces 13 101 9 [1,0,2,8,5,0,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step55457 : Forces 13 101 10 [1,0,2,0,5,8,0,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55458 : Forces 13 101 10 [1,9,2,0,5,8,0,0,6,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730739468c41852082902),(1,p 0x2d4a2239ce),(2,p 0x2239ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step55459 : Forces 13 101 10 [1,0,2,9,5,8,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107288 : Forces 13 101 11 [1,0,2,0,5,8,9,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107289 : Forces 13 101 11 [1,10,2,0,5,8,9,0,6,0,4,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107290 : Forces 13 101 11 [1,0,2,10,5,8,9,0,6,0,4,3] [] Required := by
  refine collision 2 5 5 7 17 ?_
  decide +kernel

theorem step107291 : Forces 13 101 11 [1,0,2,0,5,8,9,10,6,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107292 : Forces 13 101 11 [1,0,2,0,5,8,9,0,6,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55460 : Forces 13 101 10 [1,0,2,0,5,8,9,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step107288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107289⟩, True.intro⟩, step107290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107291⟩, True.intro⟩, step107292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55461 : Forces 13 101 10 [1,0,2,0,5,8,0,9,6,0,4,3] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step55462 : Forces 13 101 10 [1,0,2,0,5,8,0,0,6,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step25011 : Forces 13 101 9 [1,0,2,0,5,8,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step55457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55458⟩, True.intro⟩, step55459⟩, True.intro⟩, True.intro⟩, step55460⟩, step55461⟩, True.intro⟩, step55462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55463 : Forces 13 101 10 [1,0,2,0,5,0,8,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55464 : Forces 13 101 10 [1,9,2,0,5,0,8,0,6,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step55465 : Forces 13 101 10 [1,0,2,9,5,0,8,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107293 : Forces 13 101 11 [1,0,2,0,5,9,8,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step432923 : Forces 13 101 16 [1,10,2,0,5,9,8,0,6,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432924 : Forces 13 101 16 [1,10,2,15,5,9,8,0,6,0,4,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step444733 : Forces 13 101 17 [1,10,2,0,5,9,8,15,6,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444734 : Forces 13 101 17 [1,10,2,16,5,9,8,15,6,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step444735 : Forces 13 101 17 [1,10,2,0,5,9,8,15,6,16,4,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step432925 : Forces 13 101 16 [1,10,2,0,5,9,8,15,6,0,4,3] [] Required := by
  refine splitGap ?_ step444733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432926 : Forces 13 101 16 [1,10,2,0,5,9,8,0,6,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step405854 : Forces 13 101 15 [1,10,2,0,5,9,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step432923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432925⟩, True.intro⟩, step432926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352954 : Forces 13 101 14 [1,10,2,0,5,9,8,0,6,0,4,3] [] Required := by
  refine advance 4 6 ?_ step405854
  decide +kernel

theorem step261937 : Forces 13 101 13 [1,10,2,0,5,9,8,0,6,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352954
  decide +kernel

theorem step173674 : Forces 13 101 12 [1,10,2,0,5,9,8,0,6,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261937
  decide +kernel

theorem step107294 : Forces 13 101 11 [1,10,2,0,5,9,8,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173674
  decide +kernel

theorem step107295 : Forces 13 101 11 [1,0,2,10,5,9,8,0,6,0,4,3] [] Required := by
  refine collision 2 5 5 7 17 ?_
  decide +kernel

theorem step107296 : Forces 13 101 11 [1,0,2,0,5,9,8,10,6,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107297 : Forces 13 101 11 [1,0,2,0,5,9,8,0,6,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55466 : Forces 13 101 10 [1,0,2,0,5,9,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step107293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107294⟩, True.intro⟩, step107295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107296⟩, True.intro⟩, step107297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55467 : Forces 13 101 10 [1,0,2,0,5,0,8,9,6,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step55468 : Forces 13 101 10 [1,0,2,0,5,0,8,0,6,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25012 : Forces 13 101 9 [1,0,2,0,5,0,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step55463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55464⟩, True.intro⟩, step55465⟩, True.intro⟩, step55466⟩, True.intro⟩, step55467⟩, True.intro⟩, step55468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25013 : Forces 13 101 9 [1,0,2,0,5,0,0,8,6,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step25014 : Forces 13 101 9 [1,0,2,0,5,0,0,0,6,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step11348 : Forces 13 101 8 [1,0,2,0,5,0,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step25008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25009⟩, True.intro⟩, step25010⟩, True.intro⟩, step25011⟩, step25012⟩, step25013⟩, True.intro⟩, step25014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4563 : Forces 13 101 7 [1,0,2,0,5,0,0,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11348
  decide +kernel

theorem step4564 : Forces 13 101 7 [1,0,2,0,5,0,0,0,0,6,4,3] [] Required := by
  refine priced 10000 [(536,p 0x32caa890628d1883162882),(89,p 0x32aa288e628b14830e1882),(446,p 0x2e9a288e628b14830e1882),(179,p 0x2e9a278e628b14830e1882),(446,p 0x2a9a278e628b14830e1882),(268,p 0x4d144d18c50e1882)] ?_
  decide +kernel

theorem step4565 : Forces 13 101 7 [1,0,2,0,0,5,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step4566 : Forces 13 101 7 [1,6,2,0,0,5,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4567 : Forces 13 101 7 [1,0,2,6,0,5,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(1111,p 0x65955320e61e314818a3122082),(556,p 0x6554d120e61a294814a3122082),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step25015 : Forces 13 101 9 [1,0,2,0,6,5,0,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step25016 : Forces 13 101 9 [1,8,2,0,6,5,0,0,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step25017 : Forces 13 101 9 [1,0,2,8,6,5,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step25018 : Forces 13 101 9 [1,0,2,0,6,5,8,0,0,0,4,3] [] Required := by
  refine priced 10006 [(556,p 0x32cb2520e250612828f1c831a3082),(1111,p 0xcaa990838910830e1882)] ?_
  decide +kernel

theorem step55469 : Forces 13 101 10 [1,0,2,0,6,5,0,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55470 : Forces 13 101 10 [1,9,2,0,6,5,0,8,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55471 : Forces 13 101 10 [1,0,2,9,6,5,0,8,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55472 : Forces 13 101 10 [1,0,2,0,6,5,9,8,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step55473 : Forces 13 101 10 [1,0,2,0,6,5,0,8,9,0,4,3] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step107298 : Forces 13 101 11 [1,0,2,0,6,5,0,8,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step107299 : Forces 13 101 11 [1,10,2,0,6,5,0,8,0,9,4,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step107300 : Forces 13 101 11 [1,0,2,10,6,5,0,8,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step107301 : Forces 13 101 11 [1,0,2,0,6,5,10,8,0,9,4,3] [] Required := by
  refine priced 16 [(1,p 0x19292812938b14830e1882),(3,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step107302 : Forces 13 101 11 [1,0,2,0,6,5,0,8,10,9,4,3] [] Required := by
  refine priced 10002 [(411,p 0x1524e610728d1883162882),(222,p 0x1324e610728d1883162882),(126,p 0x1320e610728d1483162882),(159,p 0x1320e610728b1483162882),(601,p 0x890730910830e1882),(32,p 0x10738910830e1882),(31,p 0x20e70e1882)] ?_
  decide +kernel

theorem step55474 : Forces 13 101 10 [1,0,2,0,6,5,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step107298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107299⟩, True.intro⟩, step107300⟩, True.intro⟩, True.intro⟩, step107301⟩, True.intro⟩, step107302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25019 : Forces 13 101 9 [1,0,2,0,6,5,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step55469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55470⟩, True.intro⟩, step55471⟩, True.intro⟩, True.intro⟩, step55472⟩, True.intro⟩, step55473⟩, step55474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55475 : Forces 13 101 10 [1,0,2,0,6,5,0,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55476 : Forces 13 101 10 [1,9,2,0,6,5,0,0,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55477 : Forces 13 101 10 [1,0,2,9,6,5,0,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step107303 : Forces 13 101 11 [1,0,2,0,6,5,9,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107304 : Forces 13 101 11 [1,10,2,0,6,5,9,0,8,0,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step107305 : Forces 13 101 11 [1,0,2,10,6,5,9,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107306 : Forces 13 101 11 [1,0,2,0,6,5,9,10,8,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107307 : Forces 13 101 11 [1,0,2,0,6,5,9,0,8,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step55478 : Forces 13 101 10 [1,0,2,0,6,5,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step107303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107304⟩, True.intro⟩, step107305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107306⟩, True.intro⟩, step107307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55479 : Forces 13 101 10 [1,0,2,0,6,5,0,9,8,0,4,3] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step55480 : Forces 13 101 10 [1,0,2,0,6,5,0,0,8,9,4,3] [] Required := by
  refine priced 10000 [(238,p 0x65728e612728f1c831a3082),(952,p 0x4d11ce60e728d14830e1882),(953,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step25020 : Forces 13 101 9 [1,0,2,0,6,5,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step55475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55476⟩, True.intro⟩, step55477⟩, True.intro⟩, True.intro⟩, step55478⟩, step55479⟩, True.intro⟩, step55480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25021 : Forces 13 101 9 [1,0,2,0,6,5,0,0,0,8,4,3] [] Required := by
  refine priced 10002 [(333,p 0x1965320e610728d1883162882),(334,p 0x195d320e610728d1883122082),(1000,p 0x174d120e60e728b14830e1882),(333,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step11349 : Forces 13 101 8 [1,0,2,0,6,5,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step25015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25016⟩, True.intro⟩, step25017⟩, True.intro⟩, True.intro⟩, step25018⟩, step25019⟩, step25020⟩, step25021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4568 : Forces 13 101 7 [1,0,2,0,6,5,0,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11349
  decide +kernel

theorem step25022 : Forces 13 101 9 [1,0,2,0,0,5,6,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step25023 : Forces 13 101 9 [1,8,2,0,0,5,6,0,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step25024 : Forces 13 101 9 [1,0,2,8,0,5,6,0,0,0,4,3] [] Required := by
  refine priced 40 [(1,p 0x32caa4a0e25062239481ca3122082),(3,p 0x32caa4a0e25061e314818a3122082),(1,p 0x32ca64a0e21061e314814a3122082),(1,p 0x65344841c420c18a5122082),(1,p 0x65344841c420c14a50e1882)] ?_
  decide +kernel

theorem step25025 : Forces 13 101 9 [1,0,2,0,8,5,6,0,0,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32ca64a0e250610828d1883122082),(1,p 0x19553210710830910830e1882),(1,p 0xcaa890838910830e1882)] ?_
  decide +kernel

theorem step25026 : Forces 13 101 9 [1,0,2,0,0,5,6,8,0,0,4,3] [] Required := by
  refine priced 10005 [(391,p 0x32c98940c49c624c4d120831e3882),(234,p 0x195494a04a4e3c91083122082),(78,p 0x195494a04a4e3491083122082),(313,p 0x195494a04a4e34910830e1882),(312,p 0xca64a5034910830e1882),(234,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step55481 : Forces 13 101 10 [1,0,2,0,0,5,6,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55482 : Forces 13 101 10 [1,9,2,0,0,5,6,0,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step55483 : Forces 13 101 10 [1,0,2,9,0,5,6,0,8,0,4,3] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step107308 : Forces 13 101 11 [1,0,2,0,9,5,6,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107309 : Forces 13 101 11 [1,10,2,0,9,5,6,0,8,0,4,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step107310 : Forces 13 101 11 [1,0,2,10,9,5,6,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107311 : Forces 13 101 11 [1,0,2,0,9,5,6,10,8,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107312 : Forces 13 101 11 [1,0,2,0,9,5,6,0,8,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step55484 : Forces 13 101 10 [1,0,2,0,9,5,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step107308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107309⟩, True.intro⟩, step107310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107311⟩, True.intro⟩, step107312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55485 : Forces 13 101 10 [1,0,2,0,0,5,6,9,8,0,4,3] [] Required := by
  refine priced 10001 [(10,p 0xc98a48c520628e4cf1c83162882),(98,p 0x64c524529044f1c83162882),(188,p 0x64c524529044d1483122082),(532,p 0x64c524529044b1483122082),(99,p 0x325a9244b1483122082),(187,p 0x325a923cb1483122082),(346,p 0x325a923cb1483121882),(187,p 0x325a923cb1083121882),(20,p 0x62941ca50e1882),(118,p 0x14a50e1082)] ?_
  decide +kernel

theorem step55486 : Forces 13 101 10 [1,0,2,0,0,5,6,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step25027 : Forces 13 101 9 [1,0,2,0,0,5,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step55481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55482⟩, True.intro⟩, step55483⟩, step55484⟩, True.intro⟩, True.intro⟩, step55485⟩, True.intro⟩, step55486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25028 : Forces 13 101 9 [1,0,2,0,0,5,6,0,0,8,4,3] [] Required := by
  refine priced 10000 [(357,p 0x1964a41c4a0c44f1c83122082),(357,p 0x195c941c4a0c44f1c83122082),(1429,p 0xaa2420e34910830e1882)] ?_
  decide +kernel

theorem step11350 : Forces 13 101 8 [1,0,2,0,0,5,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step25022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25023⟩, True.intro⟩, step25024⟩, step25025⟩, True.intro⟩, True.intro⟩, step25026⟩, step25027⟩, step25028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4569 : Forces 13 101 7 [1,0,2,0,0,5,6,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11350
  decide +kernel

theorem step25029 : Forces 13 101 9 [1,0,2,0,0,5,0,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step25030 : Forces 13 101 9 [1,8,2,0,0,5,0,6,0,0,4,3] [] Required := by
  refine priced 9999 [(714,p 0x32c98941324e62268c41852082902),(1072,p 0xca64a504473986922106),(357,p 0xaa64a504473986922106)] ?_
  decide +kernel

theorem step25031 : Forces 13 101 9 [1,0,2,8,0,5,0,6,0,0,4,3] [] Required := by
  refine priced 9999 [(163,p 0x32c98941930e626414820a31a3082),(338,p 0x32c98941324e61e314818a3122082),(351,p 0x32b92941320e61a314818a3122082),(689,p 0x32a92941120e61a294814a3122082),(25,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step55487 : Forces 13 101 10 [1,0,2,0,8,5,0,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55488 : Forces 13 101 10 [1,9,2,0,8,5,0,6,0,0,4,3] [] Required := by
  refine priced 9999 [(385,p 0x1964c4a0992730839468c41852082902),(384,p 0x1964b4a0992730839468c41852082902),(1154,p 0x3299294111ce6122106),(385,p 0x94a439ce)] ?_
  decide +kernel

theorem step55489 : Forces 13 101 10 [1,0,2,9,8,5,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step55490 : Forces 13 101 10 [1,0,2,0,8,5,9,6,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step55491 : Forces 13 101 10 [1,0,2,0,8,5,0,6,9,0,4,3] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step55492 : Forces 13 101 10 [1,0,2,0,8,5,0,6,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step25032 : Forces 13 101 9 [1,0,2,0,8,5,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step55487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55488⟩, True.intro⟩, step55489⟩, True.intro⟩, True.intro⟩, step55490⟩, True.intro⟩, step55491⟩, step55492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25033 : Forces 13 101 9 [1,0,2,0,0,5,8,6,0,0,4,3] [] Required := by
  refine priced 10005 [(391,p 0x32c98940c49c624c4d120831e3882),(234,p 0x195494a04a4e3c91083122082),(78,p 0x195494a04a4e3491083122082),(313,p 0x195494a04a4e34910830e1882),(312,p 0xca64a5034910830e1882),(234,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step25034 : Forces 13 101 9 [1,0,2,0,0,5,0,6,8,0,4,3] [] Required := by
  refine priced 10000 [(455,p 0x32629231482649cc44d1883162882),(454,p 0x32629231482649cc44d1883122082),(909,p 0x2d4a2239cc34910830e1882)] ?_
  decide +kernel

theorem step25035 : Forces 13 101 9 [1,0,2,0,0,5,0,6,0,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x192d282641cc44d1883122082),(1,p 0x1325282239cc34910830e1882)] ?_
  decide +kernel

theorem step11351 : Forces 13 101 8 [1,0,2,0,0,5,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step25029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25030⟩, True.intro⟩, step25031⟩, step25032⟩, True.intro⟩, step25033⟩, True.intro⟩, step25034⟩, step25035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4570 : Forces 13 101 7 [1,0,2,0,0,5,0,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11351
  decide +kernel

theorem step25036 : Forces 13 101 9 [1,0,2,0,0,5,0,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step25037 : Forces 13 101 9 [1,8,2,0,0,5,0,0,6,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x16a5133c73986922106)] ?_
  decide +kernel

theorem step25038 : Forces 13 101 9 [1,0,2,8,0,5,0,0,6,0,4,3] [] Required := by
  refine priced 10002 [(1333,p 0x32629255324e61e314818a3122082),(334,p 0xb52899e39cc18a5122082)] ?_
  decide +kernel

theorem step55493 : Forces 13 101 10 [1,0,2,0,8,5,0,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55494 : Forces 13 101 10 [1,9,2,0,8,5,0,0,6,0,4,3] [] Required := by
  refine priced 9999 [(333,p 0x19314932992730939478e41862083102),(667,p 0x1931492a990730739468c41842082102),(2333,p 0x294a2239ce)] ?_
  decide +kernel

theorem step55495 : Forces 13 101 10 [1,0,2,9,8,5,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107313 : Forces 13 101 11 [1,0,2,0,8,5,9,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107314 : Forces 13 101 11 [1,10,2,0,8,5,9,0,6,0,4,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107315 : Forces 13 101 11 [1,0,2,10,8,5,9,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107316 : Forces 13 101 11 [1,0,2,0,8,5,9,10,6,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107317 : Forces 13 101 11 [1,0,2,0,8,5,9,0,6,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step55496 : Forces 13 101 10 [1,0,2,0,8,5,9,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step107313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107314⟩, True.intro⟩, step107315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107316⟩, True.intro⟩, step107317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55497 : Forces 13 101 10 [1,0,2,0,8,5,0,9,6,0,4,3] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step55498 : Forces 13 101 10 [1,0,2,0,8,5,0,0,6,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step25039 : Forces 13 101 9 [1,0,2,0,8,5,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step55493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55494⟩, True.intro⟩, step55495⟩, True.intro⟩, True.intro⟩, step55496⟩, step55497⟩, True.intro⟩, step55498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55499 : Forces 13 101 10 [1,0,2,0,0,5,8,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55500 : Forces 13 101 10 [1,9,2,0,0,5,8,0,6,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step55501 : Forces 13 101 10 [1,0,2,9,0,5,8,0,6,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step107318 : Forces 13 101 11 [1,0,2,0,9,5,8,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107319 : Forces 13 101 11 [1,10,2,0,9,5,8,0,6,0,4,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step107320 : Forces 13 101 11 [1,0,2,10,9,5,8,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107321 : Forces 13 101 11 [1,0,2,0,9,5,8,10,6,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107322 : Forces 13 101 11 [1,0,2,0,9,5,8,0,6,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step55502 : Forces 13 101 10 [1,0,2,0,9,5,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step107318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107319⟩, True.intro⟩, step107320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107321⟩, True.intro⟩, step107322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55503 : Forces 13 101 10 [1,0,2,0,0,5,8,9,6,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c5245a9044d1883122082),(1,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step55504 : Forces 13 101 10 [1,0,2,0,0,5,8,0,6,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step25040 : Forces 13 101 9 [1,0,2,0,0,5,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step55499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55500⟩, True.intro⟩, step55501⟩, step55502⟩, True.intro⟩, True.intro⟩, step55503⟩, True.intro⟩, step55504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55505 : Forces 13 101 10 [1,0,2,0,0,5,0,8,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step55506 : Forces 13 101 10 [1,9,2,0,0,5,0,8,6,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e61e68c41842082102),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step55507 : Forces 13 101 10 [1,0,2,9,0,5,0,8,6,0,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x19314914a41324e61e314818a3122082),(357,p 0xe1882)] ?_
  decide +kernel

theorem step55508 : Forces 13 101 10 [1,0,2,0,9,5,0,8,6,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step55509 : Forces 13 101 10 [1,0,2,0,0,5,9,8,6,0,4,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step55510 : Forces 13 101 10 [1,0,2,0,0,5,0,8,6,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step25041 : Forces 13 101 9 [1,0,2,0,0,5,0,8,6,0,4,3] [] Required := by
  refine splitGap ?_ step55505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55506⟩, True.intro⟩, step55507⟩, step55508⟩, True.intro⟩, step55509⟩, True.intro⟩, True.intro⟩, step55510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25042 : Forces 13 101 9 [1,0,2,0,0,5,0,0,6,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step11352 : Forces 13 101 8 [1,0,2,0,0,5,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step25036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25037⟩, True.intro⟩, step25038⟩, step25039⟩, True.intro⟩, step25040⟩, step25041⟩, True.intro⟩, step25042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4571 : Forces 13 101 7 [1,0,2,0,0,5,0,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11352
  decide +kernel

theorem step4572 : Forces 13 101 7 [1,0,2,0,0,5,0,0,0,6,4,3] [] Required := by
  refine priced 10002 [(364,p 0x32caa49cc44d1883122082),(91,p 0x32ca241cc44d1883122082),(454,p 0x32aa241cc44d1883122082),(91,p 0x32aa241cc3cd1883122082),(1000,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step1606 : Forces 13 101 6 [1,0,2,0,0,5,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step4565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4566⟩, True.intro⟩, step4567⟩, step4568⟩, True.intro⟩, step4569⟩, step4570⟩, step4571⟩, step4572⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
