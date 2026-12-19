import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step438 : Forces 13 101 5 [1,0,2,0,0,0,0,0,0,4,0,3] [] Required := by
  refine priced 40 [(2,p 0x3262d465955344f1883162882),(1,p 0x3262d465955144d1883162882),(4,p 0x3262d455144f34910830e1882)] ?_
  decide +kernel

theorem step1602 : Forces 13 101 6 [1,0,2,0,0,0,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step1603 : Forces 13 101 6 [1,5,2,0,0,0,0,0,0,0,4,3] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step1604 : Forces 13 101 6 [1,0,2,5,0,0,0,0,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step4557 : Forces 13 101 7 [1,0,2,0,5,0,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step4558 : Forces 13 101 7 [1,6,2,0,5,0,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4559 : Forces 13 101 7 [1,0,2,6,5,0,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step24987 : Forces 13 101 9 [1,0,2,0,5,6,0,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step24988 : Forces 13 101 9 [1,8,2,0,5,6,0,0,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step24989 : Forces 13 101 9 [1,0,2,8,5,6,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step55397 : Forces 13 101 10 [1,0,2,0,5,6,8,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step55398 : Forces 13 101 10 [1,9,2,0,5,6,8,0,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55399 : Forces 13 101 10 [1,0,2,9,5,6,8,0,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step55400 : Forces 13 101 10 [1,0,2,0,5,6,8,9,0,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step107235 : Forces 13 101 11 [1,0,2,0,5,6,8,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107236 : Forces 13 101 11 [1,10,2,0,5,6,8,0,9,0,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step107237 : Forces 13 101 11 [1,0,2,10,5,6,8,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107238 : Forces 13 101 11 [1,0,2,0,5,6,8,10,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step107239 : Forces 13 101 11 [1,0,2,0,5,6,8,0,9,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step55401 : Forces 13 101 10 [1,0,2,0,5,6,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step107235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107236⟩, True.intro⟩, step107237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107238⟩, True.intro⟩, step107239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55402 : Forces 13 101 10 [1,0,2,0,5,6,8,0,0,9,4,3] [] Required := by
  refine priced 16 [(3,p 0x653210710830b14830e1882),(1,p 0x4d1210710830b14830e1882)] ?_
  decide +kernel

theorem step24990 : Forces 13 101 9 [1,0,2,0,5,6,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step55397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55398⟩, True.intro⟩, step55399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55400⟩, step55401⟩, step55402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55403 : Forces 13 101 10 [1,0,2,0,5,6,0,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55404 : Forces 13 101 10 [1,9,2,0,5,6,0,8,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55405 : Forces 13 101 10 [1,0,2,9,5,6,0,8,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55406 : Forces 13 101 10 [1,0,2,0,5,6,9,8,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step55407 : Forces 13 101 10 [1,0,2,0,5,6,0,8,9,0,4,3] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step107240 : Forces 13 101 11 [1,0,2,0,5,6,0,8,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step107241 : Forces 13 101 11 [1,10,2,0,5,6,0,8,0,9,4,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step107242 : Forces 13 101 11 [1,0,2,10,5,6,0,8,0,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step107243 : Forces 13 101 11 [1,0,2,0,5,6,10,8,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step107244 : Forces 13 101 11 [1,0,2,0,5,6,0,8,10,9,4,3] [] Required := by
  refine priced 10002 [(411,p 0x1524e610728d1883162882),(222,p 0x1324e610728d1883162882),(126,p 0x1320e610728d1483162882),(159,p 0x1320e610728b1483162882),(601,p 0x890730910830e1882),(32,p 0x10738910830e1882),(31,p 0x20e70e1882)] ?_
  decide +kernel

theorem step55408 : Forces 13 101 10 [1,0,2,0,5,6,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step107240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107241⟩, True.intro⟩, step107242⟩, True.intro⟩, True.intro⟩, step107243⟩, True.intro⟩, step107244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24991 : Forces 13 101 9 [1,0,2,0,5,6,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step55403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55404⟩, True.intro⟩, step55405⟩, True.intro⟩, True.intro⟩, step55406⟩, True.intro⟩, step55407⟩, step55408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55409 : Forces 13 101 10 [1,0,2,0,5,6,0,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55410 : Forces 13 101 10 [1,9,2,0,5,6,0,0,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55411 : Forces 13 101 10 [1,0,2,9,5,6,0,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step107245 : Forces 13 101 11 [1,0,2,0,5,6,9,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107246 : Forces 13 101 11 [1,10,2,0,5,6,9,0,8,0,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step107247 : Forces 13 101 11 [1,0,2,10,5,6,9,0,8,0,4,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step107248 : Forces 13 101 11 [1,0,2,0,5,6,9,10,8,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107249 : Forces 13 101 11 [1,0,2,0,5,6,9,0,8,10,4,3] [] Required := by
  refine priced 10006 [(556,p 0x32520e250612828f1c831a3082),(1111,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step55412 : Forces 13 101 10 [1,0,2,0,5,6,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step107245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107246⟩, True.intro⟩, step107247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107248⟩, True.intro⟩, step107249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55413 : Forces 13 101 10 [1,0,2,0,5,6,0,9,8,0,4,3] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step55414 : Forces 13 101 10 [1,0,2,0,5,6,0,0,8,9,4,3] [] Required := by
  refine priced 10000 [(238,p 0x65728e612728f1c831a3082),(952,p 0x4d11ce60e728d14830e1882),(953,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step24992 : Forces 13 101 9 [1,0,2,0,5,6,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step55409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55410⟩, True.intro⟩, step55411⟩, True.intro⟩, True.intro⟩, step55412⟩, step55413⟩, True.intro⟩, step55414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24993 : Forces 13 101 9 [1,0,2,0,5,6,0,0,0,8,4,3] [] Required := by
  refine priced 10002 [(333,p 0x1965320e610728d1883162882),(334,p 0x195d320e610728d1883122082),(1000,p 0x174d120e60e728b14830e1882),(333,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step11345 : Forces 13 101 8 [1,0,2,0,5,6,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step24987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24988⟩, True.intro⟩, step24989⟩, True.intro⟩, True.intro⟩, step24990⟩, step24991⟩, step24992⟩, step24993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4560 : Forces 13 101 7 [1,0,2,0,5,6,0,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11345
  decide +kernel

theorem step24994 : Forces 13 101 9 [1,0,2,0,5,0,6,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step24995 : Forces 13 101 9 [1,8,2,0,5,0,6,0,0,0,4,3] [] Required := by
  refine priced 10001 [(833,p 0x32ca64a0e44731458a41852082902),(834,p 0xca6990838f1cc5162906),(2500,p 0x154c8420318c),(833,p 0x264210)] ?_
  decide +kernel

theorem step24996 : Forces 13 101 9 [1,0,2,8,5,0,6,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step55415 : Forces 13 101 10 [1,0,2,0,5,8,6,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step55416 : Forces 13 101 10 [1,9,2,0,5,8,6,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x5532108122106),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step55417 : Forces 13 101 10 [1,0,2,9,5,8,6,0,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step55418 : Forces 13 101 10 [1,0,2,0,5,8,6,9,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step107250 : Forces 13 101 11 [1,0,2,0,5,8,6,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107251 : Forces 13 101 11 [1,10,2,0,5,8,6,0,9,0,4,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107252 : Forces 13 101 11 [1,0,2,10,5,8,6,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107253 : Forces 13 101 11 [1,0,2,0,5,8,6,10,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step107254 : Forces 13 101 11 [1,0,2,0,5,8,6,0,9,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step55419 : Forces 13 101 10 [1,0,2,0,5,8,6,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step107250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107251⟩, True.intro⟩, step107252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107253⟩, True.intro⟩, step107254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55420 : Forces 13 101 10 [1,0,2,0,5,8,6,0,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step24997 : Forces 13 101 9 [1,0,2,0,5,8,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step55415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55416⟩, True.intro⟩, step55417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55418⟩, step55419⟩, step55420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55421 : Forces 13 101 10 [1,0,2,0,5,0,6,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step352937 : Forces 13 101 14 [1,9,2,0,5,0,6,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step352938 : Forces 13 101 14 [1,9,2,13,5,0,6,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step352939 : Forces 13 101 14 [1,9,2,0,5,13,6,8,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step432895 : Forces 13 101 16 [1,9,2,0,5,0,6,8,13,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432896 : Forces 13 101 16 [1,9,2,15,5,0,6,8,13,0,4,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step432897 : Forces 13 101 16 [1,9,2,0,5,15,6,8,13,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step444715 : Forces 13 101 17 [1,9,2,0,5,0,6,8,13,15,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444716 : Forces 13 101 17 [1,9,2,16,5,0,6,8,13,15,4,3] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step444717 : Forces 13 101 17 [1,9,2,0,5,16,6,8,13,15,4,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step432898 : Forces 13 101 16 [1,9,2,0,5,0,6,8,13,15,4,3] [] Required := by
  refine splitGap ?_ step444715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444716⟩, True.intro⟩, step444717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405836 : Forces 13 101 15 [1,9,2,0,5,0,6,8,13,0,4,3] [] Required := by
  refine splitGap ?_ step432895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432896⟩, True.intro⟩, step432897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352940 : Forces 13 101 14 [1,9,2,0,5,0,6,8,13,0,4,3] [] Required := by
  refine advance 6 8 ?_ step405836
  decide +kernel

theorem step432899 : Forces 13 101 16 [1,9,2,0,5,0,6,8,0,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step432900 : Forces 13 101 16 [1,9,2,15,5,0,6,8,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step432901 : Forces 13 101 16 [1,9,2,0,5,15,6,8,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step444718 : Forces 13 101 17 [1,9,2,0,5,0,6,8,15,13,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444719 : Forces 13 101 17 [1,9,2,16,5,0,6,8,15,13,4,3] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step444720 : Forces 13 101 17 [1,9,2,0,5,16,6,8,15,13,4,3] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step432902 : Forces 13 101 16 [1,9,2,0,5,0,6,8,15,13,4,3] [] Required := by
  refine splitGap ?_ step444718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444719⟩, True.intro⟩, step444720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405837 : Forces 13 101 15 [1,9,2,0,5,0,6,8,0,13,4,3] [] Required := by
  refine splitGap ?_ step432899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432900⟩, True.intro⟩, step432901⟩, True.intro⟩, True.intro⟩, step432902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352941 : Forces 13 101 14 [1,9,2,0,5,0,6,8,0,13,4,3] [] Required := by
  refine advance 6 8 ?_ step405837
  decide +kernel

theorem step261932 : Forces 13 101 13 [1,9,2,0,5,0,6,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step352937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352938⟩, True.intro⟩, step352939⟩, True.intro⟩, True.intro⟩, step352940⟩, step352941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173669 : Forces 13 101 12 [1,9,2,0,5,0,6,8,0,0,4,3] [] Required := by
  refine advance 0 3 ?_ step261932
  decide +kernel

theorem step107255 : Forces 13 101 11 [1,9,2,0,5,0,6,8,0,0,4,3] [] Required := by
  refine advance 1 3 ?_ step173669
  decide +kernel

theorem step55422 : Forces 13 101 10 [1,9,2,0,5,0,6,8,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step107255
  decide +kernel

theorem step55423 : Forces 13 101 10 [1,0,2,9,5,0,6,8,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step55424 : Forces 13 101 10 [1,0,2,0,5,9,6,8,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step107256 : Forces 13 101 11 [1,0,2,0,5,0,6,8,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step432903 : Forces 13 101 16 [1,10,2,0,5,0,6,8,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432904 : Forces 13 101 16 [1,10,2,15,5,0,6,8,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step444721 : Forces 13 101 17 [1,10,2,0,5,15,6,8,9,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444722 : Forces 13 101 17 [1,10,2,16,5,15,6,8,9,0,4,3] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step444723 : Forces 13 101 17 [1,10,2,0,5,15,6,8,9,16,4,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step432905 : Forces 13 101 16 [1,10,2,0,5,15,6,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step444721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432906 : Forces 13 101 16 [1,10,2,0,5,0,6,8,9,15,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step405838 : Forces 13 101 15 [1,10,2,0,5,0,6,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step432903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432904⟩, True.intro⟩, step432905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352942 : Forces 13 101 14 [1,10,2,0,5,0,6,8,9,0,4,3] [] Required := by
  refine advance 6 8 ?_ step405838
  decide +kernel

theorem step261933 : Forces 13 101 13 [1,10,2,0,5,0,6,8,9,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352942
  decide +kernel

theorem step173670 : Forces 13 101 12 [1,10,2,0,5,0,6,8,9,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261933
  decide +kernel

theorem step107257 : Forces 13 101 11 [1,10,2,0,5,0,6,8,9,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173670
  decide +kernel

theorem step107258 : Forces 13 101 11 [1,0,2,10,5,0,6,8,9,0,4,3] [] Required := by
  refine collision 2 5 7 9 17 ?_
  decide +kernel

theorem step107259 : Forces 13 101 11 [1,0,2,0,5,10,6,8,9,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107260 : Forces 13 101 11 [1,0,2,0,5,0,6,8,9,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step55425 : Forces 13 101 10 [1,0,2,0,5,0,6,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step107256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107257⟩, True.intro⟩, step107258⟩, True.intro⟩, step107259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107261 : Forces 13 101 11 [1,0,2,0,5,0,6,8,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107262 : Forces 13 101 11 [1,10,2,0,5,0,6,8,0,9,4,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step107263 : Forces 13 101 11 [1,0,2,10,5,0,6,8,0,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step107264 : Forces 13 101 11 [1,0,2,0,5,10,6,8,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step107265 : Forces 13 101 11 [1,0,2,0,5,0,6,8,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step55426 : Forces 13 101 10 [1,0,2,0,5,0,6,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step107261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107262⟩, True.intro⟩, step107263⟩, True.intro⟩, step107264⟩, True.intro⟩, True.intro⟩, step107265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24998 : Forces 13 101 9 [1,0,2,0,5,0,6,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step55421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55422⟩, True.intro⟩, step55423⟩, True.intro⟩, step55424⟩, True.intro⟩, True.intro⟩, step55425⟩, step55426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55427 : Forces 13 101 10 [1,0,2,0,5,0,6,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step352943 : Forces 13 101 14 [1,9,2,0,5,0,6,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step352944 : Forces 13 101 14 [1,9,2,13,5,0,6,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step405839 : Forces 13 101 15 [1,9,2,0,5,13,6,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405840 : Forces 13 101 15 [1,9,2,14,5,13,6,0,8,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step432907 : Forces 13 101 16 [1,9,2,0,5,13,6,14,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432908 : Forces 13 101 16 [1,9,2,15,5,13,6,14,8,0,4,3] [] Required := by
  refine collision 2 5 7 9 22 ?_
  decide +kernel

theorem step432909 : Forces 13 101 16 [1,9,2,0,5,13,6,14,8,15,4,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step405841 : Forces 13 101 15 [1,9,2,0,5,13,6,14,8,0,4,3] [] Required := by
  refine splitGap ?_ step432907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405842 : Forces 13 101 15 [1,9,2,0,5,13,6,0,8,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step352945 : Forces 13 101 14 [1,9,2,0,5,13,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step405839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405841⟩, True.intro⟩, step405842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405843 : Forces 13 101 15 [1,9,2,0,5,0,6,13,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405844 : Forces 13 101 15 [1,9,2,14,5,0,6,13,8,0,4,3] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step405845 : Forces 13 101 15 [1,9,2,0,5,14,6,13,8,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step405846 : Forces 13 101 15 [1,9,2,0,5,0,6,13,8,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step352946 : Forces 13 101 14 [1,9,2,0,5,0,6,13,8,0,4,3] [] Required := by
  refine splitGap ?_ step405843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405844⟩, True.intro⟩, step405845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352947 : Forces 13 101 14 [1,9,2,0,5,0,6,0,8,13,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step261934 : Forces 13 101 13 [1,9,2,0,5,0,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step352943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352944⟩, True.intro⟩, step352945⟩, True.intro⟩, step352946⟩, True.intro⟩, step352947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173671 : Forces 13 101 12 [1,9,2,0,5,0,6,0,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step261934
  decide +kernel

theorem step107266 : Forces 13 101 11 [1,9,2,0,5,0,6,0,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step173671
  decide +kernel

theorem step55428 : Forces 13 101 10 [1,9,2,0,5,0,6,0,8,0,4,3] [] Required := by
  refine advance 0 2 ?_ step107266
  decide +kernel

theorem step55429 : Forces 13 101 10 [1,0,2,9,5,0,6,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107267 : Forces 13 101 11 [1,0,2,0,5,9,6,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107268 : Forces 13 101 11 [1,10,2,0,5,9,6,0,8,0,4,3] [] Required := by
  refine priced 9998 [(714,p 0xc98a495250712830841478e41852082902),(357,p 0xc96a4932107162906),(3215,p 0xa5284210)] ?_
  decide +kernel

theorem step107269 : Forces 13 101 11 [1,0,2,10,5,9,6,0,8,0,4,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step107270 : Forces 13 101 11 [1,0,2,0,5,9,6,10,8,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107271 : Forces 13 101 11 [1,0,2,0,5,9,6,0,8,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step55430 : Forces 13 101 10 [1,0,2,0,5,9,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step107267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107268⟩, True.intro⟩, step107269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107270⟩, True.intro⟩, step107271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107272 : Forces 13 101 11 [1,0,2,0,5,0,6,9,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step405847 : Forces 13 101 15 [1,10,2,0,5,0,6,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405848 : Forces 13 101 15 [1,10,2,14,5,0,6,9,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444724 : Forces 13 101 17 [1,10,2,0,5,14,6,9,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444725 : Forces 13 101 17 [1,10,2,16,5,14,6,9,8,0,4,3] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step444726 : Forces 13 101 17 [1,10,2,0,5,14,6,9,8,16,4,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step432910 : Forces 13 101 16 [1,10,2,0,5,14,6,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step444724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405849 : Forces 13 101 15 [1,10,2,0,5,14,6,9,8,0,4,3] [] Required := by
  refine advance 6 8 ?_ step432910
  decide +kernel

theorem step405850 : Forces 13 101 15 [1,10,2,0,5,0,6,9,8,14,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step352948 : Forces 13 101 14 [1,10,2,0,5,0,6,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step405847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405848⟩, True.intro⟩, step405849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261935 : Forces 13 101 13 [1,10,2,0,5,0,6,9,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352948
  decide +kernel

theorem step173672 : Forces 13 101 12 [1,10,2,0,5,0,6,9,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261935
  decide +kernel

theorem step107273 : Forces 13 101 11 [1,10,2,0,5,0,6,9,8,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173672
  decide +kernel

theorem step107274 : Forces 13 101 11 [1,0,2,10,5,0,6,9,8,0,4,3] [] Required := by
  refine collision 2 5 7 9 17 ?_
  decide +kernel

theorem step107275 : Forces 13 101 11 [1,0,2,0,5,10,6,9,8,0,4,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step107276 : Forces 13 101 11 [1,0,2,0,5,0,6,9,8,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step55431 : Forces 13 101 10 [1,0,2,0,5,0,6,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step107272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107273⟩, True.intro⟩, step107274⟩, True.intro⟩, step107275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55432 : Forces 13 101 10 [1,0,2,0,5,0,6,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24999 : Forces 13 101 9 [1,0,2,0,5,0,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step55427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55428⟩, True.intro⟩, step55429⟩, True.intro⟩, step55430⟩, True.intro⟩, step55431⟩, True.intro⟩, step55432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55433 : Forces 13 101 10 [1,0,2,0,5,0,6,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step55434 : Forces 13 101 10 [1,9,2,0,5,0,6,0,0,8,4,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step55435 : Forces 13 101 10 [1,0,2,9,5,0,6,0,0,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x659250726418a1cc4162882),(1,p 0x653250722398a18c4122082),(1,p 0x26990838f18c50e1882)] ?_
  decide +kernel

theorem step55436 : Forces 13 101 10 [1,0,2,0,5,9,6,0,0,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step55437 : Forces 13 101 10 [1,0,2,0,5,0,6,9,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step55438 : Forces 13 101 10 [1,0,2,0,5,0,6,0,9,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25000 : Forces 13 101 9 [1,0,2,0,5,0,6,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step55433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55434⟩, True.intro⟩, step55435⟩, True.intro⟩, step55436⟩, True.intro⟩, step55437⟩, step55438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11346 : Forces 13 101 8 [1,0,2,0,5,0,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step24994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step24995⟩, True.intro⟩, step24996⟩, True.intro⟩, step24997⟩, True.intro⟩, step24998⟩, step24999⟩, step25000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4561 : Forces 13 101 7 [1,0,2,0,5,0,6,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11346
  decide +kernel

theorem step25001 : Forces 13 101 9 [1,0,2,0,5,0,0,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step25002 : Forces 13 101 9 [1,8,2,0,5,0,0,6,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32c96941344831468c41852082902),(2,p 0x1525291e318c),(1,p 0x39ce)] ?_
  decide +kernel

theorem step25003 : Forces 13 101 9 [1,0,2,8,5,0,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step55439 : Forces 13 101 10 [1,0,2,0,5,8,0,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55440 : Forces 13 101 10 [1,9,2,0,5,8,0,6,0,0,4,3] [] Required := by
  refine priced 9997 [(98,p 0x1964c4a0a92730939489041862083102),(784,p 0x1964b4a0990730839468c41852082902),(196,p 0x65325282241cc1ce5162106),(2157,p 0x5494a439ce)] ?_
  decide +kernel

theorem step55441 : Forces 13 101 10 [1,0,2,9,5,8,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step55442 : Forces 13 101 10 [1,0,2,0,5,8,9,6,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step55443 : Forces 13 101 10 [1,0,2,0,5,8,0,6,9,0,4,3] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step55444 : Forces 13 101 10 [1,0,2,0,5,8,0,6,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step25004 : Forces 13 101 9 [1,0,2,0,5,8,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step55439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55440⟩, True.intro⟩, step55441⟩, True.intro⟩, True.intro⟩, step55442⟩, True.intro⟩, step55443⟩, step55444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55445 : Forces 13 101 10 [1,0,2,0,5,0,8,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step352949 : Forces 13 101 14 [1,9,2,0,5,0,8,6,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step352950 : Forces 13 101 14 [1,9,2,13,5,0,8,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step432911 : Forces 13 101 16 [1,9,2,0,5,13,8,6,0,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step432912 : Forces 13 101 16 [1,9,2,15,5,13,8,6,0,0,4,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step432913 : Forces 13 101 16 [1,9,2,0,5,13,8,6,15,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step432914 : Forces 13 101 16 [1,9,2,0,5,13,8,6,0,15,4,3] [] Required := by
  refine priced 4 [(1,p 0x132528162906)] ?_
  decide +kernel

theorem step405851 : Forces 13 101 15 [1,9,2,0,5,13,8,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step432911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432913⟩, step432914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352951 : Forces 13 101 14 [1,9,2,0,5,13,8,6,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step405851
  decide +kernel

theorem step432915 : Forces 13 101 16 [1,9,2,0,5,0,8,6,13,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432916 : Forces 13 101 16 [1,9,2,15,5,0,8,6,13,0,4,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step444727 : Forces 13 101 17 [1,9,2,0,5,15,8,6,13,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444728 : Forces 13 101 17 [1,9,2,16,5,15,8,6,13,0,4,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step444729 : Forces 13 101 17 [1,9,2,0,5,15,8,6,13,16,4,3] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step432917 : Forces 13 101 16 [1,9,2,0,5,15,8,6,13,0,4,3] [] Required := by
  refine splitGap ?_ step444727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432918 : Forces 13 101 16 [1,9,2,0,5,0,8,6,13,15,4,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step405852 : Forces 13 101 15 [1,9,2,0,5,0,8,6,13,0,4,3] [] Required := by
  refine splitGap ?_ step432915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432916⟩, True.intro⟩, step432917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352952 : Forces 13 101 14 [1,9,2,0,5,0,8,6,13,0,4,3] [] Required := by
  refine advance 6 8 ?_ step405852
  decide +kernel

theorem step432919 : Forces 13 101 16 [1,9,2,0,5,0,8,6,0,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step432920 : Forces 13 101 16 [1,9,2,15,5,0,8,6,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step432921 : Forces 13 101 16 [1,9,2,0,5,15,8,6,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step444730 : Forces 13 101 17 [1,9,2,0,5,0,8,6,15,13,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444731 : Forces 13 101 17 [1,9,2,16,5,0,8,6,15,13,4,3] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step444732 : Forces 13 101 17 [1,9,2,0,5,16,8,6,15,13,4,3] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step432922 : Forces 13 101 16 [1,9,2,0,5,0,8,6,15,13,4,3] [] Required := by
  refine splitGap ?_ step444730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444731⟩, True.intro⟩, step444732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405853 : Forces 13 101 15 [1,9,2,0,5,0,8,6,0,13,4,3] [] Required := by
  refine splitGap ?_ step432919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432920⟩, True.intro⟩, step432921⟩, True.intro⟩, True.intro⟩, step432922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352953 : Forces 13 101 14 [1,9,2,0,5,0,8,6,0,13,4,3] [] Required := by
  refine advance 6 8 ?_ step405853
  decide +kernel

theorem step261936 : Forces 13 101 13 [1,9,2,0,5,0,8,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step352949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352950⟩, True.intro⟩, step352951⟩, True.intro⟩, True.intro⟩, step352952⟩, step352953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173673 : Forces 13 101 12 [1,9,2,0,5,0,8,6,0,0,4,3] [] Required := by
  refine advance 0 3 ?_ step261936
  decide +kernel

theorem step107277 : Forces 13 101 11 [1,9,2,0,5,0,8,6,0,0,4,3] [] Required := by
  refine advance 1 3 ?_ step173673
  decide +kernel

theorem step55446 : Forces 13 101 10 [1,9,2,0,5,0,8,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step107277
  decide +kernel

theorem step55447 : Forces 13 101 10 [1,0,2,9,5,0,8,6,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step55448 : Forces 13 101 10 [1,0,2,0,5,9,8,6,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step55449 : Forces 13 101 10 [1,0,2,0,5,0,8,6,9,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step107278 : Forces 13 101 11 [1,0,2,0,5,0,8,6,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107279 : Forces 13 101 11 [1,10,2,0,5,0,8,6,0,9,4,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step107280 : Forces 13 101 11 [1,0,2,10,5,0,8,6,0,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step107281 : Forces 13 101 11 [1,0,2,0,5,10,8,6,0,9,4,3] [] Required := by
  refine priced 20 [(2,p 0x19292812938b14830e1882),(3,p 0x992940b14830e1882)] ?_
  decide +kernel

theorem step107282 : Forces 13 101 11 [1,0,2,0,5,0,8,6,10,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step55450 : Forces 13 101 10 [1,0,2,0,5,0,8,6,0,9,4,3] [] Required := by
  refine splitGap ?_ step107278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107279⟩, True.intro⟩, step107280⟩, True.intro⟩, step107281⟩, True.intro⟩, True.intro⟩, step107282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25005 : Forces 13 101 9 [1,0,2,0,5,0,8,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step55445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55446⟩, True.intro⟩, step55447⟩, True.intro⟩, step55448⟩, True.intro⟩, True.intro⟩, step55449⟩, step55450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25006 : Forces 13 101 9 [1,0,2,0,5,0,0,6,8,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step55451 : Forces 13 101 10 [1,0,2,0,5,0,0,6,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step55452 : Forces 13 101 10 [1,9,2,0,5,0,0,6,0,8,4,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step55453 : Forces 13 101 10 [1,0,2,9,5,0,0,6,0,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c4a09a6418a1cc4162882),(1,p 0x6494a09a2398a18c4122082),(1,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step107283 : Forces 13 101 11 [1,0,2,0,5,9,0,6,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step107284 : Forces 13 101 11 [1,10,2,0,5,9,0,6,0,8,4,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step107285 : Forces 13 101 11 [1,0,2,10,5,9,0,6,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step107286 : Forces 13 101 11 [1,0,2,0,5,9,10,6,0,8,4,3] [] Required := by
  refine priced 16 [(1,p 0x19292812938b14830e1882),(3,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step107287 : Forces 13 101 11 [1,0,2,0,5,9,0,6,10,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step55454 : Forces 13 101 10 [1,0,2,0,5,9,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step107283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107284⟩, True.intro⟩, step107285⟩, True.intro⟩, True.intro⟩, step107286⟩, True.intro⟩, step107287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55455 : Forces 13 101 10 [1,0,2,0,5,0,9,6,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step55456 : Forces 13 101 10 [1,0,2,0,5,0,0,6,9,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step25007 : Forces 13 101 9 [1,0,2,0,5,0,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step55451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55452⟩, True.intro⟩, step55453⟩, True.intro⟩, step55454⟩, step55455⟩, True.intro⟩, step55456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11347 : Forces 13 101 8 [1,0,2,0,5,0,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step25001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25002⟩, True.intro⟩, step25003⟩, True.intro⟩, step25004⟩, step25005⟩, True.intro⟩, step25006⟩, step25007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4562 : Forces 13 101 7 [1,0,2,0,5,0,0,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11347
  decide +kernel

end Pure13L101
