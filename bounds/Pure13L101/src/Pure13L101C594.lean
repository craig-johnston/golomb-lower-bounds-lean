import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29835 : Forces 13 101 9 [1,0,7,0,3,0,0,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step117271 : Forces 13 101 11 [1,8,7,0,3,0,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117272 : Forces 13 101 11 [1,8,7,10,3,0,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step187022 : Forces 13 101 12 [1,8,7,0,3,10,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187023 : Forces 13 101 12 [1,8,7,11,3,10,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step187024 : Forces 13 101 12 [1,8,7,0,3,10,11,5,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step187025 : Forces 13 101 12 [1,8,7,0,3,10,0,5,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187026 : Forces 13 101 12 [1,8,7,0,3,10,0,5,0,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117273 : Forces 13 101 11 [1,8,7,0,3,10,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187023⟩, True.intro⟩, True.intro⟩, step187024⟩, True.intro⟩, step187025⟩, step187026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117274 : Forces 13 101 11 [1,8,7,0,3,0,10,5,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step117275 : Forces 13 101 11 [1,8,7,0,3,0,0,5,10,0,2,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step117276 : Forces 13 101 11 [1,8,7,0,3,0,0,5,0,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63481 : Forces 13 101 10 [1,8,7,0,3,0,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117272⟩, True.intro⟩, step117273⟩, step117274⟩, True.intro⟩, step117275⟩, step117276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29836 : Forces 13 101 9 [1,8,7,0,3,0,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63481
  decide +kernel

theorem step29837 : Forces 13 101 9 [1,0,7,8,3,0,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step63482 : Forces 13 101 10 [1,0,7,0,3,8,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step275280 : Forces 13 101 13 [1,9,7,0,3,8,0,5,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275281 : Forces 13 101 13 [1,9,7,12,3,8,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step275282 : Forces 13 101 13 [1,9,7,0,3,8,12,5,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step275283 : Forces 13 101 13 [1,9,7,0,3,8,0,5,12,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step361111 : Forces 13 101 14 [1,9,7,0,3,8,0,5,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step361112 : Forces 13 101 14 [1,9,7,13,3,8,0,5,0,12,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step361113 : Forces 13 101 14 [1,9,7,0,3,8,13,5,0,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step361114 : Forces 13 101 14 [1,9,7,0,3,8,0,5,13,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step275284 : Forces 13 101 13 [1,9,7,0,3,8,0,5,0,12,2,4] [] Required := by
  refine splitGap ?_ step361111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361112⟩, True.intro⟩, True.intro⟩, step361113⟩, True.intro⟩, step361114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187027 : Forces 13 101 12 [1,9,7,0,3,8,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step275280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275281⟩, True.intro⟩, True.intro⟩, step275282⟩, True.intro⟩, step275283⟩, step275284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117277 : Forces 13 101 11 [1,9,7,0,3,8,0,5,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step187027
  decide +kernel

theorem step63483 : Forces 13 101 10 [1,9,7,0,3,8,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117277
  decide +kernel

theorem step63484 : Forces 13 101 10 [1,0,7,9,3,8,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63485 : Forces 13 101 10 [1,0,7,0,3,8,9,5,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63486 : Forces 13 101 10 [1,0,7,0,3,8,0,5,9,0,2,4] [] Required := by
  refine priced 10000 [(559,p 0x19314918a41524e612728f18831a3082),(210,p 0x19314918a41324e612728d18830e1882),(70,p 0x19314918a41320e610728d18830e1882),(210,p 0x19314918a41320e610728d14830e1882)] ?_
  decide +kernel

theorem step63487 : Forces 13 101 10 [1,0,7,0,3,8,0,5,0,9,2,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29838 : Forces 13 101 9 [1,0,7,0,3,8,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63483⟩, True.intro⟩, step63484⟩, True.intro⟩, True.intro⟩, step63485⟩, True.intro⟩, step63486⟩, step63487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63488 : Forces 13 101 10 [1,0,7,0,3,0,8,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step187028 : Forces 13 101 12 [1,9,7,0,3,0,8,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187029 : Forces 13 101 12 [1,9,7,11,3,0,8,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step187030 : Forces 13 101 12 [1,9,7,0,3,11,8,5,0,0,2,4] [] Required := by
  refine priced 10000 [(1667,p 0xca64a502527162906),(1666,p 0x194c94a02908)] ?_
  decide +kernel

theorem step187031 : Forces 13 101 12 [1,9,7,0,3,0,8,5,11,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187032 : Forces 13 101 12 [1,9,7,0,3,0,8,5,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117278 : Forces 13 101 11 [1,9,7,0,3,0,8,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187029⟩, True.intro⟩, step187030⟩, True.intro⟩, True.intro⟩, step187031⟩, step187032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63489 : Forces 13 101 10 [1,9,7,0,3,0,8,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117278
  decide +kernel

theorem step63490 : Forces 13 101 10 [1,0,7,9,3,0,8,5,0,0,2,4] [] Required := by
  refine priced 10000 [(411,p 0x1964c4a0524e4c8314318818c3162882),(222,p 0x1964c4a04a4e4c8314318818c3162882),(126,p 0xcb25a50252722418a18c4162882),(159,p 0x657292812939120c5162882),(601,p 0x32992941118c50e1882),(32,p 0xca64a5018c60e1882),(31,p 0x2a4a5218c60e1882)] ?_
  decide +kernel

theorem step63491 : Forces 13 101 10 [1,0,7,0,3,9,8,5,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63492 : Forces 13 101 10 [1,0,7,0,3,0,8,5,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step117279 : Forces 13 101 11 [1,0,7,0,3,0,8,5,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step117280 : Forces 13 101 11 [1,10,7,0,3,0,8,5,0,9,2,4] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step117281 : Forces 13 101 11 [1,0,7,10,3,0,8,5,0,9,2,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step117282 : Forces 13 101 11 [1,0,7,0,3,10,8,5,0,9,2,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step117283 : Forces 13 101 11 [1,0,7,0,3,0,8,5,10,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step63493 : Forces 13 101 10 [1,0,7,0,3,0,8,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step117279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117280⟩, True.intro⟩, step117281⟩, True.intro⟩, step117282⟩, True.intro⟩, True.intro⟩, step117283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29839 : Forces 13 101 9 [1,0,7,0,3,0,8,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63489⟩, True.intro⟩, step63490⟩, True.intro⟩, step63491⟩, True.intro⟩, True.intro⟩, step63492⟩, step63493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29840 : Forces 13 101 9 [1,0,7,0,3,0,0,5,8,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step63494 : Forces 13 101 10 [1,0,7,0,3,0,0,5,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step63495 : Forces 13 101 10 [1,9,7,0,3,0,0,5,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63496 : Forces 13 101 10 [1,0,7,9,3,0,0,5,0,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step63497 : Forces 13 101 10 [1,0,7,0,3,9,0,5,0,8,2,4] [] Required := by
  refine priced 10001 [(846,p 0xc98941320e610728d1883162882),(231,p 0xc98941320e610728d14830e1882),(77,p 0xb92941120e610728d14830e1882),(1000,p 0x20e70a1082)] ?_
  decide +kernel

theorem step63498 : Forces 13 101 10 [1,0,7,0,3,0,9,5,0,8,2,4] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step63499 : Forces 13 101 10 [1,0,7,0,3,0,0,5,9,8,2,4] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step29841 : Forces 13 101 9 [1,0,7,0,3,0,0,5,0,8,2,4] [] Required := by
  refine splitGap ?_ step63494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63495⟩, True.intro⟩, step63496⟩, True.intro⟩, step63497⟩, step63498⟩, True.intro⟩, step63499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13723 : Forces 13 101 8 [1,0,7,0,3,0,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29836⟩, True.intro⟩, step29837⟩, True.intro⟩, step29838⟩, step29839⟩, True.intro⟩, step29840⟩, step29841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13724 : Forces 13 101 8 [1,0,0,7,3,0,0,5,0,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x65931282e99062883106962882),(213,p 0x65931282699062883106962882),(212,p 0x65931282689062883105962882),(426,p 0x6592d282689062873105962882)] ?_
  decide +kernel

theorem step29842 : Forces 13 101 9 [1,0,0,0,3,7,0,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step187033 : Forces 13 101 12 [1,8,0,0,3,7,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step275285 : Forces 13 101 13 [1,8,11,0,3,7,0,5,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275286 : Forces 13 101 13 [1,8,11,12,3,7,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step275287 : Forces 13 101 13 [1,8,11,0,3,7,12,5,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step361115 : Forces 13 101 14 [1,8,11,0,3,7,0,5,12,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361116 : Forces 13 101 14 [1,8,11,13,3,7,0,5,12,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step361117 : Forces 13 101 14 [1,8,11,0,3,7,13,5,12,0,2,4] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step361118 : Forces 13 101 14 [1,8,11,0,3,7,0,5,12,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step275288 : Forces 13 101 13 [1,8,11,0,3,7,0,5,12,0,2,4] [] Required := by
  refine splitGap ?_ step361115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361116⟩, True.intro⟩, True.intro⟩, step361117⟩, True.intro⟩, True.intro⟩, step361118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361119 : Forces 13 101 14 [1,8,11,0,3,7,0,5,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step361120 : Forces 13 101 14 [1,8,11,13,3,7,0,5,0,12,2,4] [] Required := by
  refine priced 9 [(1,p 0x3262504c839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step361121 : Forces 13 101 14 [1,8,11,0,3,7,13,5,0,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step361122 : Forces 13 101 14 [1,8,11,0,3,7,0,5,13,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step275289 : Forces 13 101 13 [1,8,11,0,3,7,0,5,0,12,2,4] [] Required := by
  refine splitGap ?_ step361119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361120⟩, True.intro⟩, True.intro⟩, step361121⟩, True.intro⟩, step361122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187034 : Forces 13 101 12 [1,8,11,0,3,7,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step275285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275286⟩, True.intro⟩, True.intro⟩, step275287⟩, True.intro⟩, step275288⟩, step275289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187035 : Forces 13 101 12 [1,8,0,11,3,7,0,5,0,0,2,4] [] Required := by
  refine priced 9999 [(556,p 0x1964c4a0a92730939441c834618830c2),(277,p 0x1964b4a0990730839439c834618830c2),(1111,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step187036 : Forces 13 101 12 [1,8,0,0,3,7,11,5,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0x1964c4a0624e312616929344818838c2),(1153,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187037 : Forces 13 101 12 [1,8,0,0,3,7,0,5,11,0,2,4] [] Required := by
  refine priced 10001 [(741,p 0x19314918a41324e612728f34518828c2),(370,p 0x19314918a41320e610728d2c318818c2)] ?_
  decide +kernel

theorem step275290 : Forces 13 101 13 [1,8,0,0,3,7,0,5,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step409974 : Forces 13 101 15 [1,8,12,0,3,7,0,5,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step409975 : Forces 13 101 15 [1,8,12,14,3,7,0,5,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step409976 : Forces 13 101 15 [1,8,12,0,3,7,14,5,0,11,2,4] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step434802 : Forces 13 101 16 [1,8,12,0,3,7,0,5,14,11,2,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step434803 : Forces 13 101 16 [1,8,12,15,3,7,0,5,14,11,2,4] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step434804 : Forces 13 101 16 [1,8,12,0,3,7,15,5,14,11,2,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step409977 : Forces 13 101 15 [1,8,12,0,3,7,0,5,14,11,2,4] [] Required := by
  refine splitGap ?_ step434802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434803⟩, True.intro⟩, True.intro⟩, step434804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361123 : Forces 13 101 14 [1,8,12,0,3,7,0,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step409974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409975⟩, True.intro⟩, True.intro⟩, step409976⟩, True.intro⟩, step409977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275291 : Forces 13 101 13 [1,8,12,0,3,7,0,5,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361123
  decide +kernel

theorem step275292 : Forces 13 101 13 [1,8,0,12,3,7,0,5,0,11,2,4] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c834518828c2),(625,p 0x64c4a0990730839441c834518828c2),(209,p 0x64c4a0990730839441c834418820c2)] ?_
  decide +kernel

theorem step275293 : Forces 13 101 13 [1,8,0,0,3,7,12,5,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step275294 : Forces 13 101 13 [1,8,0,0,3,7,0,5,12,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step187038 : Forces 13 101 12 [1,8,0,0,3,7,0,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step275290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275291⟩, step275292⟩, True.intro⟩, True.intro⟩, step275293⟩, True.intro⟩, step275294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117284 : Forces 13 101 11 [1,8,0,0,3,7,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187034⟩, step187035⟩, True.intro⟩, True.intro⟩, step187036⟩, True.intro⟩, step187037⟩, step187038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63500 : Forces 13 101 10 [1,8,0,0,3,7,0,5,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step117284
  decide +kernel

theorem step29843 : Forces 13 101 9 [1,8,0,0,3,7,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63500
  decide +kernel

theorem step63501 : Forces 13 101 10 [1,0,8,0,3,7,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63502 : Forces 13 101 10 [1,9,8,0,3,7,0,5,0,0,2,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step63503 : Forces 13 101 10 [1,0,8,9,3,7,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63504 : Forces 13 101 10 [1,0,8,0,3,7,9,5,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63505 : Forces 13 101 10 [1,0,8,0,3,7,0,5,9,0,2,4] [] Required := by
  refine priced 10000 [(559,p 0x19314918a41524e612728f18831a3082),(210,p 0x19314918a41324e612728d18830e1882),(70,p 0x19314918a41320e610728d18830e1882),(210,p 0x19314918a41320e610728d14830e1882)] ?_
  decide +kernel

theorem step63506 : Forces 13 101 10 [1,0,8,0,3,7,0,5,0,9,2,4] [] Required := by
  refine priced 50 [(2,p 0xc98941320e610728d1883162882),(4,p 0xc96941120e610728d14830e1882),(2,p 0x992941120e610728d14830e1882),(5,p 0xa1082)] ?_
  decide +kernel

theorem step29844 : Forces 13 101 9 [1,0,8,0,3,7,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63502⟩, True.intro⟩, step63503⟩, True.intro⟩, True.intro⟩, step63504⟩, True.intro⟩, step63505⟩, step63506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29845 : Forces 13 101 9 [1,0,0,8,3,7,0,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step29846 : Forces 13 101 9 [1,0,0,0,3,7,8,5,0,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step29847 : Forces 13 101 9 [1,0,0,0,3,7,0,5,8,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x32629231482e49cc24e5226962882),(638,p 0x32629231482649cc24e51a6962882),(213,p 0x32629231482641cc20e51a58e1882),(425,p 0x38a1082)] ?_
  decide +kernel

theorem step29848 : Forces 13 101 9 [1,0,0,0,3,7,0,5,0,8,2,4] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step13725 : Forces 13 101 8 [1,0,0,0,3,7,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29843⟩, step29844⟩, step29845⟩, True.intro⟩, True.intro⟩, step29846⟩, True.intro⟩, step29847⟩, step29848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29849 : Forces 13 101 9 [1,0,0,0,3,0,7,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step117285 : Forces 13 101 11 [1,8,0,0,3,0,7,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step187039 : Forces 13 101 12 [1,8,10,0,3,0,7,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187040 : Forces 13 101 12 [1,8,10,11,3,0,7,5,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step187041 : Forces 13 101 12 [1,8,10,0,3,11,7,5,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step187042 : Forces 13 101 12 [1,8,10,0,3,0,7,5,11,0,2,4] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e4c931499041872083902),(729,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step409978 : Forces 13 101 15 [1,8,10,0,3,0,7,5,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step409979 : Forces 13 101 15 [1,8,10,14,3,0,7,5,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step409980 : Forces 13 101 15 [1,8,10,0,3,14,7,5,0,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step409981 : Forces 13 101 15 [1,8,10,0,3,0,7,5,14,11,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step361124 : Forces 13 101 14 [1,8,10,0,3,0,7,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step409978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409979⟩, True.intro⟩, step409980⟩, True.intro⟩, True.intro⟩, step409981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275295 : Forces 13 101 13 [1,8,10,0,3,0,7,5,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361124
  decide +kernel

theorem step187043 : Forces 13 101 12 [1,8,10,0,3,0,7,5,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step275295
  decide +kernel

theorem step117286 : Forces 13 101 11 [1,8,10,0,3,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187040⟩, True.intro⟩, step187041⟩, True.intro⟩, True.intro⟩, step187042⟩, step187043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117287 : Forces 13 101 11 [1,8,0,10,3,0,7,5,0,0,2,4] [] Required := by
  refine priced 10003 [(351,p 0x1964c4a05a4e4c8314418834518828c2),(702,p 0x1964b4a04a4e44831439882c518828c2),(175,p 0x324a523c631418c6)] ?_
  decide +kernel

theorem step117288 : Forces 13 101 11 [1,8,0,0,3,10,7,5,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117289 : Forces 13 101 11 [1,8,0,0,3,0,7,5,10,0,2,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step117290 : Forces 13 101 11 [1,8,0,0,3,0,7,5,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63507 : Forces 13 101 10 [1,8,0,0,3,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117286⟩, step117287⟩, True.intro⟩, step117288⟩, True.intro⟩, True.intro⟩, step117289⟩, step117290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29850 : Forces 13 101 9 [1,8,0,0,3,0,7,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63507
  decide +kernel

theorem step63508 : Forces 13 101 10 [1,0,8,0,3,0,7,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step187044 : Forces 13 101 12 [1,9,8,0,3,0,7,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187045 : Forces 13 101 12 [1,9,8,11,3,0,7,5,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step187046 : Forces 13 101 12 [1,9,8,0,3,11,7,5,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step187047 : Forces 13 101 12 [1,9,8,0,3,0,7,5,11,0,2,4] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e4c931499041872083902),(729,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step187048 : Forces 13 101 12 [1,9,8,0,3,0,7,5,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117291 : Forces 13 101 11 [1,9,8,0,3,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187045⟩, True.intro⟩, step187046⟩, True.intro⟩, True.intro⟩, step187047⟩, step187048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63509 : Forces 13 101 10 [1,9,8,0,3,0,7,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117291
  decide +kernel

theorem step63510 : Forces 13 101 10 [1,0,8,9,3,0,7,5,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step63511 : Forces 13 101 10 [1,0,8,0,3,9,7,5,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step63512 : Forces 13 101 10 [1,0,8,0,3,0,7,5,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63513 : Forces 13 101 10 [1,0,8,0,3,0,7,5,0,9,2,4] [] Required := by
  refine priced 10000 [(714,p 0xc98940c49c99062911883162882),(715,p 0x25291e318a14840e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step29851 : Forces 13 101 9 [1,0,8,0,3,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63509⟩, True.intro⟩, step63510⟩, True.intro⟩, step63511⟩, True.intro⟩, True.intro⟩, step63512⟩, step63513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29852 : Forces 13 101 9 [1,0,0,8,3,0,7,5,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step29853 : Forces 13 101 9 [1,0,0,0,3,8,7,5,0,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step29854 : Forces 13 101 9 [1,0,0,0,3,0,7,5,8,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39324c51e6962882),(834,p 0x631838a1082)] ?_
  decide +kernel

theorem step29855 : Forces 13 101 9 [1,0,0,0,3,0,7,5,0,8,2,4] [] Required := by
  refine priced 10000 [(238,p 0x19312818939324c5226962882),(476,p 0x19312818939120c51e6962882),(715,p 0x12948f18c51638e1882),(238,p 0x12948f18c51638a1082),(476,p 0x38a1082)] ?_
  decide +kernel

theorem step13726 : Forces 13 101 8 [1,0,0,0,3,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29850⟩, step29851⟩, step29852⟩, True.intro⟩, step29853⟩, True.intro⟩, True.intro⟩, step29854⟩, step29855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13727 : Forces 13 101 8 [1,0,0,0,3,0,0,5,7,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x64c52462905d324c51e6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step29856 : Forces 13 101 9 [1,0,0,0,3,0,0,5,0,7,2,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step29857 : Forces 13 101 9 [1,8,0,0,3,0,0,5,0,7,2,4] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29858 : Forces 13 101 9 [1,0,8,0,3,0,0,5,0,7,2,4] [] Required := by
  refine priced 9998 [(408,p 0x1931282e890628f1883162882),(408,p 0x19312826890628d1883162882),(204,p 0x19312826890628d1483122082),(511,p 0x44d18c50a1082),(612,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step29859 : Forces 13 101 9 [1,0,0,8,3,0,0,5,0,7,2,4] [] Required := by
  refine priced 10003 [(526,p 0x1931282699062883106962882),(527,p 0x1931282689062873105962882)] ?_
  decide +kernel

theorem step29860 : Forces 13 101 9 [1,0,0,0,3,8,0,5,0,7,2,4] [] Required := by
  refine priced 9998 [(833,p 0x1931282e49cc20e5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step29861 : Forces 13 101 9 [1,0,0,0,3,0,8,5,0,7,2,4] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step29862 : Forces 13 101 9 [1,0,0,0,3,0,0,5,8,7,2,4] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step13728 : Forces 13 101 8 [1,0,0,0,3,0,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step29856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29857⟩, step29858⟩, step29859⟩, True.intro⟩, step29860⟩, step29861⟩, True.intro⟩, step29862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13729 : Forces 13 101 8 [1,0,0,0,3,0,0,0,5,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
