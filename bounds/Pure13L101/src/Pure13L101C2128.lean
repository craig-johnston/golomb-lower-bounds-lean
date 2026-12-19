import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21245 : Forces 13 101 8 [3,0,0,0,1,0,0,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step48522 : Forces 13 101 9 [3,7,0,0,1,0,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step99036 : Forces 13 101 10 [3,7,8,0,1,0,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step99037 : Forces 13 101 10 [3,7,8,9,1,0,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99038 : Forces 13 101 10 [3,7,8,0,1,9,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252367 : Forces 13 101 12 [3,7,8,0,1,0,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252368 : Forces 13 101 12 [3,7,8,11,1,0,9,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252369 : Forces 13 101 12 [3,7,8,0,1,11,9,5,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252370 : Forces 13 101 12 [3,7,8,0,1,0,9,5,11,0,4,2] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step252371 : Forces 13 101 12 [3,7,8,0,1,0,9,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165154 : Forces 13 101 11 [3,7,8,0,1,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step252367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252368⟩, True.intro⟩, step252369⟩, True.intro⟩, True.intro⟩, step252370⟩, step252371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99039 : Forces 13 101 10 [3,7,8,0,1,0,9,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165154
  decide +kernel

theorem step99040 : Forces 13 101 10 [3,7,8,0,1,0,0,5,9,0,4,2] [] Required := by
  refine priced 49 [(2,p 0x19314918a4174c931478c41862082902),(1,p 0x19314918a4134c831468a41852082902),(2,p 0x19314918a4134c831468a41852082102),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step99041 : Forces 13 101 10 [3,7,8,0,1,0,0,5,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step48523 : Forces 13 101 9 [3,7,8,0,1,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step99036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99037⟩, True.intro⟩, step99038⟩, step99039⟩, True.intro⟩, step99040⟩, step99041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48524 : Forces 13 101 9 [3,7,0,8,1,0,0,5,0,0,4,2] [] Required := by
  refine priced 73 [(5,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941544831431882c518828c2),(1,p 0x32c96941344731431882c518828c2),(4,p 0xa52839ce)] ?_
  decide +kernel

theorem step48525 : Forces 13 101 9 [3,7,0,0,1,8,0,5,0,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98941524e612729134618828c2),(222,p 0x32c96941320e610728d2c318818c2),(111,p 0x3299294111ce60e728b1c318818c2),(1222,p 0xa52818c6)] ?_
  decide +kernel

theorem step99042 : Forces 13 101 10 [3,7,0,0,1,0,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252372 : Forces 13 101 12 [3,7,9,0,1,0,8,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252373 : Forces 13 101 12 [3,7,9,11,1,0,8,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252374 : Forces 13 101 12 [3,7,9,0,1,11,8,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step252375 : Forces 13 101 12 [3,7,9,0,1,0,8,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step348529 : Forces 13 101 13 [3,7,9,0,1,0,8,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step348530 : Forces 13 101 13 [3,7,9,12,1,0,8,5,0,11,4,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step348531 : Forces 13 101 13 [3,7,9,0,1,12,8,5,0,11,4,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step348532 : Forces 13 101 13 [3,7,9,0,1,0,8,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step252376 : Forces 13 101 12 [3,7,9,0,1,0,8,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step348529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348530⟩, True.intro⟩, step348531⟩, True.intro⟩, True.intro⟩, step348532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165155 : Forces 13 101 11 [3,7,9,0,1,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step252372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252373⟩, True.intro⟩, step252374⟩, True.intro⟩, True.intro⟩, step252375⟩, step252376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99043 : Forces 13 101 10 [3,7,9,0,1,0,8,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165155
  decide +kernel

theorem step99044 : Forces 13 101 10 [3,7,0,9,1,0,8,5,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step99045 : Forces 13 101 10 [3,7,0,0,1,9,8,5,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99046 : Forces 13 101 10 [3,7,0,0,1,0,8,5,9,0,4,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99047 : Forces 13 101 10 [3,7,0,0,1,0,8,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48526 : Forces 13 101 9 [3,7,0,0,1,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step99042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99043⟩, step99044⟩, True.intro⟩, step99045⟩, True.intro⟩, True.intro⟩, step99046⟩, step99047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48527 : Forces 13 101 9 [3,7,0,0,1,0,0,5,8,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step48528 : Forces 13 101 9 [3,7,0,0,1,0,0,5,0,8,4,2] [] Required := by
  refine priced 11 [(1,p 0x19312826890628d2c518818c2),(2,p 0x12949134631458e18c4)] ?_
  decide +kernel

theorem step21246 : Forces 13 101 8 [3,7,0,0,1,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step48522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48523⟩, step48524⟩, True.intro⟩, step48525⟩, step48526⟩, True.intro⟩, step48527⟩, step48528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48529 : Forces 13 101 9 [3,0,7,0,1,0,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step99048 : Forces 13 101 10 [3,8,7,0,1,0,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step99049 : Forces 13 101 10 [3,8,7,9,1,0,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step348533 : Forces 13 101 13 [3,8,7,0,1,9,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348534 : Forces 13 101 13 [3,8,7,12,1,9,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348535 : Forces 13 101 13 [3,8,7,0,1,9,12,5,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949488c41862083102),(1818,p 0x194c94a02908),(909,p 0x4a52)] ?_
  decide +kernel

theorem step348536 : Forces 13 101 13 [3,8,7,0,1,9,0,5,12,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939478c41862082902),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step348537 : Forces 13 101 13 [3,8,7,0,1,9,0,5,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252377 : Forces 13 101 12 [3,8,7,0,1,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step348533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348534⟩, True.intro⟩, True.intro⟩, step348535⟩, True.intro⟩, step348536⟩, step348537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165156 : Forces 13 101 11 [3,8,7,0,1,9,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step252377
  decide +kernel

theorem step99050 : Forces 13 101 10 [3,8,7,0,1,9,0,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step165156
  decide +kernel

theorem step165157 : Forces 13 101 11 [3,8,7,0,1,0,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165158 : Forces 13 101 11 [3,8,7,10,1,0,9,5,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165159 : Forces 13 101 11 [3,8,7,0,1,10,9,5,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step165160 : Forces 13 101 11 [3,8,7,0,1,0,9,5,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step165161 : Forces 13 101 11 [3,8,7,0,1,0,9,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step99051 : Forces 13 101 10 [3,8,7,0,1,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step165157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165158⟩, True.intro⟩, step165159⟩, True.intro⟩, True.intro⟩, step165160⟩, step165161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99052 : Forces 13 101 10 [3,8,7,0,1,0,0,5,9,0,4,2] [] Required := by
  refine priced 49 [(2,p 0x19314918a4174c931478c41862082902),(1,p 0x19314918a4134c831468a41852082902),(2,p 0x19314918a4134c831468a41852082102),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step99053 : Forces 13 101 10 [3,8,7,0,1,0,0,5,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step48530 : Forces 13 101 9 [3,8,7,0,1,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step99048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99049⟩, True.intro⟩, step99050⟩, step99051⟩, True.intro⟩, step99052⟩, step99053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48531 : Forces 13 101 9 [3,0,7,8,1,0,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step48532 : Forces 13 101 9 [3,0,7,0,1,8,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98941524e612728f18831a2882),(161,p 0x32c98941524e612728d1883162882),(322,p 0x32c98941320e610728d1883162882),(646,p 0xca64a5044739839ca14840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step99054 : Forces 13 101 10 [3,0,7,0,1,0,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step165162 : Forces 13 101 11 [3,9,7,0,1,0,8,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165163 : Forces 13 101 11 [3,9,7,10,1,0,8,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step165164 : Forces 13 101 11 [3,9,7,0,1,10,8,5,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step165165 : Forces 13 101 11 [3,9,7,0,1,0,8,5,10,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165166 : Forces 13 101 11 [3,9,7,0,1,0,8,5,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step99055 : Forces 13 101 10 [3,9,7,0,1,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step165162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165163⟩, True.intro⟩, step165164⟩, True.intro⟩, True.intro⟩, step165165⟩, step165166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99056 : Forces 13 101 10 [3,0,7,9,1,0,8,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step99057 : Forces 13 101 10 [3,0,7,0,1,9,8,5,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step99058 : Forces 13 101 10 [3,0,7,0,1,0,8,5,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step99059 : Forces 13 101 10 [3,0,7,0,1,0,8,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48533 : Forces 13 101 9 [3,0,7,0,1,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step99054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step99055⟩, True.intro⟩, step99056⟩, True.intro⟩, step99057⟩, True.intro⟩, True.intro⟩, step99058⟩, step99059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48534 : Forces 13 101 9 [3,0,7,0,1,0,0,5,8,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48535 : Forces 13 101 9 [3,0,7,0,1,0,0,5,0,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x1931282a890628d1883162882),(1,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step21247 : Forces 13 101 8 [3,0,7,0,1,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step48529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48530⟩, True.intro⟩, step48531⟩, True.intro⟩, step48532⟩, step48533⟩, True.intro⟩, step48534⟩, step48535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21248 : Forces 13 101 8 [3,0,0,7,1,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0x65931282699062883106962882),(541,p 0x65931282699062873105962882),(270,p 0x65929282689062873105962882)] ?_
  decide +kernel

theorem step21249 : Forces 13 101 8 [3,0,0,0,1,7,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(645,p 0x65931282a49cc24e52269a2882),(323,p 0x65929282641cc20e51a58e1882),(645,p 0xb52838a1082),(645,p 0xe1084)] ?_
  decide +kernel

theorem step48536 : Forces 13 101 9 [3,0,0,0,1,0,7,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step99060 : Forces 13 101 10 [3,8,0,0,1,0,7,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165167 : Forces 13 101 11 [3,8,9,0,1,0,7,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165168 : Forces 13 101 11 [3,8,9,10,1,0,7,5,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165169 : Forces 13 101 11 [3,8,9,0,1,10,7,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step165170 : Forces 13 101 11 [3,8,9,0,1,0,7,5,10,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165171 : Forces 13 101 11 [3,8,9,0,1,0,7,5,0,10,4,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e4c931488c41852082902),(2,p 0x4a523463142908)] ?_
  decide +kernel

theorem step99061 : Forces 13 101 10 [3,8,9,0,1,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step165167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165168⟩, True.intro⟩, step165169⟩, True.intro⟩, True.intro⟩, step165170⟩, step165171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99062 : Forces 13 101 10 [3,8,0,9,1,0,7,5,0,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x1964c4a04a4e4c8314418834518828c2),(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x1964b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step99063 : Forces 13 101 10 [3,8,0,0,1,9,7,5,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0524e25261292913c618830c2),(2,p 0x32992940b1c318818c2),(3,p 0x6494a458e18c4),(6,p 0x4a52)] ?_
  decide +kernel

theorem step99064 : Forces 13 101 10 [3,8,0,0,1,0,7,5,9,0,4,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99065 : Forces 13 101 10 [3,8,0,0,1,0,7,5,0,9,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c992629134518828c2),(2,p 0x4a5234631458e18c4)] ?_
  decide +kernel

theorem step48537 : Forces 13 101 9 [3,8,0,0,1,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step99060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99061⟩, step99062⟩, True.intro⟩, step99063⟩, True.intro⟩, True.intro⟩, step99064⟩, step99065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48538 : Forces 13 101 9 [3,0,8,0,1,0,7,5,0,0,4,2] [] Required := by
  refine priced 5002 [(349,p 0x32c98940c49c99262911c83162882),(116,p 0x6494a478e628b14830e1882),(465,p 0xa5281084)] ?_
  decide +kernel

theorem step48539 : Forces 13 101 9 [3,0,0,8,1,0,7,5,0,0,4,2] [] Required := by
  refine priced 10002 [(175,p 0x32c98940949c990628831079a2882),(702,p 0x32c98940949c99062873105962882),(176,p 0x32c94940949c89062873105962882)] ?_
  decide +kernel

theorem step48540 : Forces 13 101 9 [3,0,0,0,1,8,7,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step48541 : Forces 13 101 9 [3,0,0,0,1,0,7,5,8,0,4,2] [] Required := by
  refine priced 10002 [(217,p 0x326292314814a39324c51e5962882),(653,p 0x19314918a41320c51e5962882),(217,p 0x19314918a41320c51e58e1882)] ?_
  decide +kernel

theorem step48542 : Forces 13 101 9 [3,0,0,0,1,0,7,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step21250 : Forces 13 101 8 [3,0,0,0,1,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step48536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48537⟩, step48538⟩, step48539⟩, True.intro⟩, step48540⟩, True.intro⟩, True.intro⟩, step48541⟩, step48542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21251 : Forces 13 101 8 [3,0,0,0,1,0,0,5,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step21252 : Forces 13 101 8 [3,0,0,0,1,0,0,5,0,7,4,2] [] Required := by
  refine priced 10003 [(455,p 0x32625055120c51e6962882),(454,p 0x3262504d120c51a58e1882),(455,p 0x4a5244d18c51638e1882),(909,p 0x4a5244d18c51638e1082)] ?_
  decide +kernel

theorem step9824 : Forces 13 101 7 [3,0,0,0,1,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step21245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21246⟩, step21247⟩, step21248⟩, True.intro⟩, step21249⟩, step21250⟩, True.intro⟩, step21251⟩, step21252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3862 : Forces 13 101 6 [3,0,0,0,1,0,0,5,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9824
  decide +kernel

theorem step3863 : Forces 13 101 6 [3,0,0,0,1,0,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0xc98a4994d324c51e6962882),(666,p 0xc98a4934cf1cc51658e1882),(2000,p 0x1084)] ?_
  decide +kernel

theorem step3864 : Forces 13 101 6 [3,0,0,0,1,0,0,0,0,5,4,2] [] Required := by
  refine priced 9999 [(63,p 0x6595d120c51e6962882),(570,p 0x65955120c51e6962882),(63,p 0x65955120c51e5962882),(443,p 0x5d344f1cc51638e1882),(127,p 0x55144f1cc51638e1882),(316,p 0x55144d18c51638e1882),(317,p 0x4d144d18c51638a1082),(126,p 0x44f34631438a1082)] ?_
  decide +kernel

theorem step1302 : Forces 13 101 5 [0,3,0,0,1,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d320c51e58a310b),(1,p 0x6596534d11cc51a4883109),(1,p 0x6594d344f18c5163863107),(6,p 0x3)] ?_
  decide +kernel

end Pure13L101
