import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step57376 : Forces 13 101 10 [1,5,0,0,2,0,0,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step57377 : Forces 13 101 10 [1,5,9,0,2,0,0,0,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step57378 : Forces 13 101 10 [1,5,0,9,2,0,0,0,0,8,4,3] [] Required := by
  refine priced 10001 [(182,p 0x19653448314398834518828c2),(727,p 0x1965344831439882c518828c2),(182,p 0x1955344831439882c518828c2),(545,p 0x9a279a318a)] ?_
  decide +kernel

theorem step57379 : Forces 13 101 10 [1,5,0,0,2,9,0,0,0,8,4,3] [] Required := by
  refine priced 10 [(2,p 0x174d11ce60e728d1c318818c2),(1,p 0x2688e738b1c318818c2),(1,p 0x4d11ce71618c6),(2,p 0x4210)] ?_
  decide +kernel

theorem step109594 : Forces 13 101 11 [1,5,0,0,2,0,9,0,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109595 : Forces 13 101 11 [1,5,10,0,2,0,9,0,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step109596 : Forces 13 101 11 [1,5,0,10,2,0,9,0,0,8,4,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109597 : Forces 13 101 11 [1,5,0,0,2,10,9,0,0,8,4,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step176416 : Forces 13 101 12 [1,5,0,0,2,0,9,10,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176417 : Forces 13 101 12 [1,5,11,0,2,0,9,10,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x4a523463142908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step406608 : Forces 13 101 15 [1,5,0,11,2,0,9,10,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406609 : Forces 13 101 15 [1,5,14,11,2,0,9,10,0,8,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406610 : Forces 13 101 15 [1,5,0,11,2,14,9,10,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step444909 : Forces 13 101 17 [1,5,0,11,2,0,9,10,14,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step444910 : Forces 13 101 17 [1,5,16,11,2,0,9,10,14,8,4,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step444911 : Forces 13 101 17 [1,5,0,11,2,16,9,10,14,8,4,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step433244 : Forces 13 101 16 [1,5,0,11,2,0,9,10,14,8,4,3] [] Required := by
  refine splitGap ?_ step444909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444910⟩, True.intro⟩, True.intro⟩, step444911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406611 : Forces 13 101 15 [1,5,0,11,2,0,9,10,14,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433244
  decide +kernel

theorem step354449 : Forces 13 101 14 [1,5,0,11,2,0,9,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step406608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406609⟩, True.intro⟩, True.intro⟩, step406610⟩, True.intro⟩, True.intro⟩, step406611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264374 : Forces 13 101 13 [1,5,0,11,2,0,9,10,0,8,4,3] [] Required := by
  refine advance 3 5 ?_ step354449
  decide +kernel

theorem step176418 : Forces 13 101 12 [1,5,0,11,2,0,9,10,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step264374
  decide +kernel

theorem step176419 : Forces 13 101 12 [1,5,0,0,2,11,9,10,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0xa92940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step176420 : Forces 13 101 12 [1,5,0,0,2,0,9,10,11,8,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109598 : Forces 13 101 11 [1,5,0,0,2,0,9,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step176416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176417⟩, step176418⟩, True.intro⟩, step176419⟩, True.intro⟩, True.intro⟩, step176420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176421 : Forces 13 101 12 [1,5,0,0,2,0,9,0,10,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176422 : Forces 13 101 12 [1,5,11,0,2,0,9,0,10,8,4,3] [] Required := by
  refine priced 33 [(1,p 0x2a4a0e3c731468a41852082902),(1,p 0x264a0e3c731458a41852082902),(8,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step176423 : Forces 13 101 12 [1,5,0,11,2,0,9,0,10,8,4,3] [] Required := by
  refine priced 5000 [(349,p 0x32520e44831439882c518828c2),(116,p 0x2e4a0e3c731431882c518828c2),(814,p 0x421034631418c6)] ?_
  decide +kernel

theorem step176424 : Forces 13 101 12 [1,5,0,0,2,11,9,0,10,8,4,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step176425 : Forces 13 101 12 [1,5,0,0,2,0,9,11,10,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step109599 : Forces 13 101 11 [1,5,0,0,2,0,9,0,10,8,4,3] [] Required := by
  refine splitGap ?_ step176421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176422⟩, step176423⟩, True.intro⟩, step176424⟩, True.intro⟩, step176425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57380 : Forces 13 101 10 [1,5,0,0,2,0,9,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step109594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109595⟩, step109596⟩, True.intro⟩, step109597⟩, True.intro⟩, step109598⟩, step109599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109600 : Forces 13 101 11 [1,5,0,0,2,0,0,9,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step109601 : Forces 13 101 11 [1,5,10,0,2,0,0,9,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step109602 : Forces 13 101 11 [1,5,0,10,2,0,0,9,0,8,4,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109603 : Forces 13 101 11 [1,5,0,0,2,10,0,9,0,8,4,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step176426 : Forces 13 101 12 [1,5,0,0,2,0,10,9,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176427 : Forces 13 101 12 [1,5,11,0,2,0,10,9,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x4a523463142908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step406612 : Forces 13 101 15 [1,5,0,11,2,0,10,9,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406613 : Forces 13 101 15 [1,5,14,11,2,0,10,9,0,8,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406614 : Forces 13 101 15 [1,5,0,11,2,14,10,9,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step444912 : Forces 13 101 17 [1,5,0,11,2,0,10,9,14,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step444913 : Forces 13 101 17 [1,5,16,11,2,0,10,9,14,8,4,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step444914 : Forces 13 101 17 [1,5,0,11,2,16,10,9,14,8,4,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step433245 : Forces 13 101 16 [1,5,0,11,2,0,10,9,14,8,4,3] [] Required := by
  refine splitGap ?_ step444912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444913⟩, True.intro⟩, True.intro⟩, step444914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406615 : Forces 13 101 15 [1,5,0,11,2,0,10,9,14,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433245
  decide +kernel

theorem step354450 : Forces 13 101 14 [1,5,0,11,2,0,10,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step406612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406613⟩, True.intro⟩, True.intro⟩, step406614⟩, True.intro⟩, True.intro⟩, step406615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264375 : Forces 13 101 13 [1,5,0,11,2,0,10,9,0,8,4,3] [] Required := by
  refine advance 3 5 ?_ step354450
  decide +kernel

theorem step176428 : Forces 13 101 12 [1,5,0,11,2,0,10,9,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step264375
  decide +kernel

theorem step176429 : Forces 13 101 12 [1,5,0,0,2,11,10,9,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0xa92940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step176430 : Forces 13 101 12 [1,5,0,0,2,0,10,9,11,8,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109604 : Forces 13 101 11 [1,5,0,0,2,0,10,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step176426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176427⟩, step176428⟩, True.intro⟩, step176429⟩, True.intro⟩, True.intro⟩, step176430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109605 : Forces 13 101 11 [1,5,0,0,2,0,0,9,10,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step57381 : Forces 13 101 10 [1,5,0,0,2,0,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step109600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109601⟩, step109602⟩, True.intro⟩, step109603⟩, step109604⟩, True.intro⟩, step109605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57382 : Forces 13 101 10 [1,5,0,0,2,0,0,0,9,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x9a268c628b1c318818c2),(1,p 0x113cd18c51618c6)] ?_
  decide +kernel

theorem step26134 : Forces 13 101 9 [1,5,0,0,2,0,0,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step57376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57377⟩, step57378⟩, True.intro⟩, step57379⟩, step57380⟩, step57381⟩, step57382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5066 : Forces 13 101 7 [1,0,5,0,2,0,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step5067 : Forces 13 101 7 [1,6,5,0,2,0,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5068 : Forces 13 101 7 [1,0,5,6,2,0,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step57383 : Forces 13 101 10 [1,0,5,0,2,6,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step57384 : Forces 13 101 10 [1,9,5,0,2,6,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(769,p 0x32cae990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step57385 : Forces 13 101 10 [1,0,5,9,2,6,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step57386 : Forces 13 101 10 [1,0,5,0,2,6,9,0,0,0,4,3] [] Required := by
  refine priced 10006 [(455,p 0x32cb24a0e250612828f1c831a3082),(606,p 0x32ca64a0e210610828d14830e1882),(303,p 0x329a6420e14840e1882),(454,p 0x65321080e1882)] ?_
  decide +kernel

theorem step109606 : Forces 13 101 11 [1,0,5,0,2,6,0,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step264376 : Forces 13 101 13 [1,10,5,0,2,6,0,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step264377 : Forces 13 101 13 [1,10,5,12,2,6,0,9,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step264378 : Forces 13 101 13 [1,10,5,0,2,6,12,9,0,0,4,3] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949478e41862083102),(1818,p 0x194c94a02908)] ?_
  decide +kernel

theorem step264379 : Forces 13 101 13 [1,10,5,0,2,6,0,9,12,0,4,3] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520992730939478c41862083102),(2308,p 0xa52839ce)] ?_
  decide +kernel

theorem step264380 : Forces 13 101 13 [1,10,5,0,2,6,0,9,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176431 : Forces 13 101 12 [1,10,5,0,2,6,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step264376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264377⟩, True.intro⟩, True.intro⟩, step264378⟩, True.intro⟩, step264379⟩, step264380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109607 : Forces 13 101 11 [1,10,5,0,2,6,0,9,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step176431
  decide +kernel

theorem step109608 : Forces 13 101 11 [1,0,5,10,2,6,0,9,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step109609 : Forces 13 101 11 [1,0,5,0,2,6,10,9,0,0,4,3] [] Required := by
  refine priced 9998 [(381,p 0x1964c4a0524e25261292911c831a3082),(466,p 0x659292812938d14830e1882),(975,p 0xca64a5014840e1882),(212,p 0x25290a1082)] ?_
  decide +kernel

theorem step109610 : Forces 13 101 11 [1,0,5,0,2,6,0,9,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41324e612728d1883162882),(1,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step176432 : Forces 13 101 12 [1,0,5,0,2,6,0,9,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step176433 : Forces 13 101 12 [1,11,5,0,2,6,0,9,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step176434 : Forces 13 101 12 [1,0,5,11,2,6,0,9,0,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step176435 : Forces 13 101 12 [1,0,5,0,2,6,11,9,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step176436 : Forces 13 101 12 [1,0,5,0,2,6,0,9,11,10,4,3] [] Required := by
  refine priced 10003 [(357,p 0x1320e610728d1883162882),(1072,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step109611 : Forces 13 101 11 [1,0,5,0,2,6,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step176432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step176433⟩, True.intro⟩, step176434⟩, True.intro⟩, True.intro⟩, step176435⟩, True.intro⟩, step176436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57387 : Forces 13 101 10 [1,0,5,0,2,6,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step109606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109607⟩, True.intro⟩, step109608⟩, True.intro⟩, True.intro⟩, step109609⟩, True.intro⟩, step109610⟩, step109611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109612 : Forces 13 101 11 [1,0,5,0,2,6,0,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step264381 : Forces 13 101 13 [1,10,5,0,2,6,0,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step264382 : Forces 13 101 13 [1,10,5,12,2,6,0,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step264383 : Forces 13 101 13 [1,10,5,0,2,6,12,0,9,0,4,3] [] Required := by
  refine priced 10003 [(577,p 0xc98a499290712830941478e41862083102),(385,p 0xc98a49321071a2906),(1923,p 0xa5284210)] ?_
  decide +kernel

theorem step264384 : Forces 13 101 13 [1,10,5,0,2,6,0,12,9,0,4,3] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520992730939478c41862083102),(2308,p 0xa52839ce)] ?_
  decide +kernel

theorem step264385 : Forces 13 101 13 [1,10,5,0,2,6,0,0,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176437 : Forces 13 101 12 [1,10,5,0,2,6,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step264381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264382⟩, True.intro⟩, True.intro⟩, step264383⟩, step264384⟩, True.intro⟩, step264385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109613 : Forces 13 101 11 [1,10,5,0,2,6,0,0,9,0,4,3] [] Required := by
  refine advance 0 2 ?_ step176437
  decide +kernel

theorem step109614 : Forces 13 101 11 [1,0,5,10,2,6,0,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step109615 : Forces 13 101 11 [1,0,5,0,2,6,10,0,9,0,4,3] [] Required := by
  refine priced 10000 [(526,p 0x19314932520e250612828f1c831a3082),(527,p 0x193149264a0e210610828d14830e1882),(526,p 0x629421080e1882)] ?_
  decide +kernel

theorem step109616 : Forces 13 101 11 [1,0,5,0,2,6,0,10,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41324e612728d1883162882),(1,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step109617 : Forces 13 101 11 [1,0,5,0,2,6,0,0,9,10,4,3] [] Required := by
  refine priced 10001 [(1667,p 0x4d11ce60e728d14830e1882),(833,p 0x1344739839ca14840e1882)] ?_
  decide +kernel

theorem step57388 : Forces 13 101 10 [1,0,5,0,2,6,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step109612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109613⟩, True.intro⟩, step109614⟩, True.intro⟩, True.intro⟩, step109615⟩, step109616⟩, True.intro⟩, step109617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57389 : Forces 13 101 10 [1,0,5,0,2,6,0,0,0,9,4,3] [] Required := by
  refine priced 10001 [(1071,p 0x1955120e610728d18830e1882),(715,p 0x174d11ce60e728d14830e1882),(714,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step26135 : Forces 13 101 9 [1,0,5,0,2,6,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step57383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57384⟩, True.intro⟩, step57385⟩, True.intro⟩, True.intro⟩, step57386⟩, step57387⟩, step57388⟩, step57389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11909 : Forces 13 101 8 [1,0,5,0,2,6,0,0,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step26135
  decide +kernel

theorem step5069 : Forces 13 101 7 [1,0,5,0,2,6,0,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11909
  decide +kernel

theorem step26136 : Forces 13 101 9 [1,0,5,0,2,0,6,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step109618 : Forces 13 101 11 [1,8,5,0,2,0,6,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step109619 : Forces 13 101 11 [1,8,5,10,2,0,6,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step109620 : Forces 13 101 11 [1,8,5,0,2,10,6,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x5d344841c2908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step176438 : Forces 13 101 12 [1,8,5,0,2,0,6,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176439 : Forces 13 101 12 [1,8,5,11,2,0,6,10,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step176440 : Forces 13 101 12 [1,8,5,0,2,11,6,10,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264386 : Forces 13 101 13 [1,8,5,0,2,0,6,10,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264387 : Forces 13 101 13 [1,8,5,12,2,0,6,10,11,0,4,3] [] Required := by
  refine collision 1 5 6 9 27 ?_
  decide +kernel

theorem step264388 : Forces 13 101 13 [1,8,5,0,2,12,6,10,11,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264389 : Forces 13 101 13 [1,8,5,0,2,0,6,10,11,12,4,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step176441 : Forces 13 101 12 [1,8,5,0,2,0,6,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step264386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264387⟩, True.intro⟩, step264388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264390 : Forces 13 101 13 [1,8,5,0,2,0,6,10,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step264391 : Forces 13 101 13 [1,8,5,12,2,0,6,10,0,11,4,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step264392 : Forces 13 101 13 [1,8,5,0,2,12,6,10,0,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step449351 : Forces 13 101 18 [1,8,5,0,2,0,6,10,12,11,4,3] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449352 : Forces 13 101 18 [1,8,5,17,2,0,6,10,12,11,4,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step449353 : Forces 13 101 18 [1,8,5,0,2,17,6,10,12,11,4,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step444915 : Forces 13 101 17 [1,8,5,0,2,0,6,10,12,11,4,3] [] Required := by
  refine splitGap ?_ step449351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449352⟩, True.intro⟩, step449353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433246 : Forces 13 101 16 [1,8,5,0,2,0,6,10,12,11,4,3] [] Required := by
  refine advance 6 8 ?_ step444915
  decide +kernel

theorem step406616 : Forces 13 101 15 [1,8,5,0,2,0,6,10,12,11,4,3] [] Required := by
  refine advance 9 11 ?_ step433246
  decide +kernel

theorem step354451 : Forces 13 101 14 [1,8,5,0,2,0,6,10,12,11,4,3] [] Required := by
  refine advance 0 3 ?_ step406616
  decide +kernel

theorem step264393 : Forces 13 101 13 [1,8,5,0,2,0,6,10,12,11,4,3] [] Required := by
  refine advance 1 3 ?_ step354451
  decide +kernel

theorem step176442 : Forces 13 101 12 [1,8,5,0,2,0,6,10,0,11,4,3] [] Required := by
  refine splitGap ?_ step264390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264391⟩, True.intro⟩, step264392⟩, True.intro⟩, True.intro⟩, step264393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109621 : Forces 13 101 11 [1,8,5,0,2,0,6,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step176438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176439⟩, True.intro⟩, step176440⟩, True.intro⟩, True.intro⟩, step176441⟩, step176442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176443 : Forces 13 101 12 [1,8,5,0,2,0,6,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176444 : Forces 13 101 12 [1,8,5,11,2,0,6,0,10,0,4,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step176445 : Forces 13 101 12 [1,8,5,0,2,11,6,0,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264394 : Forces 13 101 13 [1,8,5,0,2,0,6,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264395 : Forces 13 101 13 [1,8,5,12,2,0,6,11,10,0,4,3] [] Required := by
  refine collision 1 5 6 9 27 ?_
  decide +kernel

theorem step264396 : Forces 13 101 13 [1,8,5,0,2,12,6,11,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264397 : Forces 13 101 13 [1,8,5,0,2,0,6,11,10,12,4,3] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step176446 : Forces 13 101 12 [1,8,5,0,2,0,6,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step264394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264395⟩, True.intro⟩, step264396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176447 : Forces 13 101 12 [1,8,5,0,2,0,6,0,10,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step109622 : Forces 13 101 11 [1,8,5,0,2,0,6,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step176443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176444⟩, True.intro⟩, step176445⟩, True.intro⟩, step176446⟩, True.intro⟩, step176447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109623 : Forces 13 101 11 [1,8,5,0,2,0,6,0,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step57390 : Forces 13 101 10 [1,8,5,0,2,0,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step109618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109619⟩, True.intro⟩, step109620⟩, True.intro⟩, step109621⟩, step109622⟩, step109623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26137 : Forces 13 101 9 [1,8,5,0,2,0,6,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57390
  decide +kernel

theorem step26138 : Forces 13 101 9 [1,0,5,8,2,0,6,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step26139 : Forces 13 101 9 [1,0,5,0,2,8,6,0,0,0,4,3] [] Required := by
  refine priced 10003 [(435,p 0x32caa4a0e250612828f1c83162882),(761,p 0x32ca64a0e210610828d14830e1882),(326,p 0xcaa990838b10830e1882),(543,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step57391 : Forces 13 101 10 [1,0,5,0,2,0,6,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step57392 : Forces 13 101 10 [1,9,5,0,2,0,6,8,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step57393 : Forces 13 101 10 [1,0,5,9,2,0,6,8,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step57394 : Forces 13 101 10 [1,0,5,0,2,9,6,8,0,0,4,3] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a04a4e252612928f1c831a3082),(606,p 0x659252812938d14830e1882),(303,p 0xca64a5014840e1882),(454,p 0x1925290e1882)] ?_
  decide +kernel

theorem step57395 : Forces 13 101 10 [1,0,5,0,2,0,6,8,9,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step109624 : Forces 13 101 11 [1,0,5,0,2,0,6,8,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109625 : Forces 13 101 11 [1,10,5,0,2,0,6,8,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step109626 : Forces 13 101 11 [1,0,5,10,2,0,6,8,0,9,4,3] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step109627 : Forces 13 101 11 [1,0,5,0,2,10,6,8,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step109628 : Forces 13 101 11 [1,0,5,0,2,0,6,8,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step57396 : Forces 13 101 10 [1,0,5,0,2,0,6,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step109624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109625⟩, True.intro⟩, step109626⟩, True.intro⟩, step109627⟩, True.intro⟩, True.intro⟩, step109628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26140 : Forces 13 101 9 [1,0,5,0,2,0,6,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step57391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57392⟩, True.intro⟩, step57393⟩, True.intro⟩, step57394⟩, True.intro⟩, True.intro⟩, step57395⟩, step57396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57397 : Forces 13 101 10 [1,0,5,0,2,0,6,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step176448 : Forces 13 101 12 [1,9,5,0,2,0,6,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176449 : Forces 13 101 12 [1,9,5,11,2,0,6,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step264398 : Forces 13 101 13 [1,9,5,0,2,11,6,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264399 : Forces 13 101 13 [1,9,5,12,2,11,6,0,8,0,4,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step444916 : Forces 13 101 17 [1,9,5,0,2,11,6,12,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444917 : Forces 13 101 17 [1,9,5,16,2,11,6,12,8,0,4,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step444918 : Forces 13 101 17 [1,9,5,0,2,11,6,12,8,16,4,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step433247 : Forces 13 101 16 [1,9,5,0,2,11,6,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step444916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406617 : Forces 13 101 15 [1,9,5,0,2,11,6,12,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433247
  decide +kernel

theorem step354452 : Forces 13 101 14 [1,9,5,0,2,11,6,12,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406617
  decide +kernel

theorem step264400 : Forces 13 101 13 [1,9,5,0,2,11,6,12,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354452
  decide +kernel

theorem step264401 : Forces 13 101 13 [1,9,5,0,2,11,6,0,8,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step176450 : Forces 13 101 12 [1,9,5,0,2,11,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step264398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264400⟩, True.intro⟩, step264401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264402 : Forces 13 101 13 [1,9,5,0,2,0,6,11,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264403 : Forces 13 101 13 [1,9,5,12,2,0,6,11,8,0,4,3] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step264404 : Forces 13 101 13 [1,9,5,0,2,12,6,11,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264405 : Forces 13 101 13 [1,9,5,0,2,0,6,11,8,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176451 : Forces 13 101 12 [1,9,5,0,2,0,6,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step264402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264403⟩, True.intro⟩, step264404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176452 : Forces 13 101 12 [1,9,5,0,2,0,6,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109629 : Forces 13 101 11 [1,9,5,0,2,0,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step176448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176449⟩, True.intro⟩, step176450⟩, True.intro⟩, step176451⟩, True.intro⟩, step176452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57398 : Forces 13 101 10 [1,9,5,0,2,0,6,0,8,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109629
  decide +kernel

theorem step57399 : Forces 13 101 10 [1,0,5,9,2,0,6,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step109630 : Forces 13 101 11 [1,0,5,0,2,9,6,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step109631 : Forces 13 101 11 [1,10,5,0,2,9,6,0,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step109632 : Forces 13 101 11 [1,0,5,10,2,9,6,0,8,0,4,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step109633 : Forces 13 101 11 [1,0,5,0,2,9,6,10,8,0,4,3] [] Required := by
  refine priced 10000 [(526,p 0x326292314814a38f1c831a3082),(527,p 0xc98a48d14830e1882),(526,p 0x314a0e1882)] ?_
  decide +kernel

theorem step109634 : Forces 13 101 11 [1,0,5,0,2,9,6,0,8,10,4,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step57400 : Forces 13 101 10 [1,0,5,0,2,9,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step109630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109631⟩, True.intro⟩, step109632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109633⟩, True.intro⟩, step109634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57401 : Forces 13 101 10 [1,0,5,0,2,0,6,9,8,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step57402 : Forces 13 101 10 [1,0,5,0,2,0,6,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26141 : Forces 13 101 9 [1,0,5,0,2,0,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step57397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57398⟩, True.intro⟩, step57399⟩, True.intro⟩, step57400⟩, True.intro⟩, step57401⟩, True.intro⟩, step57402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57403 : Forces 13 101 10 [1,0,5,0,2,0,6,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step57404 : Forces 13 101 10 [1,9,5,0,2,0,6,0,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step57405 : Forces 13 101 10 [1,0,5,9,2,0,6,0,0,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x659250726418a1cc4162882),(1,p 0x653250722398a18c4122082),(1,p 0x26990838f18c50e1882)] ?_
  decide +kernel

theorem step57406 : Forces 13 101 10 [1,0,5,0,2,9,6,0,0,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step57407 : Forces 13 101 10 [1,0,5,0,2,0,6,9,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step57408 : Forces 13 101 10 [1,0,5,0,2,0,6,0,9,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26142 : Forces 13 101 9 [1,0,5,0,2,0,6,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step57403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57404⟩, True.intro⟩, step57405⟩, True.intro⟩, step57406⟩, True.intro⟩, step57407⟩, step57408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11910 : Forces 13 101 8 [1,0,5,0,2,0,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step26136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26137⟩, True.intro⟩, step26138⟩, True.intro⟩, step26139⟩, True.intro⟩, step26140⟩, step26141⟩, step26142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5070 : Forces 13 101 7 [1,0,5,0,2,0,6,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11910
  decide +kernel

end Pure13L101
