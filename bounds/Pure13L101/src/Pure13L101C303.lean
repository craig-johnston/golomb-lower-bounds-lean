import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5082 : Forces 13 101 7 [1,0,0,0,2,0,0,5,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step5083 : Forces 13 101 7 [1,6,0,0,2,0,0,5,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step26185 : Forces 13 101 9 [1,0,6,0,2,0,0,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step109693 : Forces 13 101 11 [1,8,6,0,2,0,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step109694 : Forces 13 101 11 [1,8,6,10,2,0,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step176543 : Forces 13 101 12 [1,8,6,0,2,10,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step176544 : Forces 13 101 12 [1,8,6,11,2,10,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step354475 : Forces 13 101 14 [1,8,6,0,2,10,11,5,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step354476 : Forces 13 101 14 [1,8,6,13,2,10,11,5,0,0,4,3] [] Required := by
  refine collision 2 5 5 7 21 ?_
  decide +kernel

theorem step449354 : Forces 13 101 18 [1,8,6,0,2,10,11,5,13,0,4,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449355 : Forces 13 101 18 [1,8,6,17,2,10,11,5,13,0,4,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step449356 : Forces 13 101 18 [1,8,6,0,2,10,11,5,13,17,4,3] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step444925 : Forces 13 101 17 [1,8,6,0,2,10,11,5,13,0,4,3] [] Required := by
  refine splitGap ?_ step449354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433265 : Forces 13 101 16 [1,8,6,0,2,10,11,5,13,0,4,3] [] Required := by
  refine advance 6 8 ?_ step444925
  decide +kernel

theorem step406631 : Forces 13 101 15 [1,8,6,0,2,10,11,5,13,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433265
  decide +kernel

theorem step354477 : Forces 13 101 14 [1,8,6,0,2,10,11,5,13,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406631
  decide +kernel

theorem step354478 : Forces 13 101 14 [1,8,6,0,2,10,11,5,0,13,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step264464 : Forces 13 101 13 [1,8,6,0,2,10,11,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step354475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354477⟩, step354478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176545 : Forces 13 101 12 [1,8,6,0,2,10,11,5,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264464
  decide +kernel

theorem step176546 : Forces 13 101 12 [1,8,6,0,2,10,0,5,11,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step176547 : Forces 13 101 12 [1,8,6,0,2,10,0,5,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109695 : Forces 13 101 11 [1,8,6,0,2,10,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step176543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176544⟩, True.intro⟩, True.intro⟩, step176545⟩, True.intro⟩, step176546⟩, step176547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109696 : Forces 13 101 11 [1,8,6,0,2,0,10,5,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step109697 : Forces 13 101 11 [1,8,6,0,2,0,0,5,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step109698 : Forces 13 101 11 [1,8,6,0,2,0,0,5,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step57481 : Forces 13 101 10 [1,8,6,0,2,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step109693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109694⟩, True.intro⟩, step109695⟩, step109696⟩, True.intro⟩, step109697⟩, step109698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26186 : Forces 13 101 9 [1,8,6,0,2,0,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57481
  decide +kernel

theorem step26187 : Forces 13 101 9 [1,0,6,8,2,0,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step57482 : Forces 13 101 10 [1,0,6,0,2,8,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step57483 : Forces 13 101 10 [1,9,6,0,2,8,0,5,0,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step57484 : Forces 13 101 10 [1,0,6,9,2,8,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step57485 : Forces 13 101 10 [1,0,6,0,2,8,9,5,0,0,4,3] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e31261692932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step57486 : Forces 13 101 10 [1,0,6,0,2,8,0,5,9,0,4,3] [] Required := by
  refine priced 9998 [(238,p 0x19314918a41724e612728d18831a3082),(476,p 0x19314918a41724e612728d1883162882),(238,p 0x19314918a41324e612728d1883162882),(953,p 0xa1082)] ?_
  decide +kernel

theorem step176548 : Forces 13 101 12 [1,0,6,0,2,8,0,5,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step406632 : Forces 13 101 15 [1,11,6,0,2,8,0,5,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step406633 : Forces 13 101 15 [1,11,6,14,2,8,0,5,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step433266 : Forces 13 101 16 [1,11,6,0,2,8,14,5,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step433267 : Forces 13 101 16 [1,11,6,15,2,8,14,5,0,9,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step433268 : Forces 13 101 16 [1,11,6,0,2,8,14,5,15,9,4,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step406634 : Forces 13 101 15 [1,11,6,0,2,8,14,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step433266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406635 : Forces 13 101 15 [1,11,6,0,2,8,0,5,14,9,4,3] [] Required := by
  refine priced 10000 [(667,p 0x992730839468c41852082902),(666,p 0x2641cc20e51a2906)] ?_
  decide +kernel

theorem step354479 : Forces 13 101 14 [1,11,6,0,2,8,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step406632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406633⟩, True.intro⟩, True.intro⟩, step406634⟩, True.intro⟩, step406635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264465 : Forces 13 101 13 [1,11,6,0,2,8,0,5,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step354479
  decide +kernel

theorem step176549 : Forces 13 101 12 [1,11,6,0,2,8,0,5,0,9,4,3] [] Required := by
  refine advance 0 2 ?_ step264465
  decide +kernel

theorem step176550 : Forces 13 101 12 [1,0,6,11,2,8,0,5,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step176551 : Forces 13 101 12 [1,0,6,0,2,8,11,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step176552 : Forces 13 101 12 [1,0,6,0,2,8,0,5,11,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step109699 : Forces 13 101 11 [1,0,6,0,2,8,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step176548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step176549⟩, True.intro⟩, step176550⟩, True.intro⟩, True.intro⟩, step176551⟩, True.intro⟩, step176552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57487 : Forces 13 101 10 [1,0,6,0,2,8,0,5,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step109699
  decide +kernel

theorem step26188 : Forces 13 101 9 [1,0,6,0,2,8,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step57482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57483⟩, True.intro⟩, step57484⟩, True.intro⟩, True.intro⟩, step57485⟩, True.intro⟩, step57486⟩, step57487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57488 : Forces 13 101 10 [1,0,6,0,2,0,8,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step176553 : Forces 13 101 12 [1,9,6,0,2,0,8,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176554 : Forces 13 101 12 [1,9,6,11,2,0,8,5,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step176555 : Forces 13 101 12 [1,9,6,0,2,11,8,5,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step176556 : Forces 13 101 12 [1,9,6,0,2,0,8,5,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step176557 : Forces 13 101 12 [1,9,6,0,2,0,8,5,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109700 : Forces 13 101 11 [1,9,6,0,2,0,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step176553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176554⟩, True.intro⟩, step176555⟩, True.intro⟩, True.intro⟩, step176556⟩, step176557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57489 : Forces 13 101 10 [1,9,6,0,2,0,8,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109700
  decide +kernel

theorem step57490 : Forces 13 101 10 [1,0,6,9,2,0,8,5,0,0,4,3] [] Required := by
  refine priced 10000 [(411,p 0x1964c4a0524e4c8314318818c3162882),(222,p 0x1964c4a04a4e4c8314318818c3162882),(126,p 0xcb25a50252722418a18c4162882),(159,p 0x657292812939120c5162882),(601,p 0x32992941118c50e1882),(32,p 0xca64a5018c60e1882),(31,p 0x2a4a5218c60e1882)] ?_
  decide +kernel

theorem step57491 : Forces 13 101 10 [1,0,6,0,2,9,8,5,0,0,4,3] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e31261692932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step57492 : Forces 13 101 10 [1,0,6,0,2,0,8,5,9,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step57493 : Forces 13 101 10 [1,0,6,0,2,0,8,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step26189 : Forces 13 101 9 [1,0,6,0,2,0,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step57488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57489⟩, True.intro⟩, step57490⟩, True.intro⟩, step57491⟩, True.intro⟩, True.intro⟩, step57492⟩, step57493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26190 : Forces 13 101 9 [1,0,6,0,2,0,0,5,8,0,4,3] [] Required := by
  refine priced 125 [(1,p 0x32629231482e99262911c831a3082),(7,p 0x32629231482e992628d1883162882),(1,p 0x32629231482a992628d1883162882),(3,p 0x326292314826890628d1883162882),(3,p 0x3cd18c50e1882)] ?_
  decide +kernel

theorem step57494 : Forces 13 101 10 [1,0,6,0,2,0,0,5,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step57495 : Forces 13 101 10 [1,9,6,0,2,0,0,5,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step57496 : Forces 13 101 10 [1,0,6,9,2,0,0,5,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step109701 : Forces 13 101 11 [1,0,6,0,2,9,0,5,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step109702 : Forces 13 101 11 [1,10,6,0,2,9,0,5,0,8,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step109703 : Forces 13 101 11 [1,0,6,10,2,9,0,5,0,8,4,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109704 : Forces 13 101 11 [1,0,6,0,2,9,10,5,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step109705 : Forces 13 101 11 [1,0,6,0,2,9,0,5,10,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step57497 : Forces 13 101 10 [1,0,6,0,2,9,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step109701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109702⟩, True.intro⟩, step109703⟩, True.intro⟩, True.intro⟩, step109704⟩, True.intro⟩, step109705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109706 : Forces 13 101 11 [1,0,6,0,2,0,9,5,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109707 : Forces 13 101 11 [1,10,6,0,2,0,9,5,0,8,4,3] [] Required := by
  refine priced 9999 [(769,p 0x64c4a0524e44831468a41852082902),(1539,p 0x4a523463142908),(769,p 0x25291a318a)] ?_
  decide +kernel

theorem step109708 : Forces 13 101 11 [1,0,6,10,2,0,9,5,0,8,4,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109709 : Forces 13 101 11 [1,0,6,0,2,10,9,5,0,8,4,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109710 : Forces 13 101 11 [1,0,6,0,2,0,9,5,10,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step57498 : Forces 13 101 10 [1,0,6,0,2,0,9,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step109706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109707⟩, True.intro⟩, step109708⟩, True.intro⟩, step109709⟩, True.intro⟩, True.intro⟩, step109710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57499 : Forces 13 101 10 [1,0,6,0,2,0,0,5,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step26191 : Forces 13 101 9 [1,0,6,0,2,0,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step57494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57495⟩, True.intro⟩, step57496⟩, True.intro⟩, step57497⟩, step57498⟩, True.intro⟩, step57499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11917 : Forces 13 101 8 [1,0,6,0,2,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step26185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26186⟩, True.intro⟩, step26187⟩, True.intro⟩, step26188⟩, step26189⟩, True.intro⟩, step26190⟩, step26191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5084 : Forces 13 101 7 [1,0,6,0,2,0,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11917
  decide +kernel

theorem step5085 : Forces 13 101 7 [1,0,0,6,2,0,0,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step57500 : Forces 13 101 10 [1,0,0,0,2,6,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step176558 : Forces 13 101 12 [1,9,0,0,2,6,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264466 : Forces 13 101 13 [1,9,11,0,2,6,0,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step264467 : Forces 13 101 13 [1,9,11,12,2,6,0,5,0,0,4,3] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step264468 : Forces 13 101 13 [1,9,11,0,2,6,12,5,0,0,4,3] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step264469 : Forces 13 101 13 [1,9,11,0,2,6,0,5,12,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939478c41852082902)] ?_
  decide +kernel

theorem step354480 : Forces 13 101 14 [1,9,11,0,2,6,0,5,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step354481 : Forces 13 101 14 [1,9,11,13,2,6,0,5,0,12,4,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step354482 : Forces 13 101 14 [1,9,11,0,2,6,13,5,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step354483 : Forces 13 101 14 [1,9,11,0,2,6,0,5,13,12,4,3] [] Required := by
  refine priced 11 [(1,p 0xa92730939478c41852082902)] ?_
  decide +kernel

theorem step264470 : Forces 13 101 13 [1,9,11,0,2,6,0,5,0,12,4,3] [] Required := by
  refine splitGap ?_ step354480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354481⟩, True.intro⟩, True.intro⟩, step354482⟩, True.intro⟩, step354483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176559 : Forces 13 101 12 [1,9,11,0,2,6,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step264466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264467⟩, True.intro⟩, True.intro⟩, step264468⟩, True.intro⟩, step264469⟩, step264470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176560 : Forces 13 101 12 [1,9,0,11,2,6,0,5,0,0,4,3] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0992730839441c834618830c2),(769,p 0xb92948739c18c6),(1539,p 0x5494a439ce)] ?_
  decide +kernel

theorem step176561 : Forces 13 101 12 [1,9,0,0,2,6,11,5,0,0,4,3] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x32a92940d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step176562 : Forces 13 101 12 [1,9,0,0,2,6,0,5,11,0,4,3] [] Required := by
  refine priced 10001 [(741,p 0x19314918a41324e612728f34518828c2),(370,p 0x19314916a41320e610728d2c318818c2)] ?_
  decide +kernel

theorem step264471 : Forces 13 101 13 [1,9,0,0,2,6,0,5,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step354484 : Forces 13 101 14 [1,9,12,0,2,6,0,5,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step354485 : Forces 13 101 14 [1,9,12,13,2,6,0,5,0,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354486 : Forces 13 101 14 [1,9,12,0,2,6,13,5,0,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step354487 : Forces 13 101 14 [1,9,12,0,2,6,0,5,13,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step264472 : Forces 13 101 13 [1,9,12,0,2,6,0,5,0,11,4,3] [] Required := by
  refine splitGap ?_ step354484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354485⟩, True.intro⟩, True.intro⟩, step354486⟩, True.intro⟩, step354487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264473 : Forces 13 101 13 [1,9,0,12,2,6,0,5,0,11,4,3] [] Required := by
  refine priced 9997 [(625,p 0x64c4a0b92730939441c834618830c2),(208,p 0x64c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step264474 : Forces 13 101 13 [1,9,0,0,2,6,12,5,0,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step264475 : Forces 13 101 13 [1,9,0,0,2,6,0,5,12,11,4,3] [] Required := by
  refine priced 10001 [(741,p 0x1324e612728f34518828c2),(370,p 0x1320e610728d2c318818c2)] ?_
  decide +kernel

theorem step176563 : Forces 13 101 12 [1,9,0,0,2,6,0,5,0,11,4,3] [] Required := by
  refine splitGap ?_ step264471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264472⟩, step264473⟩, True.intro⟩, True.intro⟩, step264474⟩, True.intro⟩, step264475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109711 : Forces 13 101 11 [1,9,0,0,2,6,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step176558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176559⟩, step176560⟩, True.intro⟩, True.intro⟩, step176561⟩, True.intro⟩, step176562⟩, step176563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57501 : Forces 13 101 10 [1,9,0,0,2,6,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109711
  decide +kernel

theorem step57502 : Forces 13 101 10 [1,0,9,0,2,6,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(763,p 0x32c98941324e612728f1883162882),(254,p 0x32b94941120e610728d14830e1882),(169,p 0xca64a5044839839ca14840e1882),(1102,p 0x294a0a1082)] ?_
  decide +kernel

theorem step57503 : Forces 13 101 10 [1,0,0,9,2,6,0,5,0,0,4,3] [] Required := by
  refine priced 9998 [(192,p 0x32c98941524e612728839079a3082),(481,p 0x32c98941524e61272883906962882),(192,p 0x32c98941320e61072883906962882),(770,p 0xb52838a1082)] ?_
  decide +kernel

theorem step57504 : Forces 13 101 10 [1,0,0,0,2,6,9,5,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step57505 : Forces 13 101 10 [1,0,0,0,2,6,0,5,9,0,4,3] [] Required := by
  refine priced 10001 [(182,p 0x32629231482a49cc24e51a6962882),(727,p 0x32629231482649cc24e51a6962882),(182,p 0x32629231482649cc24e51a58e1882)] ?_
  decide +kernel

theorem step57506 : Forces 13 101 10 [1,0,0,0,2,6,0,5,0,9,4,3] [] Required := by
  refine priced 10002 [(465,p 0x1931282a49cc24e52269a3082),(233,p 0x1931282641cc20e51a58e1882),(465,p 0x1729282241cc20e51a58e1882),(930,p 0x38a1082)] ?_
  decide +kernel

theorem step26192 : Forces 13 101 9 [1,0,0,0,2,6,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step57500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57501⟩, step57502⟩, step57503⟩, True.intro⟩, True.intro⟩, step57504⟩, True.intro⟩, step57505⟩, step57506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11918 : Forces 13 101 8 [1,0,0,0,2,6,0,5,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step26192
  decide +kernel

theorem step5086 : Forces 13 101 7 [1,0,0,0,2,6,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11918
  decide +kernel

theorem step26193 : Forces 13 101 9 [1,0,0,0,2,0,6,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step109712 : Forces 13 101 11 [1,8,0,0,2,0,6,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step264476 : Forces 13 101 13 [1,8,10,0,2,0,6,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step264477 : Forces 13 101 13 [1,8,10,12,2,0,6,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883103186)] ?_
  decide +kernel

theorem step264478 : Forces 13 101 13 [1,8,10,0,2,12,6,5,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step264479 : Forces 13 101 13 [1,8,10,0,2,0,6,5,12,0,4,3] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step264480 : Forces 13 101 13 [1,8,10,0,2,0,6,5,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step176564 : Forces 13 101 12 [1,8,10,0,2,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step264476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264477⟩, True.intro⟩, step264478⟩, True.intro⟩, True.intro⟩, step264479⟩, step264480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109713 : Forces 13 101 11 [1,8,10,0,2,0,6,5,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step176564
  decide +kernel

theorem step109714 : Forces 13 101 11 [1,8,0,10,2,0,6,5,0,0,4,3] [] Required := by
  refine priced 9997 [(357,p 0x1964c4a0624e4c9314418834518828c2),(714,p 0x1964a4a04a4e44831439882c518828c2),(715,p 0x5294)] ?_
  decide +kernel

theorem step109715 : Forces 13 101 11 [1,8,0,0,2,10,6,5,0,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0524e252612929134518828c2),(2,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step109716 : Forces 13 101 11 [1,8,0,0,2,0,6,5,10,0,4,3] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step264481 : Forces 13 101 13 [1,8,0,0,2,0,6,5,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step354488 : Forces 13 101 14 [1,8,12,0,2,0,6,5,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step444926 : Forces 13 101 17 [1,8,12,13,2,0,6,5,0,10,4,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step444927 : Forces 13 101 17 [1,8,12,13,2,16,6,5,0,10,4,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step444928 : Forces 13 101 17 [1,8,12,13,2,0,6,5,16,10,4,3] [] Required := by
  refine collision 1 4 8 12 33 ?_
  decide +kernel

theorem step433269 : Forces 13 101 16 [1,8,12,13,2,0,6,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step444926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444927⟩, True.intro⟩, True.intro⟩, step444928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406636 : Forces 13 101 15 [1,8,12,13,2,0,6,5,0,10,4,3] [] Required := by
  refine advance 3 5 ?_ step433269
  decide +kernel

theorem step354489 : Forces 13 101 14 [1,8,12,13,2,0,6,5,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step406636
  decide +kernel

theorem step354490 : Forces 13 101 14 [1,8,12,0,2,13,6,5,0,10,4,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step354491 : Forces 13 101 14 [1,8,12,0,2,0,6,5,13,10,4,3] [] Required := by
  refine priced 9996 [(76,p 0x54a31499041882084102),(687,p 0x4c931478a41852082902),(153,p 0x4c831478a41852082902)] ?_
  decide +kernel

theorem step264482 : Forces 13 101 13 [1,8,12,0,2,0,6,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step354488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354489⟩, True.intro⟩, step354490⟩, True.intro⟩, True.intro⟩, step354491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264483 : Forces 13 101 13 [1,8,0,12,2,0,6,5,0,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step264484 : Forces 13 101 13 [1,8,0,0,2,12,6,5,0,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step264485 : Forces 13 101 13 [1,8,0,0,2,0,6,5,12,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step176565 : Forces 13 101 12 [1,8,0,0,2,0,6,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step264481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264482⟩, step264483⟩, True.intro⟩, step264484⟩, True.intro⟩, True.intro⟩, step264485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109717 : Forces 13 101 11 [1,8,0,0,2,0,6,5,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step176565
  decide +kernel

theorem step57507 : Forces 13 101 10 [1,8,0,0,2,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step109712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109713⟩, step109714⟩, True.intro⟩, step109715⟩, True.intro⟩, True.intro⟩, step109716⟩, step109717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26194 : Forces 13 101 9 [1,8,0,0,2,0,6,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57507
  decide +kernel

theorem step57508 : Forces 13 101 10 [1,0,8,0,2,0,6,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step264486 : Forces 13 101 13 [1,9,8,0,2,0,6,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step264487 : Forces 13 101 13 [1,9,8,12,2,0,6,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883103186)] ?_
  decide +kernel

theorem step264488 : Forces 13 101 13 [1,9,8,0,2,12,6,5,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step264489 : Forces 13 101 13 [1,9,8,0,2,0,6,5,12,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step354492 : Forces 13 101 14 [1,9,8,0,2,0,6,5,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step354493 : Forces 13 101 14 [1,9,8,13,2,0,6,5,0,12,4,3] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4483143188)] ?_
  decide +kernel

theorem step354494 : Forces 13 101 14 [1,9,8,0,2,13,6,5,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step354495 : Forces 13 101 14 [1,9,8,0,2,0,6,5,13,12,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264490 : Forces 13 101 13 [1,9,8,0,2,0,6,5,0,12,4,3] [] Required := by
  refine splitGap ?_ step354492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354493⟩, True.intro⟩, step354494⟩, True.intro⟩, True.intro⟩, step354495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176566 : Forces 13 101 12 [1,9,8,0,2,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step264486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264487⟩, True.intro⟩, step264488⟩, True.intro⟩, True.intro⟩, step264489⟩, step264490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109718 : Forces 13 101 11 [1,9,8,0,2,0,6,5,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step176566
  decide +kernel

theorem step57509 : Forces 13 101 10 [1,9,8,0,2,0,6,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109718
  decide +kernel

theorem step57510 : Forces 13 101 10 [1,0,8,9,2,0,6,5,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step57511 : Forces 13 101 10 [1,0,8,0,2,9,6,5,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step57512 : Forces 13 101 10 [1,0,8,0,2,0,6,5,9,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step109719 : Forces 13 101 11 [1,0,8,0,2,0,6,5,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109720 : Forces 13 101 11 [1,10,8,0,2,0,6,5,0,9,4,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step109721 : Forces 13 101 11 [1,0,8,10,2,0,6,5,0,9,4,3] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e448314398818c3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step109722 : Forces 13 101 11 [1,0,8,0,2,10,6,5,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step109723 : Forces 13 101 11 [1,0,8,0,2,0,6,5,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step57513 : Forces 13 101 10 [1,0,8,0,2,0,6,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step109719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109720⟩, True.intro⟩, step109721⟩, True.intro⟩, step109722⟩, True.intro⟩, True.intro⟩, step109723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26195 : Forces 13 101 9 [1,0,8,0,2,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step57508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57509⟩, True.intro⟩, step57510⟩, True.intro⟩, step57511⟩, True.intro⟩, True.intro⟩, step57512⟩, step57513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26196 : Forces 13 101 9 [1,0,0,8,2,0,6,5,0,0,4,3] [] Required := by
  refine priced 50 [(3,p 0x32c98940c49c89062883106962882),(2,p 0x32c94940949c89062883106962882)] ?_
  decide +kernel

theorem step26197 : Forces 13 101 9 [1,0,0,0,2,8,6,5,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step26198 : Forces 13 101 9 [1,0,0,0,2,0,6,5,8,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step26199 : Forces 13 101 9 [1,0,0,0,2,0,6,5,0,8,4,3] [] Required := by
  refine priced 9998 [(588,p 0x19312818939324c5226962882),(147,p 0x19312814939120c5226962882),(294,p 0x12948f1cc51648e1882),(147,p 0xd18c51638a1082),(1324,p 0x38a1082)] ?_
  decide +kernel

theorem step11919 : Forces 13 101 8 [1,0,0,0,2,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step26193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26194⟩, step26195⟩, step26196⟩, True.intro⟩, step26197⟩, True.intro⟩, True.intro⟩, step26198⟩, step26199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5087 : Forces 13 101 7 [1,0,0,0,2,0,6,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11919
  decide +kernel

theorem step5088 : Forces 13 101 7 [1,0,0,0,2,0,0,5,6,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x64c52462905d324c51e6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step26200 : Forces 13 101 9 [1,0,0,0,2,0,0,5,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step176567 : Forces 13 101 12 [1,8,0,0,2,0,0,5,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step176568 : Forces 13 101 12 [1,8,11,0,2,0,0,5,0,6,4,3] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step176569 : Forces 13 101 12 [1,8,0,11,2,0,0,5,0,6,4,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step176570 : Forces 13 101 12 [1,8,0,0,2,11,0,5,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step264491 : Forces 13 101 13 [1,8,0,0,2,0,11,5,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step406637 : Forces 13 101 15 [1,8,12,0,2,0,11,5,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step406638 : Forces 13 101 15 [1,8,12,14,2,0,11,5,0,6,4,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step406639 : Forces 13 101 15 [1,8,12,0,2,14,11,5,0,6,4,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step406640 : Forces 13 101 15 [1,8,12,0,2,0,11,5,14,6,4,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step354496 : Forces 13 101 14 [1,8,12,0,2,0,11,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step406637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406638⟩, True.intro⟩, step406639⟩, True.intro⟩, True.intro⟩, step406640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264492 : Forces 13 101 13 [1,8,12,0,2,0,11,5,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step354496
  decide +kernel

theorem step264493 : Forces 13 101 13 [1,8,0,12,2,0,11,5,0,6,4,3] [] Required := by
  refine priced 9998 [(714,p 0x64c4a05a4e44831439882c518828c2),(2143,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step264494 : Forces 13 101 13 [1,8,0,0,2,12,11,5,0,6,4,3] [] Required := by
  refine priced 2 [(1,p 0x25291618c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step264495 : Forces 13 101 13 [1,8,0,0,2,0,11,5,12,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step176571 : Forces 13 101 12 [1,8,0,0,2,0,11,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step264491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264492⟩, step264493⟩, True.intro⟩, step264494⟩, True.intro⟩, True.intro⟩, step264495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176572 : Forces 13 101 12 [1,8,0,0,2,0,0,5,11,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step109724 : Forces 13 101 11 [1,8,0,0,2,0,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step176567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176568⟩, step176569⟩, True.intro⟩, step176570⟩, step176571⟩, True.intro⟩, step176572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57514 : Forces 13 101 10 [1,8,0,0,2,0,0,5,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step109724
  decide +kernel

theorem step26201 : Forces 13 101 9 [1,8,0,0,2,0,0,5,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step57514
  decide +kernel

theorem step57515 : Forces 13 101 10 [1,0,8,0,2,0,0,5,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step57516 : Forces 13 101 10 [1,9,8,0,2,0,0,5,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step57517 : Forces 13 101 10 [1,0,8,9,2,0,0,5,0,6,4,3] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step57518 : Forces 13 101 10 [1,0,8,0,2,9,0,5,0,6,4,3] [] Required := by
  refine priced 50 [(2,p 0xc98941320e610728d1883162882),(2,p 0xc94941120e610728d14830e1882),(4,p 0xb94941120e610728d14830e1882),(5,p 0xa1082)] ?_
  decide +kernel

theorem step57519 : Forces 13 101 10 [1,0,8,0,2,0,9,5,0,6,4,3] [] Required := by
  refine priced 10000 [(909,p 0xc98940b49c890628f1883162882),(909,p 0xd18c50a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step57520 : Forces 13 101 10 [1,0,8,0,2,0,0,5,9,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step26202 : Forces 13 101 9 [1,0,8,0,2,0,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step57515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57516⟩, True.intro⟩, step57517⟩, True.intro⟩, step57518⟩, step57519⟩, True.intro⟩, step57520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26203 : Forces 13 101 9 [1,0,0,8,2,0,0,5,0,6,4,3] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step26204 : Forces 13 101 9 [1,0,0,0,2,8,0,5,0,6,4,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step26205 : Forces 13 101 9 [1,0,0,0,2,0,8,5,0,6,4,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step26206 : Forces 13 101 9 [1,0,0,0,2,0,0,5,8,6,4,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step11920 : Forces 13 101 8 [1,0,0,0,2,0,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step26200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26201⟩, step26202⟩, step26203⟩, True.intro⟩, step26204⟩, step26205⟩, True.intro⟩, step26206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5089 : Forces 13 101 7 [1,0,0,0,2,0,0,5,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step11920
  decide +kernel

theorem step1865 : Forces 13 101 6 [1,0,0,0,2,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step5082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5083⟩, step5084⟩, step5085⟩, True.intro⟩, step5086⟩, step5087⟩, True.intro⟩, step5088⟩, step5089⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
