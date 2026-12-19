import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30883 : Forces 13 101 9 [1,0,6,0,7,4,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step120356 : Forces 13 101 11 [1,8,6,0,7,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step120357 : Forces 13 101 11 [1,8,6,10,7,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step120358 : Forces 13 101 11 [1,8,6,0,7,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step279730 : Forces 13 101 13 [1,8,6,0,7,4,0,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step279731 : Forces 13 101 13 [1,8,6,12,7,4,0,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step279732 : Forces 13 101 13 [1,8,6,0,7,4,12,10,0,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step363494 : Forces 13 101 14 [1,8,6,0,7,4,0,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363495 : Forces 13 101 14 [1,8,6,13,7,4,0,10,12,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445657 : Forces 13 101 17 [1,8,6,0,7,4,13,10,12,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445658 : Forces 13 101 17 [1,8,6,16,7,4,13,10,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step445659 : Forces 13 101 17 [1,8,6,0,7,4,13,10,12,16,2,3] [] Required := by
  refine priced 1 [(1,p 0x2108)] ?_
  decide +kernel

theorem step435508 : Forces 13 101 16 [1,8,6,0,7,4,13,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step445657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411368 : Forces 13 101 15 [1,8,6,0,7,4,13,10,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435508
  decide +kernel

theorem step363496 : Forces 13 101 14 [1,8,6,0,7,4,13,10,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step411368
  decide +kernel

theorem step363497 : Forces 13 101 14 [1,8,6,0,7,4,0,10,12,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step279733 : Forces 13 101 13 [1,8,6,0,7,4,0,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step363494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363495⟩, True.intro⟩, True.intro⟩, step363496⟩, True.intro⟩, True.intro⟩, step363497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279734 : Forces 13 101 13 [1,8,6,0,7,4,0,10,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191729 : Forces 13 101 12 [1,8,6,0,7,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step279730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279731⟩, True.intro⟩, True.intro⟩, step279732⟩, True.intro⟩, step279733⟩, step279734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120359 : Forces 13 101 11 [1,8,6,0,7,4,0,10,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191729
  decide +kernel

theorem step279735 : Forces 13 101 13 [1,8,6,0,7,4,0,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step279736 : Forces 13 101 13 [1,8,6,12,7,4,0,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step279737 : Forces 13 101 13 [1,8,6,0,7,4,12,0,10,0,2,3] [] Required := by
  refine priced 4999 [(263,p 0xc98a499250712830941478e41862083102),(1316,p 0x16a5084202108)] ?_
  decide +kernel

theorem step363498 : Forces 13 101 14 [1,8,6,0,7,4,0,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363499 : Forces 13 101 14 [1,8,6,13,7,4,0,12,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445660 : Forces 13 101 17 [1,8,6,0,7,4,13,12,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445661 : Forces 13 101 17 [1,8,6,16,7,4,13,12,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step445662 : Forces 13 101 17 [1,8,6,0,7,4,13,12,10,16,2,3] [] Required := by
  refine priced 1 [(1,p 0x2108)] ?_
  decide +kernel

theorem step435509 : Forces 13 101 16 [1,8,6,0,7,4,13,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step445660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411369 : Forces 13 101 15 [1,8,6,0,7,4,13,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435509
  decide +kernel

theorem step363500 : Forces 13 101 14 [1,8,6,0,7,4,13,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step411369
  decide +kernel

theorem step363501 : Forces 13 101 14 [1,8,6,0,7,4,0,12,10,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step279738 : Forces 13 101 13 [1,8,6,0,7,4,0,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step363498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363499⟩, True.intro⟩, True.intro⟩, step363500⟩, True.intro⟩, True.intro⟩, step363501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279739 : Forces 13 101 13 [1,8,6,0,7,4,0,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191730 : Forces 13 101 12 [1,8,6,0,7,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279736⟩, True.intro⟩, True.intro⟩, step279737⟩, step279738⟩, True.intro⟩, step279739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120360 : Forces 13 101 11 [1,8,6,0,7,4,0,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191730
  decide +kernel

theorem step120361 : Forces 13 101 11 [1,8,6,0,7,4,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65396 : Forces 13 101 10 [1,8,6,0,7,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120357⟩, True.intro⟩, True.intro⟩, step120358⟩, step120359⟩, step120360⟩, step120361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30884 : Forces 13 101 9 [1,8,6,0,7,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65396
  decide +kernel

theorem step30885 : Forces 13 101 9 [1,0,6,8,7,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step65397 : Forces 13 101 10 [1,0,6,0,7,4,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65398 : Forces 13 101 10 [1,9,6,0,7,4,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c84202108),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step65399 : Forces 13 101 10 [1,0,6,9,7,4,8,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65400 : Forces 13 101 10 [1,0,6,0,7,4,8,9,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step120362 : Forces 13 101 11 [1,0,6,0,7,4,8,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120363 : Forces 13 101 11 [1,10,6,0,7,4,8,0,9,0,2,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step120364 : Forces 13 101 11 [1,0,6,10,7,4,8,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120365 : Forces 13 101 11 [1,0,6,0,7,4,8,10,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step120366 : Forces 13 101 11 [1,0,6,0,7,4,8,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65401 : Forces 13 101 10 [1,0,6,0,7,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120363⟩, True.intro⟩, step120364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120365⟩, True.intro⟩, step120366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65402 : Forces 13 101 10 [1,0,6,0,7,4,8,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30886 : Forces 13 101 9 [1,0,6,0,7,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65398⟩, True.intro⟩, step65399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65400⟩, step65401⟩, step65402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65403 : Forces 13 101 10 [1,0,6,0,7,4,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step279740 : Forces 13 101 13 [1,9,6,0,7,4,0,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step279741 : Forces 13 101 13 [1,9,6,12,7,4,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step279742 : Forces 13 101 13 [1,9,6,0,7,4,12,8,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step363502 : Forces 13 101 14 [1,9,6,0,7,4,0,8,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363503 : Forces 13 101 14 [1,9,6,13,7,4,0,8,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step411370 : Forces 13 101 15 [1,9,6,0,7,4,13,8,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411371 : Forces 13 101 15 [1,9,6,14,7,4,13,8,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step411372 : Forces 13 101 15 [1,9,6,0,7,4,13,8,12,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363504 : Forces 13 101 14 [1,9,6,0,7,4,13,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step411370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363505 : Forces 13 101 14 [1,9,6,0,7,4,0,8,12,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279743 : Forces 13 101 13 [1,9,6,0,7,4,0,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step363502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363503⟩, True.intro⟩, True.intro⟩, step363504⟩, True.intro⟩, True.intro⟩, step363505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279744 : Forces 13 101 13 [1,9,6,0,7,4,0,8,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step191731 : Forces 13 101 12 [1,9,6,0,7,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279741⟩, True.intro⟩, True.intro⟩, step279742⟩, True.intro⟩, step279743⟩, step279744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120367 : Forces 13 101 11 [1,9,6,0,7,4,0,8,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191731
  decide +kernel

theorem step65404 : Forces 13 101 10 [1,9,6,0,7,4,0,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120367
  decide +kernel

theorem step65405 : Forces 13 101 10 [1,0,6,9,7,4,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65406 : Forces 13 101 10 [1,0,6,0,7,4,9,8,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step120368 : Forces 13 101 11 [1,0,6,0,7,4,0,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step120369 : Forces 13 101 11 [1,10,6,0,7,4,0,8,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step120370 : Forces 13 101 11 [1,0,6,10,7,4,0,8,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step120371 : Forces 13 101 11 [1,0,6,0,7,4,10,8,9,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120372 : Forces 13 101 11 [1,0,6,0,7,4,0,8,9,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x10738910830e1882),(1,p 0x39ce)] ?_
  decide +kernel

theorem step65407 : Forces 13 101 10 [1,0,6,0,7,4,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step120368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120369⟩, True.intro⟩, step120370⟩, True.intro⟩, True.intro⟩, step120371⟩, True.intro⟩, True.intro⟩, step120372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65408 : Forces 13 101 10 [1,0,6,0,7,4,0,8,0,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30887 : Forces 13 101 9 [1,0,6,0,7,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65404⟩, True.intro⟩, step65405⟩, True.intro⟩, True.intro⟩, step65406⟩, True.intro⟩, step65407⟩, step65408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65409 : Forces 13 101 10 [1,0,6,0,7,4,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step279745 : Forces 13 101 13 [1,9,6,0,7,4,0,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step279746 : Forces 13 101 13 [1,9,6,12,7,4,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step279747 : Forces 13 101 13 [1,9,6,0,7,4,12,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step363506 : Forces 13 101 14 [1,9,6,0,7,4,0,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363507 : Forces 13 101 14 [1,9,6,13,7,4,0,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step411373 : Forces 13 101 15 [1,9,6,0,7,4,13,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411374 : Forces 13 101 15 [1,9,6,14,7,4,13,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step411375 : Forces 13 101 15 [1,9,6,0,7,4,13,12,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363508 : Forces 13 101 14 [1,9,6,0,7,4,13,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step411373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363509 : Forces 13 101 14 [1,9,6,0,7,4,0,12,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279748 : Forces 13 101 13 [1,9,6,0,7,4,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step363506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363507⟩, True.intro⟩, True.intro⟩, step363508⟩, True.intro⟩, True.intro⟩, step363509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279749 : Forces 13 101 13 [1,9,6,0,7,4,0,0,8,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x9a239cc1ce51a2106)] ?_
  decide +kernel

theorem step191732 : Forces 13 101 12 [1,9,6,0,7,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279746⟩, True.intro⟩, True.intro⟩, step279747⟩, step279748⟩, True.intro⟩, step279749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120373 : Forces 13 101 11 [1,9,6,0,7,4,0,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step191732
  decide +kernel

theorem step65410 : Forces 13 101 10 [1,9,6,0,7,4,0,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120373
  decide +kernel

theorem step65411 : Forces 13 101 10 [1,0,6,9,7,4,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step120374 : Forces 13 101 11 [1,0,6,0,7,4,9,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120375 : Forces 13 101 11 [1,10,6,0,7,4,9,0,8,0,2,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step120376 : Forces 13 101 11 [1,0,6,10,7,4,9,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120377 : Forces 13 101 11 [1,0,6,0,7,4,9,10,8,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120378 : Forces 13 101 11 [1,0,6,0,7,4,9,0,8,10,2,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step65412 : Forces 13 101 10 [1,0,6,0,7,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step120374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120375⟩, True.intro⟩, step120376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120377⟩, True.intro⟩, step120378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120379 : Forces 13 101 11 [1,0,6,0,7,4,0,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step120380 : Forces 13 101 11 [1,10,6,0,7,4,0,9,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step120381 : Forces 13 101 11 [1,0,6,10,7,4,0,9,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step120382 : Forces 13 101 11 [1,0,6,0,7,4,10,9,8,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120383 : Forces 13 101 11 [1,0,6,0,7,4,0,9,8,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x10738910830e1882),(1,p 0x39ce)] ?_
  decide +kernel

theorem step65413 : Forces 13 101 10 [1,0,6,0,7,4,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step120379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120380⟩, True.intro⟩, step120381⟩, True.intro⟩, True.intro⟩, step120382⟩, True.intro⟩, True.intro⟩, step120383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65414 : Forces 13 101 10 [1,0,6,0,7,4,0,0,8,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30888 : Forces 13 101 9 [1,0,6,0,7,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65410⟩, True.intro⟩, step65411⟩, True.intro⟩, True.intro⟩, step65412⟩, step65413⟩, True.intro⟩, step65414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30889 : Forces 13 101 9 [1,0,6,0,7,4,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(102,p 0x1965320e60e728d1883162882),(1735,p 0x194d120e60e728d14830e1882),(306,p 0x9a239ce10840e1882),(102,p 0x4d11ce70e1882),(306,p 0x111ce70a1082),(1531,p 0x4210)] ?_
  decide +kernel

theorem step14107 : Forces 13 101 8 [1,0,6,0,7,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30884⟩, True.intro⟩, step30885⟩, True.intro⟩, True.intro⟩, step30886⟩, step30887⟩, step30888⟩, step30889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30890 : Forces 13 101 9 [1,0,6,0,0,4,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step120384 : Forces 13 101 11 [1,8,6,0,0,4,7,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step120385 : Forces 13 101 11 [1,8,6,10,0,4,7,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x6594c941c420c3c62902946),(667,p 0x329a6420e21061a2948),(667,p 0x264210)] ?_
  decide +kernel

theorem step120386 : Forces 13 101 11 [1,8,6,0,10,4,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step120387 : Forces 13 101 11 [1,8,6,0,0,4,7,10,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a46922106)] ?_
  decide +kernel

theorem step279750 : Forces 13 101 13 [1,8,6,0,0,4,7,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step363510 : Forces 13 101 14 [1,8,6,12,0,4,7,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363511 : Forces 13 101 14 [1,8,6,12,13,4,7,0,10,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step445663 : Forces 13 101 17 [1,8,6,12,0,4,7,13,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step445664 : Forces 13 101 17 [1,8,6,12,16,4,7,13,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step445665 : Forces 13 101 17 [1,8,6,12,0,4,7,13,10,16,2,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step435510 : Forces 13 101 16 [1,8,6,12,0,4,7,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step445663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411376 : Forces 13 101 15 [1,8,6,12,0,4,7,13,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435510
  decide +kernel

theorem step363512 : Forces 13 101 14 [1,8,6,12,0,4,7,13,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step411376
  decide +kernel

theorem step363513 : Forces 13 101 14 [1,8,6,12,0,4,7,0,10,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step279751 : Forces 13 101 13 [1,8,6,12,0,4,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step363510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363511⟩, True.intro⟩, True.intro⟩, step363512⟩, True.intro⟩, step363513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279752 : Forces 13 101 13 [1,8,6,0,12,4,7,0,10,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step363514 : Forces 13 101 14 [1,8,6,0,0,4,7,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363515 : Forces 13 101 14 [1,8,6,13,0,4,7,12,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step363516 : Forces 13 101 14 [1,8,6,0,13,4,7,12,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x314a122106),(3334,p 0x2108)] ?_
  decide +kernel

theorem step363517 : Forces 13 101 14 [1,8,6,0,0,4,7,12,10,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step279753 : Forces 13 101 13 [1,8,6,0,0,4,7,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step363514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363515⟩, step363516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279754 : Forces 13 101 13 [1,8,6,0,0,4,7,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191733 : Forces 13 101 12 [1,8,6,0,0,4,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279751⟩, step279752⟩, True.intro⟩, True.intro⟩, step279753⟩, True.intro⟩, step279754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120388 : Forces 13 101 11 [1,8,6,0,0,4,7,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step191733
  decide +kernel

theorem step120389 : Forces 13 101 11 [1,8,6,0,0,4,7,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65415 : Forces 13 101 10 [1,8,6,0,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120385⟩, step120386⟩, True.intro⟩, True.intro⟩, step120387⟩, step120388⟩, step120389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30891 : Forces 13 101 9 [1,8,6,0,0,4,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65415
  decide +kernel

theorem step65416 : Forces 13 101 10 [1,0,6,8,0,4,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step65417 : Forces 13 101 10 [1,9,6,8,0,4,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step65418 : Forces 13 101 10 [1,0,6,8,9,4,7,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step120390 : Forces 13 101 11 [1,0,6,8,0,4,7,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step120391 : Forces 13 101 11 [1,10,6,8,0,4,7,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step120392 : Forces 13 101 11 [1,0,6,8,10,4,7,9,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step120393 : Forces 13 101 11 [1,0,6,8,0,4,7,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step120394 : Forces 13 101 11 [1,0,6,8,0,4,7,9,0,10,2,3] [] Required := by
  refine priced 10005 [(556,p 0x64c4a0624e25262241481ca3162882),(2777,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step65419 : Forces 13 101 10 [1,0,6,8,0,4,7,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120391⟩, True.intro⟩, True.intro⟩, step120392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120393⟩, step120394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65420 : Forces 13 101 10 [1,0,6,8,0,4,7,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65421 : Forces 13 101 10 [1,0,6,8,0,4,7,0,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step30892 : Forces 13 101 9 [1,0,6,8,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65417⟩, True.intro⟩, True.intro⟩, step65418⟩, True.intro⟩, True.intro⟩, step65419⟩, step65420⟩, step65421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65422 : Forces 13 101 10 [1,0,6,0,8,4,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65423 : Forces 13 101 10 [1,9,6,0,8,4,7,0,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c84202108),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step65424 : Forces 13 101 10 [1,0,6,9,8,4,7,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65425 : Forces 13 101 10 [1,0,6,0,8,4,7,9,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step120395 : Forces 13 101 11 [1,0,6,0,8,4,7,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120396 : Forces 13 101 11 [1,10,6,0,8,4,7,0,9,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step120397 : Forces 13 101 11 [1,0,6,10,8,4,7,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120398 : Forces 13 101 11 [1,0,6,0,8,4,7,10,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step120399 : Forces 13 101 11 [1,0,6,0,8,4,7,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65426 : Forces 13 101 10 [1,0,6,0,8,4,7,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120396⟩, True.intro⟩, step120397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120398⟩, True.intro⟩, step120399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65427 : Forces 13 101 10 [1,0,6,0,8,4,7,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step30893 : Forces 13 101 9 [1,0,6,0,8,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65423⟩, True.intro⟩, step65424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65425⟩, step65426⟩, step65427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65428 : Forces 13 101 10 [1,0,6,0,0,4,7,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step65429 : Forces 13 101 10 [1,9,6,0,0,4,7,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step65430 : Forces 13 101 10 [1,0,6,9,0,4,7,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step65431 : Forces 13 101 10 [1,0,6,0,9,4,7,8,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65432 : Forces 13 101 10 [1,0,6,0,0,4,7,8,9,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x19314918a40c51c628c4d120831a3082),(588,p 0x3262923cd1083122082),(294,p 0x62943c910830e1882),(589,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step65433 : Forces 13 101 10 [1,0,6,0,0,4,7,8,0,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step30894 : Forces 13 101 9 [1,0,6,0,0,4,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65429⟩, True.intro⟩, step65430⟩, step65431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65432⟩, step65433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65434 : Forces 13 101 10 [1,0,6,0,0,4,7,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step279755 : Forces 13 101 13 [1,9,6,0,0,4,7,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step279756 : Forces 13 101 13 [1,9,6,12,0,4,7,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step279757 : Forces 13 101 13 [1,9,6,0,12,4,7,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step363518 : Forces 13 101 14 [1,9,6,0,0,4,7,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363519 : Forces 13 101 14 [1,9,6,13,0,4,7,12,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step411377 : Forces 13 101 15 [1,9,6,0,13,4,7,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411378 : Forces 13 101 15 [1,9,6,14,13,4,7,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step411379 : Forces 13 101 15 [1,9,6,0,13,4,7,12,8,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363520 : Forces 13 101 14 [1,9,6,0,13,4,7,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step411377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363521 : Forces 13 101 14 [1,9,6,0,0,4,7,12,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279758 : Forces 13 101 13 [1,9,6,0,0,4,7,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step363518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363519⟩, step363520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279759 : Forces 13 101 13 [1,9,6,0,0,4,7,0,8,12,2,3] [] Required := by
  refine priced 5 [(1,p 0x99083884187922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step191734 : Forces 13 101 12 [1,9,6,0,0,4,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step279755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279756⟩, step279757⟩, True.intro⟩, True.intro⟩, step279758⟩, True.intro⟩, step279759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120400 : Forces 13 101 11 [1,9,6,0,0,4,7,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step191734
  decide +kernel

theorem step65435 : Forces 13 101 10 [1,9,6,0,0,4,7,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120400
  decide +kernel

theorem step65436 : Forces 13 101 10 [1,0,6,9,0,4,7,0,8,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step120401 : Forces 13 101 11 [1,0,6,0,9,4,7,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120402 : Forces 13 101 11 [1,10,6,0,9,4,7,0,8,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step120403 : Forces 13 101 11 [1,0,6,10,9,4,7,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120404 : Forces 13 101 11 [1,0,6,0,9,4,7,10,8,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120405 : Forces 13 101 11 [1,0,6,0,9,4,7,0,8,10,2,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step65437 : Forces 13 101 10 [1,0,6,0,9,4,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step120401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120402⟩, True.intro⟩, step120403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120404⟩, True.intro⟩, step120405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120406 : Forces 13 101 11 [1,0,6,0,0,4,7,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step120407 : Forces 13 101 11 [1,10,6,0,0,4,7,9,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step120408 : Forces 13 101 11 [1,0,6,10,0,4,7,9,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step120409 : Forces 13 101 11 [1,0,6,0,10,4,7,9,8,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120410 : Forces 13 101 11 [1,0,6,0,0,4,7,9,8,10,2,3] [] Required := by
  refine collision 5 8 8 11 20 ?_
  decide +kernel

theorem step65438 : Forces 13 101 10 [1,0,6,0,0,4,7,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step120406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120407⟩, True.intro⟩, step120408⟩, step120409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65439 : Forces 13 101 10 [1,0,6,0,0,4,7,0,8,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step30895 : Forces 13 101 9 [1,0,6,0,0,4,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65435⟩, True.intro⟩, step65436⟩, step65437⟩, True.intro⟩, True.intro⟩, step65438⟩, True.intro⟩, step65439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65440 : Forces 13 101 10 [1,0,6,0,0,4,7,0,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step65441 : Forces 13 101 10 [1,9,6,0,0,4,7,0,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step65442 : Forces 13 101 10 [1,0,6,9,0,4,7,0,0,8,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step65443 : Forces 13 101 10 [1,0,6,0,9,4,7,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step65444 : Forces 13 101 10 [1,0,6,0,0,4,7,9,0,8,2,3] [] Required := by
  refine priced 10000 [(714,p 0xc98940b49c4a4c44f1c83122082),(1429,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step65445 : Forces 13 101 10 [1,0,6,0,0,4,7,0,9,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step30896 : Forces 13 101 9 [1,0,6,0,0,4,7,0,0,8,2,3] [] Required := by
  refine splitGap ?_ step65440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65441⟩, True.intro⟩, step65442⟩, step65443⟩, True.intro⟩, True.intro⟩, step65444⟩, step65445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14108 : Forces 13 101 8 [1,0,6,0,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30891⟩, True.intro⟩, step30892⟩, step30893⟩, True.intro⟩, True.intro⟩, step30894⟩, step30895⟩, step30896⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
