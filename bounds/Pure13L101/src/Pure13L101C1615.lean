import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42549 : Forces 13 101 9 [1,0,6,0,7,4,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step150430 : Forces 13 101 11 [1,8,6,0,7,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step150431 : Forces 13 101 11 [1,8,6,10,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step150432 : Forces 13 101 11 [1,8,6,0,7,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step323572 : Forces 13 101 13 [1,8,6,0,7,4,0,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step323573 : Forces 13 101 13 [1,8,6,12,7,4,0,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step323574 : Forces 13 101 13 [1,8,6,0,7,4,12,10,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step390640 : Forces 13 101 14 [1,8,6,0,7,4,0,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390641 : Forces 13 101 14 [1,8,6,13,7,4,0,10,12,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448630 : Forces 13 101 17 [1,8,6,0,7,4,13,10,12,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448631 : Forces 13 101 17 [1,8,6,16,7,4,13,10,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step450841 : Forces 13 101 19 [1,8,6,0,7,4,13,10,12,16,3,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450842 : Forces 13 101 19 [1,8,6,18,7,4,13,10,12,16,3,2] [] Required := by
  refine collision 0 4 8 12 33 ?_
  decide +kernel

theorem step450374 : Forces 13 101 18 [1,8,6,0,7,4,13,10,12,16,3,2] [] Required := by
  refine splitGap ?_ step450841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448632 : Forces 13 101 17 [1,8,6,0,7,4,13,10,12,16,3,2] [] Required := by
  refine advance 5 7 ?_ step450374
  decide +kernel

theorem step442267 : Forces 13 101 16 [1,8,6,0,7,4,13,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step448630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426261 : Forces 13 101 15 [1,8,6,0,7,4,13,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442267
  decide +kernel

theorem step390642 : Forces 13 101 14 [1,8,6,0,7,4,13,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step426261
  decide +kernel

theorem step390643 : Forces 13 101 14 [1,8,6,0,7,4,0,10,12,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step323575 : Forces 13 101 13 [1,8,6,0,7,4,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step390640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390641⟩, True.intro⟩, True.intro⟩, step390642⟩, True.intro⟩, True.intro⟩, step390643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323576 : Forces 13 101 13 [1,8,6,0,7,4,0,10,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229713 : Forces 13 101 12 [1,8,6,0,7,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step323572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323573⟩, True.intro⟩, True.intro⟩, step323574⟩, True.intro⟩, step323575⟩, step323576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150433 : Forces 13 101 11 [1,8,6,0,7,4,0,10,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229713
  decide +kernel

theorem step323577 : Forces 13 101 13 [1,8,6,0,7,4,0,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step323578 : Forces 13 101 13 [1,8,6,12,7,4,0,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323579 : Forces 13 101 13 [1,8,6,0,7,4,12,0,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step390644 : Forces 13 101 14 [1,8,6,0,7,4,0,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390645 : Forces 13 101 14 [1,8,6,13,7,4,0,12,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448633 : Forces 13 101 17 [1,8,6,0,7,4,13,12,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448634 : Forces 13 101 17 [1,8,6,16,7,4,13,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step448635 : Forces 13 101 17 [1,8,6,0,7,4,13,12,10,16,3,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step442268 : Forces 13 101 16 [1,8,6,0,7,4,13,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step448633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426262 : Forces 13 101 15 [1,8,6,0,7,4,13,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442268
  decide +kernel

theorem step390646 : Forces 13 101 14 [1,8,6,0,7,4,13,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step426262
  decide +kernel

theorem step390647 : Forces 13 101 14 [1,8,6,0,7,4,0,12,10,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step323580 : Forces 13 101 13 [1,8,6,0,7,4,0,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step390644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390645⟩, True.intro⟩, True.intro⟩, step390646⟩, True.intro⟩, True.intro⟩, step390647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323581 : Forces 13 101 13 [1,8,6,0,7,4,0,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229714 : Forces 13 101 12 [1,8,6,0,7,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step323577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323578⟩, True.intro⟩, True.intro⟩, step323579⟩, step323580⟩, True.intro⟩, step323581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150434 : Forces 13 101 11 [1,8,6,0,7,4,0,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229714
  decide +kernel

theorem step150435 : Forces 13 101 11 [1,8,6,0,7,4,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88093 : Forces 13 101 10 [1,8,6,0,7,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150431⟩, True.intro⟩, True.intro⟩, step150432⟩, step150433⟩, step150434⟩, step150435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42550 : Forces 13 101 9 [1,8,6,0,7,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88093
  decide +kernel

theorem step42551 : Forces 13 101 9 [1,0,6,8,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step88094 : Forces 13 101 10 [1,0,6,0,7,4,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step88095 : Forces 13 101 10 [1,9,6,0,7,4,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c84202108),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step88096 : Forces 13 101 10 [1,0,6,9,7,4,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step88097 : Forces 13 101 10 [1,0,6,0,7,4,8,9,0,0,3,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0624e2d2612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step150436 : Forces 13 101 11 [1,0,6,0,7,4,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150437 : Forces 13 101 11 [1,10,6,0,7,4,8,0,9,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step150438 : Forces 13 101 11 [1,0,6,10,7,4,8,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150439 : Forces 13 101 11 [1,0,6,0,7,4,8,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step150440 : Forces 13 101 11 [1,0,6,0,7,4,8,0,9,10,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step88098 : Forces 13 101 10 [1,0,6,0,7,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step150436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150437⟩, True.intro⟩, step150438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150439⟩, True.intro⟩, step150440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88099 : Forces 13 101 10 [1,0,6,0,7,4,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42552 : Forces 13 101 9 [1,0,6,0,7,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88095⟩, True.intro⟩, step88096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88097⟩, step88098⟩, step88099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88100 : Forces 13 101 10 [1,0,6,0,7,4,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step323582 : Forces 13 101 13 [1,9,6,0,7,4,0,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step323583 : Forces 13 101 13 [1,9,6,12,7,4,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step323584 : Forces 13 101 13 [1,9,6,0,7,4,12,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step390648 : Forces 13 101 14 [1,9,6,0,7,4,0,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390649 : Forces 13 101 14 [1,9,6,13,7,4,0,8,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step426263 : Forces 13 101 15 [1,9,6,0,7,4,13,8,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426264 : Forces 13 101 15 [1,9,6,14,7,4,13,8,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step426265 : Forces 13 101 15 [1,9,6,0,7,4,13,8,12,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step390650 : Forces 13 101 14 [1,9,6,0,7,4,13,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step426263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390651 : Forces 13 101 14 [1,9,6,0,7,4,0,8,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323585 : Forces 13 101 13 [1,9,6,0,7,4,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step390648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390649⟩, True.intro⟩, True.intro⟩, step390650⟩, True.intro⟩, True.intro⟩, step390651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323586 : Forces 13 101 13 [1,9,6,0,7,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229715 : Forces 13 101 12 [1,9,6,0,7,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323583⟩, True.intro⟩, True.intro⟩, step323584⟩, True.intro⟩, step323585⟩, step323586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150441 : Forces 13 101 11 [1,9,6,0,7,4,0,8,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229715
  decide +kernel

theorem step88101 : Forces 13 101 10 [1,9,6,0,7,4,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150441
  decide +kernel

theorem step88102 : Forces 13 101 10 [1,0,6,9,7,4,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88103 : Forces 13 101 10 [1,0,6,0,7,4,9,8,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step150442 : Forces 13 101 11 [1,0,6,0,7,4,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step150443 : Forces 13 101 11 [1,10,6,0,7,4,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step150444 : Forces 13 101 11 [1,0,6,10,7,4,0,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step150445 : Forces 13 101 11 [1,0,6,0,7,4,10,8,9,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150446 : Forces 13 101 11 [1,0,6,0,7,4,0,8,9,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step88104 : Forces 13 101 10 [1,0,6,0,7,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step150442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150443⟩, True.intro⟩, step150444⟩, True.intro⟩, True.intro⟩, step150445⟩, True.intro⟩, True.intro⟩, step150446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150447 : Forces 13 101 11 [1,0,6,0,7,4,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step150448 : Forces 13 101 11 [1,10,6,0,7,4,0,8,0,9,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step150449 : Forces 13 101 11 [1,0,6,10,7,4,0,8,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step150450 : Forces 13 101 11 [1,0,6,0,7,4,10,8,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step150451 : Forces 13 101 11 [1,0,6,0,7,4,0,8,10,9,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step88105 : Forces 13 101 10 [1,0,6,0,7,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step150447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150448⟩, True.intro⟩, step150449⟩, True.intro⟩, True.intro⟩, step150450⟩, True.intro⟩, step150451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42553 : Forces 13 101 9 [1,0,6,0,7,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88101⟩, True.intro⟩, step88102⟩, True.intro⟩, True.intro⟩, step88103⟩, True.intro⟩, step88104⟩, step88105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88106 : Forces 13 101 10 [1,0,6,0,7,4,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step323587 : Forces 13 101 13 [1,9,6,0,7,4,0,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step323588 : Forces 13 101 13 [1,9,6,12,7,4,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323589 : Forces 13 101 13 [1,9,6,0,7,4,12,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step390652 : Forces 13 101 14 [1,9,6,0,7,4,0,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390653 : Forces 13 101 14 [1,9,6,13,7,4,0,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step426266 : Forces 13 101 15 [1,9,6,0,7,4,13,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426267 : Forces 13 101 15 [1,9,6,14,7,4,13,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step426268 : Forces 13 101 15 [1,9,6,0,7,4,13,12,8,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step390654 : Forces 13 101 14 [1,9,6,0,7,4,13,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step426266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390655 : Forces 13 101 14 [1,9,6,0,7,4,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323590 : Forces 13 101 13 [1,9,6,0,7,4,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step390652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390653⟩, True.intro⟩, True.intro⟩, step390654⟩, True.intro⟩, True.intro⟩, step390655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323591 : Forces 13 101 13 [1,9,6,0,7,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229716 : Forces 13 101 12 [1,9,6,0,7,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323588⟩, True.intro⟩, True.intro⟩, step323589⟩, step323590⟩, True.intro⟩, step323591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150452 : Forces 13 101 11 [1,9,6,0,7,4,0,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229716
  decide +kernel

theorem step88107 : Forces 13 101 10 [1,9,6,0,7,4,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150452
  decide +kernel

theorem step88108 : Forces 13 101 10 [1,0,6,9,7,4,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step150453 : Forces 13 101 11 [1,0,6,0,7,4,9,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150454 : Forces 13 101 11 [1,10,6,0,7,4,9,0,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step150455 : Forces 13 101 11 [1,0,6,10,7,4,9,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150456 : Forces 13 101 11 [1,0,6,0,7,4,9,10,8,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150457 : Forces 13 101 11 [1,0,6,0,7,4,9,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88109 : Forces 13 101 10 [1,0,6,0,7,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step150453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150454⟩, True.intro⟩, step150455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150456⟩, True.intro⟩, step150457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150458 : Forces 13 101 11 [1,0,6,0,7,4,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step150459 : Forces 13 101 11 [1,10,6,0,7,4,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step150460 : Forces 13 101 11 [1,0,6,10,7,4,0,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step150461 : Forces 13 101 11 [1,0,6,0,7,4,10,9,8,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150462 : Forces 13 101 11 [1,0,6,0,7,4,0,9,8,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step88110 : Forces 13 101 10 [1,0,6,0,7,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step150458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150459⟩, True.intro⟩, step150460⟩, True.intro⟩, True.intro⟩, step150461⟩, True.intro⟩, True.intro⟩, step150462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88111 : Forces 13 101 10 [1,0,6,0,7,4,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step42554 : Forces 13 101 9 [1,0,6,0,7,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88107⟩, True.intro⟩, step88108⟩, True.intro⟩, True.intro⟩, step88109⟩, step88110⟩, True.intro⟩, step88111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42555 : Forces 13 101 9 [1,0,6,0,7,4,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step19191 : Forces 13 101 8 [1,0,6,0,7,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42550⟩, True.intro⟩, step42551⟩, True.intro⟩, True.intro⟩, step42552⟩, step42553⟩, step42554⟩, step42555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42556 : Forces 13 101 9 [1,0,6,0,0,4,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step150463 : Forces 13 101 11 [1,8,6,0,0,4,7,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step150464 : Forces 13 101 11 [1,8,6,10,0,4,7,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x154c8420294a)] ?_
  decide +kernel

theorem step150465 : Forces 13 101 11 [1,8,6,0,10,4,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step150466 : Forces 13 101 11 [1,8,6,0,0,4,7,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a45922106),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step323592 : Forces 13 101 13 [1,8,6,0,0,4,7,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step390656 : Forces 13 101 14 [1,8,6,12,0,4,7,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390657 : Forces 13 101 14 [1,8,6,12,13,4,7,0,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step448636 : Forces 13 101 17 [1,8,6,12,0,4,7,13,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step448637 : Forces 13 101 17 [1,8,6,12,16,4,7,13,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step448638 : Forces 13 101 17 [1,8,6,12,0,4,7,13,10,16,3,2] [] Required := by
  refine collision 1 4 8 10 26 ?_
  decide +kernel

theorem step442269 : Forces 13 101 16 [1,8,6,12,0,4,7,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step448636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426269 : Forces 13 101 15 [1,8,6,12,0,4,7,13,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442269
  decide +kernel

theorem step390658 : Forces 13 101 14 [1,8,6,12,0,4,7,13,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step426269
  decide +kernel

theorem step390659 : Forces 13 101 14 [1,8,6,12,0,4,7,0,10,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step323593 : Forces 13 101 13 [1,8,6,12,0,4,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step390656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390657⟩, True.intro⟩, True.intro⟩, step390658⟩, True.intro⟩, step390659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323594 : Forces 13 101 13 [1,8,6,0,12,4,7,0,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step390660 : Forces 13 101 14 [1,8,6,0,0,4,7,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step390661 : Forces 13 101 14 [1,8,6,13,0,4,7,12,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step448639 : Forces 13 101 17 [1,8,6,0,13,4,7,12,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448640 : Forces 13 101 17 [1,8,6,16,13,4,7,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step448641 : Forces 13 101 17 [1,8,6,0,13,4,7,12,10,16,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step442270 : Forces 13 101 16 [1,8,6,0,13,4,7,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step448639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426270 : Forces 13 101 15 [1,8,6,0,13,4,7,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442270
  decide +kernel

theorem step390662 : Forces 13 101 14 [1,8,6,0,13,4,7,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step426270
  decide +kernel

theorem step390663 : Forces 13 101 14 [1,8,6,0,0,4,7,12,10,13,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step323595 : Forces 13 101 13 [1,8,6,0,0,4,7,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step390660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390661⟩, step390662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323596 : Forces 13 101 13 [1,8,6,0,0,4,7,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229717 : Forces 13 101 12 [1,8,6,0,0,4,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step323592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323593⟩, step323594⟩, True.intro⟩, True.intro⟩, step323595⟩, True.intro⟩, step323596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150467 : Forces 13 101 11 [1,8,6,0,0,4,7,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229717
  decide +kernel

theorem step150468 : Forces 13 101 11 [1,8,6,0,0,4,7,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88112 : Forces 13 101 10 [1,8,6,0,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150464⟩, step150465⟩, True.intro⟩, True.intro⟩, step150466⟩, step150467⟩, step150468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42557 : Forces 13 101 9 [1,8,6,0,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88112
  decide +kernel

theorem step88113 : Forces 13 101 10 [1,0,6,8,0,4,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step88114 : Forces 13 101 10 [1,9,6,8,0,4,7,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6594c941c420c3c62902946),(1,p 0x329a6420e21061a2948),(1,p 0x4a52)] ?_
  decide +kernel

theorem step88115 : Forces 13 101 10 [1,0,6,8,9,4,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step150469 : Forces 13 101 11 [1,0,6,8,0,4,7,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step150470 : Forces 13 101 11 [1,10,6,8,0,4,7,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step150471 : Forces 13 101 11 [1,0,6,8,10,4,7,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step150472 : Forces 13 101 11 [1,0,6,8,0,4,7,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step323597 : Forces 13 101 13 [1,0,6,8,0,4,7,9,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step323598 : Forces 13 101 13 [1,12,6,8,0,4,7,9,0,10,3,2] [] Required := by
  refine collision 0 2 9 11 13 ?_
  decide +kernel

theorem step323599 : Forces 13 101 13 [1,0,6,8,12,4,7,9,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step323600 : Forces 13 101 13 [1,0,6,8,0,4,7,9,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step229718 : Forces 13 101 12 [1,0,6,8,0,4,7,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step323597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step323598⟩, True.intro⟩, True.intro⟩, step323599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150473 : Forces 13 101 11 [1,0,6,8,0,4,7,9,0,10,3,2] [] Required := by
  refine advance 5 7 ?_ step229718
  decide +kernel

theorem step88116 : Forces 13 101 10 [1,0,6,8,0,4,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150470⟩, True.intro⟩, True.intro⟩, step150471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150472⟩, step150473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88117 : Forces 13 101 10 [1,0,6,8,0,4,7,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step88118 : Forces 13 101 10 [1,0,6,8,0,4,7,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42558 : Forces 13 101 9 [1,0,6,8,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88114⟩, True.intro⟩, True.intro⟩, step88115⟩, True.intro⟩, True.intro⟩, step88116⟩, step88117⟩, step88118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88119 : Forces 13 101 10 [1,0,6,0,8,4,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step88120 : Forces 13 101 10 [1,9,6,0,8,4,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c84202108),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step88121 : Forces 13 101 10 [1,0,6,9,8,4,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step88122 : Forces 13 101 10 [1,0,6,0,8,4,7,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step150474 : Forces 13 101 11 [1,0,6,0,8,4,7,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150475 : Forces 13 101 11 [1,10,6,0,8,4,7,0,9,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step150476 : Forces 13 101 11 [1,0,6,10,8,4,7,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150477 : Forces 13 101 11 [1,0,6,0,8,4,7,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step150478 : Forces 13 101 11 [1,0,6,0,8,4,7,0,9,10,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step88123 : Forces 13 101 10 [1,0,6,0,8,4,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step150474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150475⟩, True.intro⟩, step150476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150477⟩, True.intro⟩, step150478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88124 : Forces 13 101 10 [1,0,6,0,8,4,7,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42559 : Forces 13 101 9 [1,0,6,0,8,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88120⟩, True.intro⟩, step88121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88122⟩, step88123⟩, step88124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88125 : Forces 13 101 10 [1,0,6,0,0,4,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step88126 : Forces 13 101 10 [1,9,6,0,0,4,7,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step88127 : Forces 13 101 10 [1,0,6,9,0,4,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step88128 : Forces 13 101 10 [1,0,6,0,9,4,7,8,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step150479 : Forces 13 101 11 [1,0,6,0,0,4,7,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150480 : Forces 13 101 11 [1,10,6,0,0,4,7,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step323601 : Forces 13 101 13 [1,0,6,10,0,4,7,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step323602 : Forces 13 101 13 [1,12,6,10,0,4,7,8,9,0,3,2] [] Required := by
  refine collision 1 4 5 9 28 ?_
  decide +kernel

theorem step323603 : Forces 13 101 13 [1,0,6,10,12,4,7,8,9,0,3,2] [] Required := by
  refine collision 2 5 5 9 28 ?_
  decide +kernel

theorem step323604 : Forces 13 101 13 [1,0,6,10,0,4,7,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229719 : Forces 13 101 12 [1,0,6,10,0,4,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step323601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step323602⟩, True.intro⟩, True.intro⟩, step323603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150481 : Forces 13 101 11 [1,0,6,10,0,4,7,8,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229719
  decide +kernel

theorem step150482 : Forces 13 101 11 [1,0,6,0,10,4,7,8,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150483 : Forces 13 101 11 [1,0,6,0,0,4,7,8,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step88129 : Forces 13 101 10 [1,0,6,0,0,4,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step150479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150480⟩, True.intro⟩, step150481⟩, step150482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88130 : Forces 13 101 10 [1,0,6,0,0,4,7,8,0,9,3,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940a49c4a4c44f1883122082),(432,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step42560 : Forces 13 101 9 [1,0,6,0,0,4,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88126⟩, True.intro⟩, step88127⟩, step88128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88129⟩, step88130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88131 : Forces 13 101 10 [1,0,6,0,0,4,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step323605 : Forces 13 101 13 [1,9,6,0,0,4,7,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step390664 : Forces 13 101 14 [1,9,6,12,0,4,7,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390665 : Forces 13 101 14 [1,9,6,12,13,4,7,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step390666 : Forces 13 101 14 [1,9,6,12,0,4,7,13,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step390667 : Forces 13 101 14 [1,9,6,12,0,4,7,0,8,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step323606 : Forces 13 101 13 [1,9,6,12,0,4,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step390664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390665⟩, True.intro⟩, True.intro⟩, step390666⟩, True.intro⟩, step390667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323607 : Forces 13 101 13 [1,9,6,0,12,4,7,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step390668 : Forces 13 101 14 [1,9,6,0,0,4,7,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step390669 : Forces 13 101 14 [1,9,6,13,0,4,7,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step426271 : Forces 13 101 15 [1,9,6,0,13,4,7,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426272 : Forces 13 101 15 [1,9,6,14,13,4,7,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step426273 : Forces 13 101 15 [1,9,6,0,13,4,7,12,8,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390670 : Forces 13 101 14 [1,9,6,0,13,4,7,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step426271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390671 : Forces 13 101 14 [1,9,6,0,0,4,7,12,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323608 : Forces 13 101 13 [1,9,6,0,0,4,7,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step390668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390669⟩, step390670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323609 : Forces 13 101 13 [1,9,6,0,0,4,7,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229720 : Forces 13 101 12 [1,9,6,0,0,4,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323606⟩, step323607⟩, True.intro⟩, True.intro⟩, step323608⟩, True.intro⟩, step323609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150484 : Forces 13 101 11 [1,9,6,0,0,4,7,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229720
  decide +kernel

theorem step88132 : Forces 13 101 10 [1,9,6,0,0,4,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150484
  decide +kernel

theorem step88133 : Forces 13 101 10 [1,0,6,9,0,4,7,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step150485 : Forces 13 101 11 [1,0,6,0,9,4,7,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150486 : Forces 13 101 11 [1,10,6,0,9,4,7,0,8,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step150487 : Forces 13 101 11 [1,0,6,10,9,4,7,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150488 : Forces 13 101 11 [1,0,6,0,9,4,7,10,8,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150489 : Forces 13 101 11 [1,0,6,0,9,4,7,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88134 : Forces 13 101 10 [1,0,6,0,9,4,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step150485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150486⟩, True.intro⟩, step150487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150488⟩, True.intro⟩, step150489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150490 : Forces 13 101 11 [1,0,6,0,0,4,7,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150491 : Forces 13 101 11 [1,10,6,0,0,4,7,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step150492 : Forces 13 101 11 [1,0,6,10,0,4,7,9,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step150493 : Forces 13 101 11 [1,0,6,0,10,4,7,9,8,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150494 : Forces 13 101 11 [1,0,6,0,0,4,7,9,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step88135 : Forces 13 101 10 [1,0,6,0,0,4,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step150490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150491⟩, True.intro⟩, step150492⟩, step150493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88136 : Forces 13 101 10 [1,0,6,0,0,4,7,0,8,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42561 : Forces 13 101 9 [1,0,6,0,0,4,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88132⟩, True.intro⟩, step88133⟩, step88134⟩, True.intro⟩, True.intro⟩, step88135⟩, True.intro⟩, step88136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42562 : Forces 13 101 9 [1,0,6,0,0,4,7,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step19192 : Forces 13 101 8 [1,0,6,0,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42557⟩, True.intro⟩, step42558⟩, step42559⟩, True.intro⟩, True.intro⟩, step42560⟩, step42561⟩, step42562⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
