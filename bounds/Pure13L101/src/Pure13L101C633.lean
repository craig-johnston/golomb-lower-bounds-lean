import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30343 : Forces 13 101 9 [1,0,4,0,7,6,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step30344 : Forces 13 101 9 [1,8,4,0,7,6,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step30345 : Forces 13 101 9 [1,0,4,8,7,6,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step64228 : Forces 13 101 10 [1,0,4,0,7,6,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step64229 : Forces 13 101 10 [1,9,4,0,7,6,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step64230 : Forces 13 101 10 [1,0,4,9,7,6,8,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step118441 : Forces 13 101 11 [1,0,4,0,7,6,8,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118442 : Forces 13 101 11 [1,10,4,0,7,6,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118443 : Forces 13 101 11 [1,0,4,10,7,6,8,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188685 : Forces 13 101 12 [1,0,4,0,7,6,8,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450575 : Forces 13 101 19 [1,11,4,0,7,6,8,9,10,0,2,3] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450576 : Forces 13 101 19 [1,11,4,18,7,6,8,9,10,0,2,3] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step450577 : Forces 13 101 19 [1,11,4,0,7,6,8,9,10,18,2,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step449491 : Forces 13 101 18 [1,11,4,0,7,6,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step450575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445477 : Forces 13 101 17 [1,11,4,0,7,6,8,9,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step449491
  decide +kernel

theorem step434897 : Forces 13 101 16 [1,11,4,0,7,6,8,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step445477
  decide +kernel

theorem step410244 : Forces 13 101 15 [1,11,4,0,7,6,8,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step434897
  decide +kernel

theorem step361574 : Forces 13 101 14 [1,11,4,0,7,6,8,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step410244
  decide +kernel

theorem step276278 : Forces 13 101 13 [1,11,4,0,7,6,8,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step361574
  decide +kernel

theorem step188686 : Forces 13 101 12 [1,11,4,0,7,6,8,9,10,0,2,3] [] Required := by
  refine advance 0 2 ?_ step276278
  decide +kernel

theorem step188687 : Forces 13 101 12 [1,0,4,11,7,6,8,9,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step188688 : Forces 13 101 12 [1,0,4,0,7,6,8,9,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step118444 : Forces 13 101 11 [1,0,4,0,7,6,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step188685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188686⟩, True.intro⟩, step188687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118445 : Forces 13 101 11 [1,0,4,0,7,6,8,9,0,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step64231 : Forces 13 101 10 [1,0,4,0,7,6,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step118441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118442⟩, True.intro⟩, step118443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118444⟩, step118445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118446 : Forces 13 101 11 [1,0,4,0,7,6,8,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118447 : Forces 13 101 11 [1,10,4,0,7,6,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118448 : Forces 13 101 11 [1,0,4,10,7,6,8,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step188689 : Forces 13 101 12 [1,0,4,0,7,6,8,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step449492 : Forces 13 101 18 [1,11,4,0,7,6,8,10,9,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449493 : Forces 13 101 18 [1,11,4,17,7,6,8,10,9,0,2,3] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step449494 : Forces 13 101 18 [1,11,4,0,7,6,8,10,9,17,2,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step445478 : Forces 13 101 17 [1,11,4,0,7,6,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step449492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434898 : Forces 13 101 16 [1,11,4,0,7,6,8,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step445478
  decide +kernel

theorem step410245 : Forces 13 101 15 [1,11,4,0,7,6,8,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step434898
  decide +kernel

theorem step361575 : Forces 13 101 14 [1,11,4,0,7,6,8,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step410245
  decide +kernel

theorem step276279 : Forces 13 101 13 [1,11,4,0,7,6,8,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step361575
  decide +kernel

theorem step188690 : Forces 13 101 12 [1,11,4,0,7,6,8,10,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step276279
  decide +kernel

theorem step188691 : Forces 13 101 12 [1,0,4,11,7,6,8,10,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step188692 : Forces 13 101 12 [1,0,4,0,7,6,8,10,9,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step118449 : Forces 13 101 11 [1,0,4,0,7,6,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step188689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188690⟩, True.intro⟩, step188691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118450 : Forces 13 101 11 [1,0,4,0,7,6,8,0,9,10,2,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step64232 : Forces 13 101 10 [1,0,4,0,7,6,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step118446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118447⟩, True.intro⟩, step118448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118449⟩, True.intro⟩, step118450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64233 : Forces 13 101 10 [1,0,4,0,7,6,8,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30346 : Forces 13 101 9 [1,0,4,0,7,6,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64229⟩, True.intro⟩, step64230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64231⟩, step64232⟩, step64233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64234 : Forces 13 101 10 [1,0,4,0,7,6,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step64235 : Forces 13 101 10 [1,9,4,0,7,6,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step64236 : Forces 13 101 10 [1,0,4,9,7,6,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step118451 : Forces 13 101 11 [1,0,4,0,7,6,9,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118452 : Forces 13 101 11 [1,10,4,0,7,6,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118453 : Forces 13 101 11 [1,0,4,10,7,6,9,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188693 : Forces 13 101 12 [1,0,4,0,7,6,9,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188694 : Forces 13 101 12 [1,11,4,0,7,6,9,8,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step188695 : Forces 13 101 12 [1,0,4,11,7,6,9,8,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step188696 : Forces 13 101 12 [1,0,4,0,7,6,9,8,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step118454 : Forces 13 101 11 [1,0,4,0,7,6,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step188693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188694⟩, True.intro⟩, step188695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118455 : Forces 13 101 11 [1,0,4,0,7,6,9,8,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64237 : Forces 13 101 10 [1,0,4,0,7,6,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step118451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118452⟩, True.intro⟩, step118453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118454⟩, step118455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118456 : Forces 13 101 11 [1,0,4,0,7,6,0,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step276280 : Forces 13 101 13 [1,10,4,0,7,6,0,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276281 : Forces 13 101 13 [1,10,4,12,7,6,0,8,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445479 : Forces 13 101 17 [1,10,4,0,7,6,12,8,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445480 : Forces 13 101 17 [1,10,4,16,7,6,12,8,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step445481 : Forces 13 101 17 [1,10,4,0,7,6,12,8,9,16,2,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step434899 : Forces 13 101 16 [1,10,4,0,7,6,12,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step445479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410246 : Forces 13 101 15 [1,10,4,0,7,6,12,8,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434899
  decide +kernel

theorem step361576 : Forces 13 101 14 [1,10,4,0,7,6,12,8,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410246
  decide +kernel

theorem step276282 : Forces 13 101 13 [1,10,4,0,7,6,12,8,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step361576
  decide +kernel

theorem step276283 : Forces 13 101 13 [1,10,4,0,7,6,0,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188697 : Forces 13 101 12 [1,10,4,0,7,6,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step276280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276281⟩, True.intro⟩, True.intro⟩, step276282⟩, True.intro⟩, True.intro⟩, step276283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118457 : Forces 13 101 11 [1,10,4,0,7,6,0,8,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188697
  decide +kernel

theorem step118458 : Forces 13 101 11 [1,0,4,10,7,6,0,8,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step188698 : Forces 13 101 12 [1,0,4,0,7,6,10,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188699 : Forces 13 101 12 [1,11,4,0,7,6,10,8,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step188700 : Forces 13 101 12 [1,0,4,11,7,6,10,8,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step188701 : Forces 13 101 12 [1,0,4,0,7,6,10,8,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step118459 : Forces 13 101 11 [1,0,4,0,7,6,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step188698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188699⟩, True.intro⟩, step188700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118460 : Forces 13 101 11 [1,0,4,0,7,6,0,8,9,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step64238 : Forces 13 101 10 [1,0,4,0,7,6,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step118456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118457⟩, True.intro⟩, step118458⟩, True.intro⟩, True.intro⟩, step118459⟩, True.intro⟩, True.intro⟩, step118460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118461 : Forces 13 101 11 [1,0,4,0,7,6,0,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step118462 : Forces 13 101 11 [1,10,4,0,7,6,0,8,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step118463 : Forces 13 101 11 [1,0,4,10,7,6,0,8,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step118464 : Forces 13 101 11 [1,0,4,0,7,6,10,8,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step118465 : Forces 13 101 11 [1,0,4,0,7,6,0,8,10,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step64239 : Forces 13 101 10 [1,0,4,0,7,6,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step118461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118462⟩, True.intro⟩, step118463⟩, True.intro⟩, True.intro⟩, step118464⟩, True.intro⟩, step118465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30347 : Forces 13 101 9 [1,0,4,0,7,6,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64235⟩, True.intro⟩, step64236⟩, True.intro⟩, True.intro⟩, step64237⟩, True.intro⟩, step64238⟩, step64239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64240 : Forces 13 101 10 [1,0,4,0,7,6,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step64241 : Forces 13 101 10 [1,9,4,0,7,6,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step64242 : Forces 13 101 10 [1,0,4,9,7,6,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step118466 : Forces 13 101 11 [1,0,4,0,7,6,9,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118467 : Forces 13 101 11 [1,10,4,0,7,6,9,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118468 : Forces 13 101 11 [1,0,4,10,7,6,9,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step188702 : Forces 13 101 12 [1,0,4,0,7,6,9,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188703 : Forces 13 101 12 [1,11,4,0,7,6,9,10,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step188704 : Forces 13 101 12 [1,0,4,11,7,6,9,10,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step188705 : Forces 13 101 12 [1,0,4,0,7,6,9,10,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step118469 : Forces 13 101 11 [1,0,4,0,7,6,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step188702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188703⟩, True.intro⟩, step188704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118470 : Forces 13 101 11 [1,0,4,0,7,6,9,0,8,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64243 : Forces 13 101 10 [1,0,4,0,7,6,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step118466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118467⟩, True.intro⟩, step118468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118469⟩, True.intro⟩, step118470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118471 : Forces 13 101 11 [1,0,4,0,7,6,0,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step276284 : Forces 13 101 13 [1,10,4,0,7,6,0,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276285 : Forces 13 101 13 [1,10,4,12,7,6,0,9,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445482 : Forces 13 101 17 [1,10,4,0,7,6,12,9,8,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445483 : Forces 13 101 17 [1,10,4,16,7,6,12,9,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step445484 : Forces 13 101 17 [1,10,4,0,7,6,12,9,8,16,2,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step434900 : Forces 13 101 16 [1,10,4,0,7,6,12,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step445482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410247 : Forces 13 101 15 [1,10,4,0,7,6,12,9,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434900
  decide +kernel

theorem step361577 : Forces 13 101 14 [1,10,4,0,7,6,12,9,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410247
  decide +kernel

theorem step276286 : Forces 13 101 13 [1,10,4,0,7,6,12,9,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step361577
  decide +kernel

theorem step276287 : Forces 13 101 13 [1,10,4,0,7,6,0,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188706 : Forces 13 101 12 [1,10,4,0,7,6,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276285⟩, True.intro⟩, True.intro⟩, step276286⟩, True.intro⟩, True.intro⟩, step276287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118472 : Forces 13 101 11 [1,10,4,0,7,6,0,9,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188706
  decide +kernel

theorem step118473 : Forces 13 101 11 [1,0,4,10,7,6,0,9,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step188707 : Forces 13 101 12 [1,0,4,0,7,6,10,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188708 : Forces 13 101 12 [1,11,4,0,7,6,10,9,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step188709 : Forces 13 101 12 [1,0,4,11,7,6,10,9,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step188710 : Forces 13 101 12 [1,0,4,0,7,6,10,9,8,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step118474 : Forces 13 101 11 [1,0,4,0,7,6,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step188707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188708⟩, True.intro⟩, step188709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118475 : Forces 13 101 11 [1,0,4,0,7,6,0,9,8,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step64244 : Forces 13 101 10 [1,0,4,0,7,6,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step118471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118472⟩, True.intro⟩, step118473⟩, True.intro⟩, True.intro⟩, step118474⟩, True.intro⟩, True.intro⟩, step118475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64245 : Forces 13 101 10 [1,0,4,0,7,6,0,0,8,9,2,3] [] Required := by
  refine priced 10002 [(536,p 0x65320e610728d18830e1882),(714,p 0x4d11ce60e728d18830e1882),(536,p 0x9a239cc14840e1882),(714,p 0x99e39cc14840e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step30348 : Forces 13 101 9 [1,0,4,0,7,6,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64241⟩, True.intro⟩, step64242⟩, True.intro⟩, True.intro⟩, step64243⟩, step64244⟩, True.intro⟩, step64245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30349 : Forces 13 101 9 [1,0,4,0,7,6,0,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step13960 : Forces 13 101 8 [1,0,4,0,7,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30344⟩, True.intro⟩, step30345⟩, True.intro⟩, True.intro⟩, step30346⟩, step30347⟩, step30348⟩, step30349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30350 : Forces 13 101 9 [1,0,4,0,0,6,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step30351 : Forces 13 101 9 [1,8,4,0,0,6,7,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step64246 : Forces 13 101 10 [1,0,4,8,0,6,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step64247 : Forces 13 101 10 [1,9,4,8,0,6,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step64248 : Forces 13 101 10 [1,0,4,8,9,6,7,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step118476 : Forces 13 101 11 [1,0,4,8,0,6,7,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118477 : Forces 13 101 11 [1,10,4,8,0,6,7,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step118478 : Forces 13 101 11 [1,0,4,8,10,6,7,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step118479 : Forces 13 101 11 [1,0,4,8,0,6,7,9,10,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x32629231481e314818a3122082),(625,p 0x1931491e314818a3122082),(209,p 0x1931491a314814a3122082),(625,p 0x192d491a314814a3122082)] ?_
  decide +kernel

theorem step118480 : Forces 13 101 11 [1,0,4,8,0,6,7,9,0,10,2,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step64249 : Forces 13 101 10 [1,0,4,8,0,6,7,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step118476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118477⟩, True.intro⟩, True.intro⟩, step118478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118479⟩, step118480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64250 : Forces 13 101 10 [1,0,4,8,0,6,7,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step64251 : Forces 13 101 10 [1,0,4,8,0,6,7,0,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0xcaa4a0e21061e314818a3122082),(1,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step30352 : Forces 13 101 9 [1,0,4,8,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64247⟩, True.intro⟩, True.intro⟩, step64248⟩, True.intro⟩, True.intro⟩, step64249⟩, step64250⟩, step64251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64252 : Forces 13 101 10 [1,0,4,0,8,6,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step64253 : Forces 13 101 10 [1,9,4,0,8,6,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step64254 : Forces 13 101 10 [1,0,4,9,8,6,7,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step64255 : Forces 13 101 10 [1,0,4,0,8,6,7,9,0,0,2,3] [] Required := by
  refine priced 10002 [(217,p 0x1964c4a0624e2d2612929320831e3882),(218,p 0x1964c4a0624e2d261292911c831a3082),(1304,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step118481 : Forces 13 101 11 [1,0,4,0,8,6,7,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118482 : Forces 13 101 11 [1,10,4,0,8,6,7,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step118483 : Forces 13 101 11 [1,0,4,10,8,6,7,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step188711 : Forces 13 101 12 [1,0,4,0,8,6,7,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450578 : Forces 13 101 19 [1,11,4,0,8,6,7,10,9,0,2,3] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450579 : Forces 13 101 19 [1,11,4,18,8,6,7,10,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step450580 : Forces 13 101 19 [1,11,4,0,8,6,7,10,9,18,2,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step449495 : Forces 13 101 18 [1,11,4,0,8,6,7,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step450578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445485 : Forces 13 101 17 [1,11,4,0,8,6,7,10,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step449495
  decide +kernel

theorem step434901 : Forces 13 101 16 [1,11,4,0,8,6,7,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step445485
  decide +kernel

theorem step410248 : Forces 13 101 15 [1,11,4,0,8,6,7,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step434901
  decide +kernel

theorem step361578 : Forces 13 101 14 [1,11,4,0,8,6,7,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step410248
  decide +kernel

theorem step276288 : Forces 13 101 13 [1,11,4,0,8,6,7,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step361578
  decide +kernel

theorem step188712 : Forces 13 101 12 [1,11,4,0,8,6,7,10,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step276288
  decide +kernel

theorem step188713 : Forces 13 101 12 [1,0,4,11,8,6,7,10,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step188714 : Forces 13 101 12 [1,0,4,0,8,6,7,10,9,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step118484 : Forces 13 101 11 [1,0,4,0,8,6,7,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step188711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188712⟩, True.intro⟩, step188713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118485 : Forces 13 101 11 [1,0,4,0,8,6,7,0,9,10,2,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step64256 : Forces 13 101 10 [1,0,4,0,8,6,7,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step118481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118482⟩, True.intro⟩, step118483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118484⟩, True.intro⟩, step118485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64257 : Forces 13 101 10 [1,0,4,0,8,6,7,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step30353 : Forces 13 101 9 [1,0,4,0,8,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64253⟩, True.intro⟩, step64254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64255⟩, step64256⟩, step64257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64258 : Forces 13 101 10 [1,0,4,0,0,6,7,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step64259 : Forces 13 101 10 [1,9,4,0,0,6,7,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step64260 : Forces 13 101 10 [1,0,4,9,0,6,7,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step64261 : Forces 13 101 10 [1,0,4,0,9,6,7,8,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step118486 : Forces 13 101 11 [1,0,4,0,0,6,7,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118487 : Forces 13 101 11 [1,10,4,0,0,6,7,8,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118488 : Forces 13 101 11 [1,0,4,10,0,6,7,8,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step118489 : Forces 13 101 11 [1,0,4,0,10,6,7,8,9,0,2,3] [] Required := by
  refine priced 10006 [(455,p 0x64c5246290314718a31120831a3082),(227,p 0xc94a48910830e1882),(1136,p 0x16a50910830e1882)] ?_
  decide +kernel

theorem step118490 : Forces 13 101 11 [1,0,4,0,0,6,7,8,9,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64262 : Forces 13 101 10 [1,0,4,0,0,6,7,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step118486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118487⟩, True.intro⟩, step118488⟩, step118489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64263 : Forces 13 101 10 [1,0,4,0,0,6,7,8,0,9,2,3] [] Required := by
  refine priced 10000 [(714,p 0xc98940b49c4a4c44f1c83122082),(1429,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step30354 : Forces 13 101 9 [1,0,4,0,0,6,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64259⟩, True.intro⟩, step64260⟩, step64261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64262⟩, step64263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64264 : Forces 13 101 10 [1,0,4,0,0,6,7,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step64265 : Forces 13 101 10 [1,9,4,0,0,6,7,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step64266 : Forces 13 101 10 [1,0,4,9,0,6,7,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step118491 : Forces 13 101 11 [1,0,4,0,9,6,7,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118492 : Forces 13 101 11 [1,10,4,0,9,6,7,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118493 : Forces 13 101 11 [1,0,4,10,9,6,7,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step188715 : Forces 13 101 12 [1,0,4,0,9,6,7,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188716 : Forces 13 101 12 [1,11,4,0,9,6,7,10,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step188717 : Forces 13 101 12 [1,0,4,11,9,6,7,10,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step188718 : Forces 13 101 12 [1,0,4,0,9,6,7,10,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step118494 : Forces 13 101 11 [1,0,4,0,9,6,7,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step188715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188716⟩, True.intro⟩, step188717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118495 : Forces 13 101 11 [1,0,4,0,9,6,7,0,8,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64267 : Forces 13 101 10 [1,0,4,0,9,6,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step118491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118492⟩, True.intro⟩, step118493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118494⟩, True.intro⟩, step118495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118496 : Forces 13 101 11 [1,0,4,0,0,6,7,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118497 : Forces 13 101 11 [1,10,4,0,0,6,7,9,8,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5286922106)] ?_
  decide +kernel

theorem step118498 : Forces 13 101 11 [1,0,4,10,0,6,7,9,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step118499 : Forces 13 101 11 [1,0,4,0,10,6,7,9,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step118500 : Forces 13 101 11 [1,0,4,0,0,6,7,9,8,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step64268 : Forces 13 101 10 [1,0,4,0,0,6,7,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step118496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118497⟩, True.intro⟩, step118498⟩, step118499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64269 : Forces 13 101 10 [1,0,4,0,0,6,7,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step30355 : Forces 13 101 9 [1,0,4,0,0,6,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64265⟩, True.intro⟩, step64266⟩, step64267⟩, True.intro⟩, True.intro⟩, step64268⟩, True.intro⟩, step64269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30356 : Forces 13 101 9 [1,0,4,0,0,6,7,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step13961 : Forces 13 101 8 [1,0,4,0,0,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30351⟩, True.intro⟩, step30352⟩, step30353⟩, True.intro⟩, True.intro⟩, step30354⟩, step30355⟩, step30356⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
