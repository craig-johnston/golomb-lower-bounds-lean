import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42304 : Forces 13 101 9 [1,0,6,0,4,7,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step149565 : Forces 13 101 11 [1,8,6,0,4,7,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step149566 : Forces 13 101 11 [1,8,6,10,4,7,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step321718 : Forces 13 101 13 [1,8,6,0,4,7,10,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step321719 : Forces 13 101 13 [1,8,6,12,4,7,10,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step389302 : Forces 13 101 14 [1,8,6,0,4,7,10,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389303 : Forces 13 101 14 [1,8,6,13,4,7,10,12,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step448551 : Forces 13 101 17 [1,8,6,0,4,7,10,12,13,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448552 : Forces 13 101 17 [1,8,6,16,4,7,10,12,13,0,3,2] [] Required := by
  refine collision 0 5 6 9 35 ?_
  decide +kernel

theorem step448553 : Forces 13 101 17 [1,8,6,0,4,7,10,12,13,16,3,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step441998 : Forces 13 101 16 [1,8,6,0,4,7,10,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step448551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425567 : Forces 13 101 15 [1,8,6,0,4,7,10,12,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441998
  decide +kernel

theorem step389304 : Forces 13 101 14 [1,8,6,0,4,7,10,12,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step425567
  decide +kernel

theorem step389305 : Forces 13 101 14 [1,8,6,0,4,7,10,12,0,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x94a42908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step321720 : Forces 13 101 13 [1,8,6,0,4,7,10,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step389302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389304⟩, step389305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389306 : Forces 13 101 14 [1,8,6,0,4,7,10,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389307 : Forces 13 101 14 [1,8,6,13,4,7,10,0,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step448554 : Forces 13 101 17 [1,8,6,0,4,7,10,13,12,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448555 : Forces 13 101 17 [1,8,6,16,4,7,10,13,12,0,3,2] [] Required := by
  refine collision 0 5 6 9 35 ?_
  decide +kernel

theorem step448556 : Forces 13 101 17 [1,8,6,0,4,7,10,13,12,16,3,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step441999 : Forces 13 101 16 [1,8,6,0,4,7,10,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step448554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425568 : Forces 13 101 15 [1,8,6,0,4,7,10,13,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441999
  decide +kernel

theorem step389308 : Forces 13 101 14 [1,8,6,0,4,7,10,13,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step425568
  decide +kernel

theorem step389309 : Forces 13 101 14 [1,8,6,0,4,7,10,0,12,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2908)] ?_
  decide +kernel

theorem step321721 : Forces 13 101 13 [1,8,6,0,4,7,10,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step389306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389308⟩, True.intro⟩, step389309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321722 : Forces 13 101 13 [1,8,6,0,4,7,10,0,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228237 : Forces 13 101 12 [1,8,6,0,4,7,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step321718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321720⟩, step321721⟩, step321722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149567 : Forces 13 101 11 [1,8,6,0,4,7,10,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228237
  decide +kernel

theorem step321723 : Forces 13 101 13 [1,8,6,0,4,7,0,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step321724 : Forces 13 101 13 [1,8,6,12,4,7,0,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step389310 : Forces 13 101 14 [1,8,6,0,4,7,12,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389311 : Forces 13 101 14 [1,8,6,13,4,7,12,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step389312 : Forces 13 101 14 [1,8,6,0,4,7,12,10,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step389313 : Forces 13 101 14 [1,8,6,0,4,7,12,10,0,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x94a42908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step321725 : Forces 13 101 13 [1,8,6,0,4,7,12,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step389310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389312⟩, step389313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389314 : Forces 13 101 14 [1,8,6,0,4,7,0,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389315 : Forces 13 101 14 [1,8,6,13,4,7,0,10,12,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448557 : Forces 13 101 17 [1,8,6,0,4,7,13,10,12,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448558 : Forces 13 101 17 [1,8,6,16,4,7,13,10,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step450350 : Forces 13 101 18 [1,8,6,0,4,7,13,10,12,16,3,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450351 : Forces 13 101 18 [1,8,6,17,4,7,13,10,12,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step448559 : Forces 13 101 17 [1,8,6,0,4,7,13,10,12,16,3,2] [] Required := by
  refine splitGap ?_ step450350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442000 : Forces 13 101 16 [1,8,6,0,4,7,13,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step448557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425569 : Forces 13 101 15 [1,8,6,0,4,7,13,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442000
  decide +kernel

theorem step389316 : Forces 13 101 14 [1,8,6,0,4,7,13,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step425569
  decide +kernel

theorem step389317 : Forces 13 101 14 [1,8,6,0,4,7,0,10,12,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step321726 : Forces 13 101 13 [1,8,6,0,4,7,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step389314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389315⟩, True.intro⟩, True.intro⟩, step389316⟩, True.intro⟩, True.intro⟩, step389317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321727 : Forces 13 101 13 [1,8,6,0,4,7,0,10,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step228238 : Forces 13 101 12 [1,8,6,0,4,7,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step321723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321724⟩, True.intro⟩, True.intro⟩, step321725⟩, True.intro⟩, step321726⟩, step321727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149568 : Forces 13 101 11 [1,8,6,0,4,7,0,10,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228238
  decide +kernel

theorem step321728 : Forces 13 101 13 [1,8,6,0,4,7,0,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step321729 : Forces 13 101 13 [1,8,6,12,4,7,0,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step389318 : Forces 13 101 14 [1,8,6,0,4,7,12,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389319 : Forces 13 101 14 [1,8,6,13,4,7,12,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step389320 : Forces 13 101 14 [1,8,6,0,4,7,12,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step389321 : Forces 13 101 14 [1,8,6,0,4,7,12,0,10,13,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step321730 : Forces 13 101 13 [1,8,6,0,4,7,12,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step389318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389320⟩, True.intro⟩, step389321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389322 : Forces 13 101 14 [1,8,6,0,4,7,0,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389323 : Forces 13 101 14 [1,8,6,13,4,7,0,12,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448560 : Forces 13 101 17 [1,8,6,0,4,7,13,12,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448561 : Forces 13 101 17 [1,8,6,16,4,7,13,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step450352 : Forces 13 101 18 [1,8,6,0,4,7,13,12,10,16,3,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450353 : Forces 13 101 18 [1,8,6,17,4,7,13,12,10,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step448562 : Forces 13 101 17 [1,8,6,0,4,7,13,12,10,16,3,2] [] Required := by
  refine splitGap ?_ step450352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442001 : Forces 13 101 16 [1,8,6,0,4,7,13,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step448560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425570 : Forces 13 101 15 [1,8,6,0,4,7,13,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442001
  decide +kernel

theorem step389324 : Forces 13 101 14 [1,8,6,0,4,7,13,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step425570
  decide +kernel

theorem step389325 : Forces 13 101 14 [1,8,6,0,4,7,0,12,10,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step321731 : Forces 13 101 13 [1,8,6,0,4,7,0,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step389322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389323⟩, True.intro⟩, True.intro⟩, step389324⟩, True.intro⟩, True.intro⟩, step389325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321732 : Forces 13 101 13 [1,8,6,0,4,7,0,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step228239 : Forces 13 101 12 [1,8,6,0,4,7,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step321728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321729⟩, True.intro⟩, True.intro⟩, step321730⟩, step321731⟩, True.intro⟩, step321732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149569 : Forces 13 101 11 [1,8,6,0,4,7,0,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228239
  decide +kernel

theorem step149570 : Forces 13 101 11 [1,8,6,0,4,7,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step87536 : Forces 13 101 10 [1,8,6,0,4,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149566⟩, True.intro⟩, True.intro⟩, step149567⟩, step149568⟩, step149569⟩, step149570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42305 : Forces 13 101 9 [1,8,6,0,4,7,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87536
  decide +kernel

theorem step42306 : Forces 13 101 9 [1,0,6,8,4,7,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step87537 : Forces 13 101 10 [1,0,6,0,4,7,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step87538 : Forces 13 101 10 [1,9,6,0,4,7,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step87539 : Forces 13 101 10 [1,0,6,9,4,7,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step149571 : Forces 13 101 11 [1,0,6,0,4,7,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149572 : Forces 13 101 11 [1,10,6,0,4,7,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149573 : Forces 13 101 11 [1,0,6,10,4,7,8,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step149574 : Forces 13 101 11 [1,0,6,0,4,7,8,9,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step149575 : Forces 13 101 11 [1,0,6,0,4,7,8,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87540 : Forces 13 101 10 [1,0,6,0,4,7,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149572⟩, True.intro⟩, step149573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149574⟩, step149575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149576 : Forces 13 101 11 [1,0,6,0,4,7,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149577 : Forces 13 101 11 [1,10,6,0,4,7,8,0,9,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step149578 : Forces 13 101 11 [1,0,6,10,4,7,8,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step149579 : Forces 13 101 11 [1,0,6,0,4,7,8,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step149580 : Forces 13 101 11 [1,0,6,0,4,7,8,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87541 : Forces 13 101 10 [1,0,6,0,4,7,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149577⟩, True.intro⟩, step149578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149579⟩, True.intro⟩, step149580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87542 : Forces 13 101 10 [1,0,6,0,4,7,8,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step42307 : Forces 13 101 9 [1,0,6,0,4,7,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87538⟩, True.intro⟩, step87539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87540⟩, step87541⟩, step87542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87543 : Forces 13 101 10 [1,0,6,0,4,7,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step321733 : Forces 13 101 13 [1,9,6,0,4,7,0,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step321734 : Forces 13 101 13 [1,9,6,12,4,7,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389326 : Forces 13 101 14 [1,9,6,0,4,7,12,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389327 : Forces 13 101 14 [1,9,6,13,4,7,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step425571 : Forces 13 101 15 [1,9,6,0,4,7,12,8,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425572 : Forces 13 101 15 [1,9,6,14,4,7,12,8,13,0,3,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step425573 : Forces 13 101 15 [1,9,6,0,4,7,12,8,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389328 : Forces 13 101 14 [1,9,6,0,4,7,12,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step425571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389329 : Forces 13 101 14 [1,9,6,0,4,7,12,8,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321735 : Forces 13 101 13 [1,9,6,0,4,7,12,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step389326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389328⟩, step389329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389330 : Forces 13 101 14 [1,9,6,0,4,7,0,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389331 : Forces 13 101 14 [1,9,6,13,4,7,0,8,12,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step389332 : Forces 13 101 14 [1,9,6,0,4,7,13,8,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step389333 : Forces 13 101 14 [1,9,6,0,4,7,0,8,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321736 : Forces 13 101 13 [1,9,6,0,4,7,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step389330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389331⟩, True.intro⟩, True.intro⟩, step389332⟩, True.intro⟩, True.intro⟩, step389333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321737 : Forces 13 101 13 [1,9,6,0,4,7,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228240 : Forces 13 101 12 [1,9,6,0,4,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321734⟩, True.intro⟩, True.intro⟩, step321735⟩, True.intro⟩, step321736⟩, step321737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149581 : Forces 13 101 11 [1,9,6,0,4,7,0,8,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228240
  decide +kernel

theorem step87544 : Forces 13 101 10 [1,9,6,0,4,7,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149581
  decide +kernel

theorem step87545 : Forces 13 101 10 [1,0,6,9,4,7,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step149582 : Forces 13 101 11 [1,0,6,0,4,7,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149583 : Forces 13 101 11 [1,10,6,0,4,7,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149584 : Forces 13 101 11 [1,0,6,10,4,7,9,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step321738 : Forces 13 101 13 [1,0,6,0,4,7,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step321739 : Forces 13 101 13 [1,12,6,0,4,7,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step321740 : Forces 13 101 13 [1,0,6,12,4,7,9,8,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step321741 : Forces 13 101 13 [1,0,6,0,4,7,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228241 : Forces 13 101 12 [1,0,6,0,4,7,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step321738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step321739⟩, True.intro⟩, step321740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149585 : Forces 13 101 11 [1,0,6,0,4,7,9,8,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228241
  decide +kernel

theorem step149586 : Forces 13 101 11 [1,0,6,0,4,7,9,8,0,10,3,2] [] Required := by
  refine priced 10001 [(833,p 0x19292812938d14830e1882),(834,p 0xa92940d14830e1882),(833,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step87546 : Forces 13 101 10 [1,0,6,0,4,7,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step149582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149583⟩, True.intro⟩, step149584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149585⟩, step149586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149587 : Forces 13 101 11 [1,0,6,0,4,7,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step149588 : Forces 13 101 11 [1,10,6,0,4,7,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step149589 : Forces 13 101 11 [1,0,6,10,4,7,0,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step149590 : Forces 13 101 11 [1,0,6,0,4,7,10,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step149591 : Forces 13 101 11 [1,0,6,0,4,7,0,8,9,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step87547 : Forces 13 101 10 [1,0,6,0,4,7,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step149587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149588⟩, True.intro⟩, step149589⟩, True.intro⟩, True.intro⟩, step149590⟩, True.intro⟩, True.intro⟩, step149591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149592 : Forces 13 101 11 [1,0,6,0,4,7,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step149593 : Forces 13 101 11 [1,10,6,0,4,7,0,8,0,9,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step149594 : Forces 13 101 11 [1,0,6,10,4,7,0,8,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149595 : Forces 13 101 11 [1,0,6,0,4,7,10,8,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xc92940d14830e1882),(833,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step149596 : Forces 13 101 11 [1,0,6,0,4,7,0,8,10,9,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step87548 : Forces 13 101 10 [1,0,6,0,4,7,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step149592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149593⟩, True.intro⟩, step149594⟩, True.intro⟩, True.intro⟩, step149595⟩, True.intro⟩, step149596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42308 : Forces 13 101 9 [1,0,6,0,4,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87544⟩, True.intro⟩, step87545⟩, True.intro⟩, True.intro⟩, step87546⟩, True.intro⟩, step87547⟩, step87548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87549 : Forces 13 101 10 [1,0,6,0,4,7,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step321742 : Forces 13 101 13 [1,9,6,0,4,7,0,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step321743 : Forces 13 101 13 [1,9,6,12,4,7,0,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389334 : Forces 13 101 14 [1,9,6,0,4,7,12,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389335 : Forces 13 101 14 [1,9,6,13,4,7,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step425574 : Forces 13 101 15 [1,9,6,0,4,7,12,13,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425575 : Forces 13 101 15 [1,9,6,14,4,7,12,13,8,0,3,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step425576 : Forces 13 101 15 [1,9,6,0,4,7,12,13,8,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389336 : Forces 13 101 14 [1,9,6,0,4,7,12,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step425574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389337 : Forces 13 101 14 [1,9,6,0,4,7,12,0,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321744 : Forces 13 101 13 [1,9,6,0,4,7,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step389334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389336⟩, True.intro⟩, step389337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389338 : Forces 13 101 14 [1,9,6,0,4,7,0,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389339 : Forces 13 101 14 [1,9,6,13,4,7,0,12,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step389340 : Forces 13 101 14 [1,9,6,0,4,7,13,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step389341 : Forces 13 101 14 [1,9,6,0,4,7,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321745 : Forces 13 101 13 [1,9,6,0,4,7,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step389338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389339⟩, True.intro⟩, True.intro⟩, step389340⟩, True.intro⟩, True.intro⟩, step389341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321746 : Forces 13 101 13 [1,9,6,0,4,7,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228242 : Forces 13 101 12 [1,9,6,0,4,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321743⟩, True.intro⟩, True.intro⟩, step321744⟩, step321745⟩, True.intro⟩, step321746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149597 : Forces 13 101 11 [1,9,6,0,4,7,0,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228242
  decide +kernel

theorem step87550 : Forces 13 101 10 [1,9,6,0,4,7,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149597
  decide +kernel

theorem step87551 : Forces 13 101 10 [1,0,6,9,4,7,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step149598 : Forces 13 101 11 [1,0,6,0,4,7,9,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149599 : Forces 13 101 11 [1,10,6,0,4,7,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step149600 : Forces 13 101 11 [1,0,6,10,4,7,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step321747 : Forces 13 101 13 [1,0,6,0,4,7,9,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step321748 : Forces 13 101 13 [1,12,6,0,4,7,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step321749 : Forces 13 101 13 [1,0,6,12,4,7,9,10,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step321750 : Forces 13 101 13 [1,0,6,0,4,7,9,10,8,12,3,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step228243 : Forces 13 101 12 [1,0,6,0,4,7,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step321747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step321748⟩, True.intro⟩, step321749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149601 : Forces 13 101 11 [1,0,6,0,4,7,9,10,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228243
  decide +kernel

theorem step149602 : Forces 13 101 11 [1,0,6,0,4,7,9,0,8,10,3,2] [] Required := by
  refine priced 5000 [(156,p 0x32520e250612828f18830e1882),(521,p 0x990838d14830e1882),(52,p 0x12840d14830e1882),(521,p 0x4a1014840e1882)] ?_
  decide +kernel

theorem step87552 : Forces 13 101 10 [1,0,6,0,4,7,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step149598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149599⟩, True.intro⟩, step149600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149601⟩, True.intro⟩, step149602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149603 : Forces 13 101 11 [1,0,6,0,4,7,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step149604 : Forces 13 101 11 [1,10,6,0,4,7,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step149605 : Forces 13 101 11 [1,0,6,10,4,7,0,9,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step149606 : Forces 13 101 11 [1,0,6,0,4,7,10,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step149607 : Forces 13 101 11 [1,0,6,0,4,7,0,9,8,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step87553 : Forces 13 101 10 [1,0,6,0,4,7,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step149603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149604⟩, True.intro⟩, step149605⟩, True.intro⟩, True.intro⟩, step149606⟩, True.intro⟩, True.intro⟩, step149607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87554 : Forces 13 101 10 [1,0,6,0,4,7,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step42309 : Forces 13 101 9 [1,0,6,0,4,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87550⟩, True.intro⟩, step87551⟩, True.intro⟩, True.intro⟩, step87552⟩, step87553⟩, True.intro⟩, step87554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42310 : Forces 13 101 9 [1,0,6,0,4,7,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step19134 : Forces 13 101 8 [1,0,6,0,4,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42305⟩, True.intro⟩, step42306⟩, True.intro⟩, True.intro⟩, step42307⟩, step42308⟩, step42309⟩, step42310⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
