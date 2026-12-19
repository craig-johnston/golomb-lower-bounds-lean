import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30315 : Forces 13 101 9 [1,0,4,0,6,0,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step118362 : Forces 13 101 11 [1,8,4,0,6,0,0,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step118363 : Forces 13 101 11 [1,8,4,10,6,0,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step188601 : Forces 13 101 12 [1,8,4,0,6,10,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188602 : Forces 13 101 12 [1,8,4,11,6,10,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step410204 : Forces 13 101 15 [1,8,4,0,6,10,11,7,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step410205 : Forces 13 101 15 [1,8,4,14,6,10,11,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step410206 : Forces 13 101 15 [1,8,4,0,6,10,11,7,14,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step410207 : Forces 13 101 15 [1,8,4,0,6,10,11,7,0,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step361551 : Forces 13 101 14 [1,8,4,0,6,10,11,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step410204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410206⟩, step410207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276219 : Forces 13 101 13 [1,8,4,0,6,10,11,7,0,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361551
  decide +kernel

theorem step188603 : Forces 13 101 12 [1,8,4,0,6,10,11,7,0,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276219
  decide +kernel

theorem step410208 : Forces 13 101 15 [1,8,4,0,6,10,0,7,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step410209 : Forces 13 101 15 [1,8,4,14,6,10,0,7,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step434873 : Forces 13 101 16 [1,8,4,0,6,10,14,7,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434874 : Forces 13 101 16 [1,8,4,15,6,10,14,7,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step434875 : Forces 13 101 16 [1,8,4,0,6,10,14,7,11,15,2,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step410210 : Forces 13 101 15 [1,8,4,0,6,10,14,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step434873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410211 : Forces 13 101 15 [1,8,4,0,6,10,0,7,11,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step361552 : Forces 13 101 14 [1,8,4,0,6,10,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step410208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410209⟩, True.intro⟩, True.intro⟩, step410210⟩, True.intro⟩, True.intro⟩, step410211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276220 : Forces 13 101 13 [1,8,4,0,6,10,0,7,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361552
  decide +kernel

theorem step188604 : Forces 13 101 12 [1,8,4,0,6,10,0,7,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276220
  decide +kernel

theorem step188605 : Forces 13 101 12 [1,8,4,0,6,10,0,7,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step118364 : Forces 13 101 11 [1,8,4,0,6,10,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step188601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188602⟩, True.intro⟩, True.intro⟩, step188603⟩, True.intro⟩, step188604⟩, step188605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188606 : Forces 13 101 12 [1,8,4,0,6,0,10,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step188607 : Forces 13 101 12 [1,8,4,11,6,0,10,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188608 : Forces 13 101 12 [1,8,4,0,6,11,10,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step410212 : Forces 13 101 15 [1,8,4,0,6,0,10,7,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410213 : Forces 13 101 15 [1,8,4,14,6,0,10,7,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step434876 : Forces 13 101 16 [1,8,4,0,6,14,10,7,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434877 : Forces 13 101 16 [1,8,4,15,6,14,10,7,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step434878 : Forces 13 101 16 [1,8,4,0,6,14,10,7,11,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step410214 : Forces 13 101 15 [1,8,4,0,6,14,10,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step434876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410215 : Forces 13 101 15 [1,8,4,0,6,0,10,7,11,14,2,3] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step361553 : Forces 13 101 14 [1,8,4,0,6,0,10,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step410212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410213⟩, True.intro⟩, step410214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276221 : Forces 13 101 13 [1,8,4,0,6,0,10,7,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361553
  decide +kernel

theorem step188609 : Forces 13 101 12 [1,8,4,0,6,0,10,7,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276221
  decide +kernel

theorem step188610 : Forces 13 101 12 [1,8,4,0,6,0,10,7,0,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118365 : Forces 13 101 11 [1,8,4,0,6,0,10,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step188606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188607⟩, True.intro⟩, step188608⟩, True.intro⟩, True.intro⟩, step188609⟩, step188610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188611 : Forces 13 101 12 [1,8,4,0,6,0,0,7,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step188612 : Forces 13 101 12 [1,8,4,11,6,0,0,7,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step188613 : Forces 13 101 12 [1,8,4,0,6,11,0,7,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step410216 : Forces 13 101 15 [1,8,4,0,6,0,11,7,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410217 : Forces 13 101 15 [1,8,4,14,6,0,11,7,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step434879 : Forces 13 101 16 [1,8,4,0,6,14,11,7,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434880 : Forces 13 101 16 [1,8,4,15,6,14,11,7,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step434881 : Forces 13 101 16 [1,8,4,0,6,14,11,7,10,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step410218 : Forces 13 101 15 [1,8,4,0,6,14,11,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step434879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410219 : Forces 13 101 15 [1,8,4,0,6,0,11,7,10,14,2,3] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step361554 : Forces 13 101 14 [1,8,4,0,6,0,11,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step410216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410217⟩, True.intro⟩, step410218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276222 : Forces 13 101 13 [1,8,4,0,6,0,11,7,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361554
  decide +kernel

theorem step188614 : Forces 13 101 12 [1,8,4,0,6,0,11,7,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276222
  decide +kernel

theorem step188615 : Forces 13 101 12 [1,8,4,0,6,0,0,7,10,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118366 : Forces 13 101 11 [1,8,4,0,6,0,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step188611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188612⟩, True.intro⟩, step188613⟩, step188614⟩, True.intro⟩, True.intro⟩, step188615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118367 : Forces 13 101 11 [1,8,4,0,6,0,0,7,0,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64177 : Forces 13 101 10 [1,8,4,0,6,0,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step118362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118363⟩, True.intro⟩, step118364⟩, step118365⟩, True.intro⟩, step118366⟩, step118367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30316 : Forces 13 101 9 [1,8,4,0,6,0,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64177
  decide +kernel

theorem step30317 : Forces 13 101 9 [1,0,4,8,6,0,0,7,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a09a6418a1cc4162882),(834,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step64178 : Forces 13 101 10 [1,0,4,0,6,8,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step64179 : Forces 13 101 10 [1,9,4,0,6,8,0,7,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step64180 : Forces 13 101 10 [1,0,4,9,6,8,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step118368 : Forces 13 101 11 [1,0,4,0,6,8,9,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118369 : Forces 13 101 11 [1,10,4,0,6,8,9,7,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step118370 : Forces 13 101 11 [1,0,4,10,6,8,9,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step118371 : Forces 13 101 11 [1,0,4,0,6,8,9,7,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step188616 : Forces 13 101 12 [1,0,4,0,6,8,9,7,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step188617 : Forces 13 101 12 [1,11,4,0,6,8,9,7,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step188618 : Forces 13 101 12 [1,0,4,11,6,8,9,7,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step188619 : Forces 13 101 12 [1,0,4,0,6,8,9,7,11,10,2,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step118372 : Forces 13 101 11 [1,0,4,0,6,8,9,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step188616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188617⟩, True.intro⟩, step188618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64181 : Forces 13 101 10 [1,0,4,0,6,8,9,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step118368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118369⟩, True.intro⟩, step118370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118371⟩, step118372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118373 : Forces 13 101 11 [1,0,4,0,6,8,0,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step118374 : Forces 13 101 11 [1,10,4,0,6,8,0,7,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step118375 : Forces 13 101 11 [1,0,4,10,6,8,0,7,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step188620 : Forces 13 101 12 [1,0,4,0,6,8,10,7,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188621 : Forces 13 101 12 [1,11,4,0,6,8,10,7,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step188622 : Forces 13 101 12 [1,0,4,11,6,8,10,7,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188623 : Forces 13 101 12 [1,0,4,0,6,8,10,7,9,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118376 : Forces 13 101 11 [1,0,4,0,6,8,10,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step188620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188621⟩, True.intro⟩, step188622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118377 : Forces 13 101 11 [1,0,4,0,6,8,0,7,9,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step64182 : Forces 13 101 10 [1,0,4,0,6,8,0,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step118373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118374⟩, True.intro⟩, step118375⟩, True.intro⟩, True.intro⟩, step118376⟩, True.intro⟩, True.intro⟩, step118377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64183 : Forces 13 101 10 [1,0,4,0,6,8,0,7,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step30318 : Forces 13 101 9 [1,0,4,0,6,8,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64179⟩, True.intro⟩, step64180⟩, True.intro⟩, True.intro⟩, step64181⟩, True.intro⟩, step64182⟩, step64183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64184 : Forces 13 101 10 [1,0,4,0,6,0,8,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step188624 : Forces 13 101 12 [1,9,4,0,6,0,8,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step188625 : Forces 13 101 12 [1,9,4,11,6,0,8,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step276223 : Forces 13 101 13 [1,9,4,0,6,11,8,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step276224 : Forces 13 101 13 [1,9,4,12,6,11,8,7,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step276225 : Forces 13 101 13 [1,9,4,0,6,11,8,7,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step276226 : Forces 13 101 13 [1,9,4,0,6,11,8,7,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188626 : Forces 13 101 12 [1,9,4,0,6,11,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step276223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276225⟩, step276226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276227 : Forces 13 101 13 [1,9,4,0,6,0,8,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276228 : Forces 13 101 13 [1,9,4,12,6,0,8,7,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step276229 : Forces 13 101 13 [1,9,4,0,6,12,8,7,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step276230 : Forces 13 101 13 [1,9,4,0,6,0,8,7,11,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188627 : Forces 13 101 12 [1,9,4,0,6,0,8,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step276227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276228⟩, True.intro⟩, step276229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188628 : Forces 13 101 12 [1,9,4,0,6,0,8,7,0,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118378 : Forces 13 101 11 [1,9,4,0,6,0,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step188624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188625⟩, True.intro⟩, step188626⟩, True.intro⟩, True.intro⟩, step188627⟩, step188628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64185 : Forces 13 101 10 [1,9,4,0,6,0,8,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118378
  decide +kernel

theorem step64186 : Forces 13 101 10 [1,0,4,9,6,0,8,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step64187 : Forces 13 101 10 [1,0,4,0,6,9,8,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step118379 : Forces 13 101 11 [1,0,4,0,6,0,8,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118380 : Forces 13 101 11 [1,10,4,0,6,0,8,7,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118381 : Forces 13 101 11 [1,0,4,10,6,0,8,7,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step118382 : Forces 13 101 11 [1,0,4,0,6,10,8,7,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step118383 : Forces 13 101 11 [1,0,4,0,6,0,8,7,9,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64188 : Forces 13 101 10 [1,0,4,0,6,0,8,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step118379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118380⟩, True.intro⟩, step118381⟩, True.intro⟩, step118382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118384 : Forces 13 101 11 [1,0,4,0,6,0,8,7,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step118385 : Forces 13 101 11 [1,10,4,0,6,0,8,7,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step118386 : Forces 13 101 11 [1,0,4,10,6,0,8,7,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step276231 : Forces 13 101 13 [1,0,4,0,6,10,8,7,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step276232 : Forces 13 101 13 [1,12,4,0,6,10,8,7,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step276233 : Forces 13 101 13 [1,0,4,12,6,10,8,7,0,9,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step276234 : Forces 13 101 13 [1,0,4,0,6,10,8,7,12,9,2,3] [] Required := by
  refine priced 18 [(1,p 0xf1483162882),(1,p 0xd1083122082),(1,p 0x14840e1882)] ?_
  decide +kernel

theorem step188629 : Forces 13 101 12 [1,0,4,0,6,10,8,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step276231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276232⟩, True.intro⟩, step276233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118387 : Forces 13 101 11 [1,0,4,0,6,10,8,7,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step188629
  decide +kernel

theorem step118388 : Forces 13 101 11 [1,0,4,0,6,0,8,7,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64189 : Forces 13 101 10 [1,0,4,0,6,0,8,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step118384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118385⟩, True.intro⟩, step118386⟩, True.intro⟩, step118387⟩, True.intro⟩, True.intro⟩, step118388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30319 : Forces 13 101 9 [1,0,4,0,6,0,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64185⟩, True.intro⟩, step64186⟩, True.intro⟩, step64187⟩, True.intro⟩, True.intro⟩, step64188⟩, step64189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64190 : Forces 13 101 10 [1,0,4,0,6,0,0,7,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step188630 : Forces 13 101 12 [1,9,4,0,6,0,0,7,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step188631 : Forces 13 101 12 [1,9,4,11,6,0,0,7,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step276235 : Forces 13 101 13 [1,9,4,0,6,11,0,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276236 : Forces 13 101 13 [1,9,4,12,6,11,0,7,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445468 : Forces 13 101 17 [1,9,4,0,6,11,12,7,8,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445469 : Forces 13 101 17 [1,9,4,16,6,11,12,7,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step445470 : Forces 13 101 17 [1,9,4,0,6,11,12,7,8,16,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step434882 : Forces 13 101 16 [1,9,4,0,6,11,12,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step445468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410220 : Forces 13 101 15 [1,9,4,0,6,11,12,7,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step434882
  decide +kernel

theorem step361555 : Forces 13 101 14 [1,9,4,0,6,11,12,7,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410220
  decide +kernel

theorem step276237 : Forces 13 101 13 [1,9,4,0,6,11,12,7,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361555
  decide +kernel

theorem step276238 : Forces 13 101 13 [1,9,4,0,6,11,0,7,8,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188632 : Forces 13 101 12 [1,9,4,0,6,11,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step276235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276236⟩, True.intro⟩, True.intro⟩, step276237⟩, True.intro⟩, True.intro⟩, step276238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276239 : Forces 13 101 13 [1,9,4,0,6,0,11,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276240 : Forces 13 101 13 [1,9,4,12,6,0,11,7,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step276241 : Forces 13 101 13 [1,9,4,0,6,12,11,7,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step276242 : Forces 13 101 13 [1,9,4,0,6,0,11,7,8,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188633 : Forces 13 101 12 [1,9,4,0,6,0,11,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step276239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276240⟩, True.intro⟩, step276241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188634 : Forces 13 101 12 [1,9,4,0,6,0,0,7,8,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118389 : Forces 13 101 11 [1,9,4,0,6,0,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step188630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188631⟩, True.intro⟩, step188632⟩, step188633⟩, True.intro⟩, True.intro⟩, step188634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64191 : Forces 13 101 10 [1,9,4,0,6,0,0,7,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118389
  decide +kernel

theorem step64192 : Forces 13 101 10 [1,0,4,9,6,0,0,7,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step64193 : Forces 13 101 10 [1,0,4,0,6,9,0,7,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step118390 : Forces 13 101 11 [1,0,4,0,6,0,9,7,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118391 : Forces 13 101 11 [1,10,4,0,6,0,9,7,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step118392 : Forces 13 101 11 [1,0,4,10,6,0,9,7,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step118393 : Forces 13 101 11 [1,0,4,0,6,10,9,7,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step118394 : Forces 13 101 11 [1,0,4,0,6,0,9,7,8,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64194 : Forces 13 101 10 [1,0,4,0,6,0,9,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step118390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118391⟩, True.intro⟩, step118392⟩, True.intro⟩, step118393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64195 : Forces 13 101 10 [1,0,4,0,6,0,0,7,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30320 : Forces 13 101 9 [1,0,4,0,6,0,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step64190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64191⟩, True.intro⟩, step64192⟩, True.intro⟩, step64193⟩, step64194⟩, True.intro⟩, True.intro⟩, step64195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64196 : Forces 13 101 10 [1,0,4,0,6,0,0,7,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step64197 : Forces 13 101 10 [1,9,4,0,6,0,0,7,0,8,2,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step64198 : Forces 13 101 10 [1,0,4,9,6,0,0,7,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step188635 : Forces 13 101 12 [1,0,4,0,6,9,0,7,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step188636 : Forces 13 101 12 [1,11,4,0,6,9,0,7,0,8,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step188637 : Forces 13 101 12 [1,0,4,11,6,9,0,7,0,8,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step276243 : Forces 13 101 13 [1,0,4,0,6,9,11,7,0,8,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step276244 : Forces 13 101 13 [1,12,4,0,6,9,11,7,0,8,2,3] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step276245 : Forces 13 101 13 [1,0,4,12,6,9,11,7,0,8,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step276246 : Forces 13 101 13 [1,0,4,0,6,9,11,7,12,8,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step188638 : Forces 13 101 12 [1,0,4,0,6,9,11,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step276243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276244⟩, True.intro⟩, step276245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188639 : Forces 13 101 12 [1,0,4,0,6,9,0,7,11,8,2,3] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step118395 : Forces 13 101 11 [1,0,4,0,6,9,0,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step188635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188636⟩, True.intro⟩, step188637⟩, True.intro⟩, True.intro⟩, step188638⟩, True.intro⟩, step188639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64199 : Forces 13 101 10 [1,0,4,0,6,9,0,7,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step118395
  decide +kernel

theorem step188640 : Forces 13 101 12 [1,0,4,0,6,0,9,7,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step188641 : Forces 13 101 12 [1,11,4,0,6,0,9,7,0,8,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step188642 : Forces 13 101 12 [1,0,4,11,6,0,9,7,0,8,2,3] [] Required := by
  refine priced 5000 [(357,p 0x64c4a05a4e448314398818c3162882),(536,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step276247 : Forces 13 101 13 [1,0,4,0,6,11,9,7,0,8,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step276248 : Forces 13 101 13 [1,12,4,0,6,11,9,7,0,8,2,3] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step276249 : Forces 13 101 13 [1,0,4,12,6,11,9,7,0,8,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step276250 : Forces 13 101 13 [1,0,4,0,6,11,9,7,12,8,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step188643 : Forces 13 101 12 [1,0,4,0,6,11,9,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step276247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276248⟩, True.intro⟩, step276249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188644 : Forces 13 101 12 [1,0,4,0,6,0,9,7,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step118396 : Forces 13 101 11 [1,0,4,0,6,0,9,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step188640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188641⟩, True.intro⟩, step188642⟩, True.intro⟩, step188643⟩, True.intro⟩, True.intro⟩, step188644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64200 : Forces 13 101 10 [1,0,4,0,6,0,9,7,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step118396
  decide +kernel

theorem step64201 : Forces 13 101 10 [1,0,4,0,6,0,0,7,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30321 : Forces 13 101 9 [1,0,4,0,6,0,0,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step64196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64197⟩, True.intro⟩, step64198⟩, True.intro⟩, step64199⟩, step64200⟩, True.intro⟩, step64201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13954 : Forces 13 101 8 [1,0,4,0,6,0,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30316⟩, True.intro⟩, step30317⟩, True.intro⟩, step30318⟩, step30319⟩, True.intro⟩, step30320⟩, step30321⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
