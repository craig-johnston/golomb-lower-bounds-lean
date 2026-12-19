import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35482 : Forces 13 101 9 [1,4,0,0,3,6,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step35483 : Forces 13 101 9 [1,4,8,0,3,6,0,0,0,7,0,2] [] Required := by
  refine priced 80 [(4,p 0x64c5a8cb2a92730939478c41862083102),(2,p 0x64c5a8caa990730839478c41862083102),(1,p 0x64c5a8aa288e73073942908),(16,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step35484 : Forces 13 101 9 [1,4,0,8,3,6,0,0,0,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step35485 : Forces 13 101 9 [1,4,0,0,3,6,8,0,0,7,0,2] [] Required := by
  refine priced 10002 [(351,p 0x64c5a8cb2620e29061482913c718838c2),(789,p 0x3262d4553210710830d1c318818c2),(790,p 0x64c5a8a90840b1c318818c2),(88,p 0x62d64c84202108)] ?_
  decide +kernel

theorem step135323 : Forces 13 101 11 [1,4,0,0,3,6,0,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step211955 : Forces 13 101 12 [1,4,10,0,3,6,0,8,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step211956 : Forces 13 101 12 [1,4,10,11,3,6,0,8,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step211957 : Forces 13 101 12 [1,4,10,0,3,6,11,8,0,7,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step211958 : Forces 13 101 12 [1,4,10,0,3,6,0,8,11,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step304591 : Forces 13 101 13 [1,4,10,0,3,6,0,8,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step304592 : Forces 13 101 13 [1,4,10,12,3,6,0,8,0,7,11,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step304593 : Forces 13 101 13 [1,4,10,0,3,6,12,8,0,7,11,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step304594 : Forces 13 101 13 [1,4,10,0,3,6,0,8,12,7,11,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step211959 : Forces 13 101 12 [1,4,10,0,3,6,0,8,0,7,11,2] [] Required := by
  refine splitGap ?_ step304591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304592⟩, True.intro⟩, True.intro⟩, step304593⟩, True.intro⟩, step304594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135324 : Forces 13 101 11 [1,4,10,0,3,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step211955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step211956⟩, True.intro⟩, True.intro⟩, step211957⟩, True.intro⟩, step211958⟩, True.intro⟩, step211959⟩, True.intro⟩
  decide +kernel

theorem step135325 : Forces 13 101 11 [1,4,0,10,3,6,0,8,0,7,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step135326 : Forces 13 101 11 [1,4,0,0,3,6,10,8,0,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e292614929134618830c2),(769,p 0x64c5a8a92940d24318818c2),(769,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step211960 : Forces 13 101 12 [1,4,0,0,3,6,0,8,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step211961 : Forces 13 101 12 [1,4,11,0,3,6,0,8,10,7,0,2] [] Required := by
  refine priced 28 [(2,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0x64c5a888e73073942908)] ?_
  decide +kernel

theorem step211962 : Forces 13 101 12 [1,4,0,11,3,6,0,8,10,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0x19316a18b48c5a0a94730939441c834618830c2),(166,p 0x19316a18b48c5a0990730839439c834618830c2)] ?_
  decide +kernel

theorem step211963 : Forces 13 101 12 [1,4,0,0,3,6,11,8,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step211964 : Forces 13 101 12 [1,4,0,0,3,6,0,8,10,7,11,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step135327 : Forces 13 101 11 [1,4,0,0,3,6,0,8,10,7,0,2] [] Required := by
  refine splitGap ?_ step211960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211961⟩, step211962⟩, True.intro⟩, True.intro⟩, step211963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211964⟩, True.intro⟩
  decide +kernel

theorem step211965 : Forces 13 101 12 [1,4,0,0,3,6,0,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step377713 : Forces 13 101 14 [1,4,11,0,3,6,0,8,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step377714 : Forces 13 101 14 [1,4,11,13,3,6,0,8,0,7,10,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step377715 : Forces 13 101 14 [1,4,11,0,3,6,13,8,0,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step418570 : Forces 13 101 15 [1,4,11,0,3,6,0,8,13,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step418571 : Forces 13 101 15 [1,4,11,14,3,6,0,8,13,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step418572 : Forces 13 101 15 [1,4,11,0,3,6,14,8,13,7,10,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step377716 : Forces 13 101 14 [1,4,11,0,3,6,0,8,13,7,10,2] [] Required := by
  refine splitGap ?_ step418570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418571⟩, True.intro⟩, True.intro⟩, step418572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304595 : Forces 13 101 13 [1,4,11,0,3,6,0,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step377713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377714⟩, True.intro⟩, True.intro⟩, step377715⟩, True.intro⟩, step377716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211966 : Forces 13 101 12 [1,4,11,0,3,6,0,8,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step304595
  decide +kernel

theorem step211967 : Forces 13 101 12 [1,4,0,11,3,6,0,8,0,7,10,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0a94730939441c834618830c2),(435,p 0x64c4a0a92730839441c834618830c2),(218,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step211968 : Forces 13 101 12 [1,4,0,0,3,6,11,8,0,7,10,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step211969 : Forces 13 101 12 [1,4,0,0,3,6,0,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step135328 : Forces 13 101 11 [1,4,0,0,3,6,0,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step211965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211966⟩, step211967⟩, True.intro⟩, True.intro⟩, step211968⟩, True.intro⟩, step211969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75420 : Forces 13 101 10 [1,4,0,0,3,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step135323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135324⟩, step135325⟩, True.intro⟩, True.intro⟩, step135326⟩, True.intro⟩, step135327⟩, True.intro⟩, step135328⟩, True.intro⟩
  decide +kernel

theorem step35486 : Forces 13 101 9 [1,4,0,0,3,6,0,8,0,7,0,2] [] Required := by
  refine advance 4 6 ?_ step75420
  decide +kernel

theorem step135329 : Forces 13 101 11 [1,4,0,0,3,6,0,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step135330 : Forces 13 101 11 [1,4,10,0,3,6,0,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step135331 : Forces 13 101 11 [1,4,0,10,3,6,0,0,8,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d4316932a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step135332 : Forces 13 101 11 [1,4,0,0,3,6,10,0,8,7,0,2] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316932520e290612828f34618830c2),(769,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step211970 : Forces 13 101 12 [1,4,0,0,3,6,0,10,8,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step211971 : Forces 13 101 12 [1,4,11,0,3,6,0,10,8,7,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step211972 : Forces 13 101 12 [1,4,0,11,3,6,0,10,8,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0x19316a18b48c5a0a94730939441c834618830c2),(166,p 0x19316a18b48c5a0990730839439c834618830c2)] ?_
  decide +kernel

theorem step211973 : Forces 13 101 12 [1,4,0,0,3,6,11,10,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step211974 : Forces 13 101 12 [1,4,0,0,3,6,0,10,8,7,11,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step135333 : Forces 13 101 11 [1,4,0,0,3,6,0,10,8,7,0,2] [] Required := by
  refine splitGap ?_ step211970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211971⟩, step211972⟩, True.intro⟩, True.intro⟩, step211973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211974⟩, True.intro⟩
  decide +kernel

theorem step211975 : Forces 13 101 12 [1,4,0,0,3,6,0,0,8,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step211976 : Forces 13 101 12 [1,4,11,0,3,6,0,0,8,7,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step211977 : Forces 13 101 12 [1,4,0,11,3,6,0,0,8,7,10,2] [] Required := by
  refine priced 10003 [(667,p 0x32a92730939439c834618830c2),(666,p 0x133c739839ca1c318818c2),(667,p 0x2239ce)] ?_
  decide +kernel

theorem step211978 : Forces 13 101 12 [1,4,0,0,3,6,11,0,8,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step211979 : Forces 13 101 12 [1,4,0,0,3,6,0,11,8,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step135334 : Forces 13 101 11 [1,4,0,0,3,6,0,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step211975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211976⟩, step211977⟩, True.intro⟩, True.intro⟩, step211978⟩, step211979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75421 : Forces 13 101 10 [1,4,0,0,3,6,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step135329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135330⟩, step135331⟩, True.intro⟩, True.intro⟩, step135332⟩, step135333⟩, True.intro⟩, True.intro⟩, step135334⟩, True.intro⟩
  decide +kernel

theorem step35487 : Forces 13 101 9 [1,4,0,0,3,6,0,0,8,7,0,2] [] Required := by
  refine advance 4 6 ?_ step75421
  decide +kernel

theorem step211980 : Forces 13 101 12 [1,4,0,0,3,6,0,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step211981 : Forces 13 101 12 [1,4,11,0,3,6,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step211982 : Forces 13 101 12 [1,4,0,11,3,6,0,0,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step211983 : Forces 13 101 12 [1,4,0,0,3,6,11,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step304596 : Forces 13 101 13 [1,4,0,0,3,6,0,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step304597 : Forces 13 101 13 [1,4,12,0,3,6,0,11,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304598 : Forces 13 101 13 [1,4,0,12,3,6,0,11,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304599 : Forces 13 101 13 [1,4,0,0,3,6,12,11,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step377717 : Forces 13 101 14 [1,4,0,0,3,6,0,11,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step377718 : Forces 13 101 14 [1,4,13,0,3,6,0,11,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step418573 : Forces 13 101 15 [1,4,0,13,3,6,0,11,12,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418574 : Forces 13 101 15 [1,4,14,13,3,6,0,11,12,7,8,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step418575 : Forces 13 101 15 [1,4,0,13,3,6,14,11,12,7,8,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step377719 : Forces 13 101 14 [1,4,0,13,3,6,0,11,12,7,8,2] [] Required := by
  refine splitGap ?_ step418573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377720 : Forces 13 101 14 [1,4,0,0,3,6,13,11,12,7,8,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step304600 : Forces 13 101 13 [1,4,0,0,3,6,0,11,12,7,8,2] [] Required := by
  refine splitGap ?_ step377717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377718⟩, step377719⟩, True.intro⟩, True.intro⟩, step377720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211984 : Forces 13 101 12 [1,4,0,0,3,6,0,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step304596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304597⟩, step304598⟩, True.intro⟩, True.intro⟩, step304599⟩, True.intro⟩, step304600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304601 : Forces 13 101 13 [1,4,0,0,3,6,0,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step304602 : Forces 13 101 13 [1,4,12,0,3,6,0,0,11,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304603 : Forces 13 101 13 [1,4,0,12,3,6,0,0,11,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304604 : Forces 13 101 13 [1,4,0,0,3,6,12,0,11,7,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step377721 : Forces 13 101 14 [1,4,0,0,3,6,0,12,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step377722 : Forces 13 101 14 [1,4,13,0,3,6,0,12,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step418576 : Forces 13 101 15 [1,4,0,13,3,6,0,12,11,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418577 : Forces 13 101 15 [1,4,14,13,3,6,0,12,11,7,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step418578 : Forces 13 101 15 [1,4,0,13,3,6,14,12,11,7,8,2] [] Required := by
  refine collision 6 8 8 11 26 ?_
  decide +kernel

theorem step377723 : Forces 13 101 14 [1,4,0,13,3,6,0,12,11,7,8,2] [] Required := by
  refine splitGap ?_ step418576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377724 : Forces 13 101 14 [1,4,0,0,3,6,13,12,11,7,8,2] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step304605 : Forces 13 101 13 [1,4,0,0,3,6,0,12,11,7,8,2] [] Required := by
  refine splitGap ?_ step377721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377722⟩, step377723⟩, True.intro⟩, True.intro⟩, step377724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211985 : Forces 13 101 12 [1,4,0,0,3,6,0,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step304601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304602⟩, step304603⟩, True.intro⟩, True.intro⟩, step304604⟩, step304605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135335 : Forces 13 101 11 [1,4,0,0,3,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step211980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211981⟩, step211982⟩, True.intro⟩, True.intro⟩, step211983⟩, step211984⟩, step211985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75422 : Forces 13 101 10 [1,4,0,0,3,6,0,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step135335
  decide +kernel

theorem step35488 : Forces 13 101 9 [1,4,0,0,3,6,0,0,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step75422
  decide +kernel

theorem step15846 : Forces 13 101 8 [1,4,0,0,3,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step35482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35483⟩, step35484⟩, True.intro⟩, True.intro⟩, step35485⟩, step35486⟩, step35487⟩, True.intro⟩, step35488⟩, True.intro⟩
  decide +kernel

theorem step15847 : Forces 13 101 8 [1,4,0,0,3,6,0,0,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step15848 : Forces 13 101 8 [1,4,0,0,3,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step35489 : Forces 13 101 9 [1,4,7,0,3,0,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step35490 : Forces 13 101 9 [1,4,7,8,3,0,6,0,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step35491 : Forces 13 101 9 [1,4,7,0,3,8,6,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step75423 : Forces 13 101 10 [1,4,7,0,3,0,6,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step75424 : Forces 13 101 10 [1,4,7,9,3,0,6,8,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75425 : Forces 13 101 10 [1,4,7,0,3,9,6,8,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step75426 : Forces 13 101 10 [1,4,7,0,3,0,6,8,9,0,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x32c98a48a520528e4c831468a41852082902),(1111,p 0x64a528318c),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135336 : Forces 13 101 11 [1,4,7,0,3,0,6,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135337 : Forces 13 101 11 [1,4,7,10,3,0,6,8,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step135338 : Forces 13 101 11 [1,4,7,0,3,10,6,8,0,9,0,2] [] Required := by
  refine priced 9998 [(263,p 0xc98b519312814938949878c41862083102),(263,p 0xc98b519292814938949878c41862083102),(263,p 0xc98b519292814938949868c41862083102),(2369,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step135339 : Forces 13 101 11 [1,4,7,0,3,0,6,8,10,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a462d04c931468a41852082902)] ?_
  decide +kernel

theorem step135340 : Forces 13 101 11 [1,4,7,0,3,0,6,8,0,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75427 : Forces 13 101 10 [1,4,7,0,3,0,6,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step135336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135337⟩, True.intro⟩, step135338⟩, True.intro⟩, True.intro⟩, step135339⟩, True.intro⟩, step135340⟩, True.intro⟩
  decide +kernel

theorem step75428 : Forces 13 101 10 [1,4,7,0,3,0,6,8,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35492 : Forces 13 101 9 [1,4,7,0,3,0,6,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step75423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75424⟩, True.intro⟩, step75425⟩, True.intro⟩, True.intro⟩, step75426⟩, step75427⟩, step75428⟩, True.intro⟩
  decide +kernel

theorem step75429 : Forces 13 101 10 [1,4,7,0,3,0,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75430 : Forces 13 101 10 [1,4,7,9,3,0,6,0,8,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75431 : Forces 13 101 10 [1,4,7,0,3,9,6,0,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135341 : Forces 13 101 11 [1,4,7,0,3,0,6,9,8,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c52462904c831478a41852082902),(1,p 0xcb2629244731468841842082102),(1,p 0x3262943c63142908)] ?_
  decide +kernel

theorem step135342 : Forces 13 101 11 [1,4,7,10,3,0,6,9,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step135343 : Forces 13 101 11 [1,4,7,0,3,10,6,9,8,0,0,2] [] Required := by
  refine priced 10002 [(577,p 0x659314918a40a51c68c41862083102),(385,p 0x32c94a48a52058841842082102),(576,p 0x19294a122106),(1347,p 0x325294)] ?_
  decide +kernel

theorem step135344 : Forces 13 101 11 [1,4,7,0,3,0,6,9,8,10,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a462d04c931468a41852082902)] ?_
  decide +kernel

theorem step135345 : Forces 13 101 11 [1,4,7,0,3,0,6,9,8,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75432 : Forces 13 101 10 [1,4,7,0,3,0,6,9,8,0,0,2] [] Required := by
  refine splitGap ?_ step135341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135342⟩, True.intro⟩, step135343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135344⟩, step135345⟩, True.intro⟩
  decide +kernel

theorem step135346 : Forces 13 101 11 [1,4,7,0,3,0,6,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135347 : Forces 13 101 11 [1,4,7,10,3,0,6,0,8,9,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step135348 : Forces 13 101 11 [1,4,7,0,3,10,6,0,8,9,0,2] [] Required := by
  refine priced 9998 [(263,p 0x19316a18b499290712830841478c41862083102),(263,p 0x19316a18b495290712830841478c41862083102),(263,p 0x19316a18b495290712830841468c41862083102),(2369,p 0xc5ac4210)] ?_
  decide +kernel

theorem step135349 : Forces 13 101 11 [1,4,7,0,3,0,6,10,8,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a462d04c931468a41852082902)] ?_
  decide +kernel

theorem step135350 : Forces 13 101 11 [1,4,7,0,3,0,6,0,8,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75433 : Forces 13 101 10 [1,4,7,0,3,0,6,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step135346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135347⟩, True.intro⟩, step135348⟩, True.intro⟩, step135349⟩, True.intro⟩, True.intro⟩, step135350⟩, True.intro⟩
  decide +kernel

theorem step75434 : Forces 13 101 10 [1,4,7,0,3,0,6,0,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35493 : Forces 13 101 9 [1,4,7,0,3,0,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step75429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75430⟩, True.intro⟩, step75431⟩, True.intro⟩, step75432⟩, True.intro⟩, step75433⟩, step75434⟩, True.intro⟩
  decide +kernel

theorem step75435 : Forces 13 101 10 [1,4,7,0,3,0,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step75436 : Forces 13 101 10 [1,4,7,9,3,0,6,0,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75437 : Forces 13 101 10 [1,4,7,0,3,9,6,0,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135351 : Forces 13 101 11 [1,4,7,0,3,0,6,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135352 : Forces 13 101 11 [1,4,7,10,3,0,6,9,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step135353 : Forces 13 101 11 [1,4,7,0,3,10,6,9,0,8,0,2] [] Required := by
  refine priced 9998 [(263,p 0xc98b519312814938949878c41862083102),(263,p 0xc98b519292814938949878c41862083102),(263,p 0xc98b519292814938949868c41862083102),(2369,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step135354 : Forces 13 101 11 [1,4,7,0,3,0,6,9,10,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135355 : Forces 13 101 11 [1,4,7,0,3,0,6,9,0,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75438 : Forces 13 101 10 [1,4,7,0,3,0,6,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step135351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135352⟩, True.intro⟩, step135353⟩, True.intro⟩, True.intro⟩, step135354⟩, True.intro⟩, step135355⟩, True.intro⟩
  decide +kernel

theorem step135356 : Forces 13 101 11 [1,4,7,0,3,0,6,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135357 : Forces 13 101 11 [1,4,7,10,3,0,6,0,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step135358 : Forces 13 101 11 [1,4,7,0,3,10,6,0,9,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a18b495290712830941478c41852082902),(1,p 0x3262d44c841c2908),(3,p 0x18b5884202108)] ?_
  decide +kernel

theorem step135359 : Forces 13 101 11 [1,4,7,0,3,0,6,10,9,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135360 : Forces 13 101 11 [1,4,7,0,3,0,6,0,9,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75439 : Forces 13 101 10 [1,4,7,0,3,0,6,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step135356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135357⟩, True.intro⟩, step135358⟩, True.intro⟩, step135359⟩, True.intro⟩, True.intro⟩, step135360⟩, True.intro⟩
  decide +kernel

theorem step75440 : Forces 13 101 10 [1,4,7,0,3,0,6,0,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35494 : Forces 13 101 9 [1,4,7,0,3,0,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step75435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75436⟩, True.intro⟩, step75437⟩, True.intro⟩, step75438⟩, step75439⟩, True.intro⟩, step75440⟩, True.intro⟩
  decide +kernel

theorem step75441 : Forces 13 101 10 [1,4,7,0,3,0,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step75442 : Forces 13 101 10 [1,4,7,9,3,0,6,0,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75443 : Forces 13 101 10 [1,4,7,0,3,9,6,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step377725 : Forces 13 101 14 [1,4,7,0,3,0,6,9,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step377726 : Forces 13 101 14 [1,4,7,13,3,0,6,9,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step377727 : Forces 13 101 14 [1,4,7,0,3,13,6,9,0,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x5494a42908),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step418579 : Forces 13 101 15 [1,4,7,0,3,0,6,9,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418580 : Forces 13 101 15 [1,4,7,14,3,0,6,9,13,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step418581 : Forces 13 101 15 [1,4,7,0,3,14,6,9,13,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step418582 : Forces 13 101 15 [1,4,7,0,3,0,6,9,13,14,8,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step377728 : Forces 13 101 14 [1,4,7,0,3,0,6,9,13,0,8,2] [] Required := by
  refine splitGap ?_ step418579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418580⟩, True.intro⟩, step418581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418583 : Forces 13 101 15 [1,4,7,0,3,0,6,9,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step418584 : Forces 13 101 15 [1,4,7,14,3,0,6,9,0,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step418585 : Forces 13 101 15 [1,4,7,0,3,14,6,9,0,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step418586 : Forces 13 101 15 [1,4,7,0,3,0,6,9,14,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step377729 : Forces 13 101 14 [1,4,7,0,3,0,6,9,0,13,8,2] [] Required := by
  refine splitGap ?_ step418583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418584⟩, True.intro⟩, step418585⟩, True.intro⟩, True.intro⟩, step418586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304606 : Forces 13 101 13 [1,4,7,0,3,0,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step377725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377726⟩, True.intro⟩, step377727⟩, True.intro⟩, True.intro⟩, step377728⟩, step377729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211986 : Forces 13 101 12 [1,4,7,0,3,0,6,9,0,0,8,2] [] Required := by
  refine advance 0 3 ?_ step304606
  decide +kernel

theorem step135361 : Forces 13 101 11 [1,4,7,0,3,0,6,9,0,0,8,2] [] Required := by
  refine advance 1 3 ?_ step211986
  decide +kernel

theorem step75444 : Forces 13 101 10 [1,4,7,0,3,0,6,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135361
  decide +kernel

theorem step377730 : Forces 13 101 14 [1,4,7,0,3,0,6,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step377731 : Forces 13 101 14 [1,4,7,13,3,0,6,0,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step418587 : Forces 13 101 15 [1,4,7,0,3,13,6,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step418588 : Forces 13 101 15 [1,4,7,14,3,13,6,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438617 : Forces 13 101 16 [1,4,7,0,3,13,6,14,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438618 : Forces 13 101 16 [1,4,7,15,3,13,6,14,9,0,8,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step438619 : Forces 13 101 16 [1,4,7,0,3,13,6,14,9,15,8,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step418589 : Forces 13 101 15 [1,4,7,0,3,13,6,14,9,0,8,2] [] Required := by
  refine splitGap ?_ step438617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418590 : Forces 13 101 15 [1,4,7,0,3,13,6,0,9,14,8,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step377732 : Forces 13 101 14 [1,4,7,0,3,13,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step418587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418589⟩, True.intro⟩, step418590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418591 : Forces 13 101 15 [1,4,7,0,3,0,6,13,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418592 : Forces 13 101 15 [1,4,7,14,3,0,6,13,9,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step438620 : Forces 13 101 16 [1,4,7,0,3,14,6,13,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438621 : Forces 13 101 16 [1,4,7,15,3,14,6,13,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step438622 : Forces 13 101 16 [1,4,7,0,3,14,6,13,9,15,8,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step418593 : Forces 13 101 15 [1,4,7,0,3,14,6,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step438620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418594 : Forces 13 101 15 [1,4,7,0,3,0,6,13,9,14,8,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step377733 : Forces 13 101 14 [1,4,7,0,3,0,6,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step418591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418592⟩, True.intro⟩, step418593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418595 : Forces 13 101 15 [1,4,7,0,3,0,6,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step418596 : Forces 13 101 15 [1,4,7,14,3,0,6,0,9,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step418597 : Forces 13 101 15 [1,4,7,0,3,14,6,0,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step418598 : Forces 13 101 15 [1,4,7,0,3,0,6,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step377734 : Forces 13 101 14 [1,4,7,0,3,0,6,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step418595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418596⟩, True.intro⟩, step418597⟩, True.intro⟩, step418598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304607 : Forces 13 101 13 [1,4,7,0,3,0,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step377730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377731⟩, True.intro⟩, step377732⟩, True.intro⟩, step377733⟩, True.intro⟩, step377734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211987 : Forces 13 101 12 [1,4,7,0,3,0,6,0,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step304607
  decide +kernel

theorem step135362 : Forces 13 101 11 [1,4,7,0,3,0,6,0,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step211987
  decide +kernel

theorem step75445 : Forces 13 101 10 [1,4,7,0,3,0,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135362
  decide +kernel

theorem step377735 : Forces 13 101 14 [1,4,7,0,3,0,6,0,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step377736 : Forces 13 101 14 [1,4,7,13,3,0,6,0,0,9,8,2] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step377737 : Forces 13 101 14 [1,4,7,0,3,13,6,0,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step377738 : Forces 13 101 14 [1,4,7,0,3,0,6,13,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step418599 : Forces 13 101 15 [1,4,7,0,3,0,6,0,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step418600 : Forces 13 101 15 [1,4,7,14,3,0,6,0,13,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step418601 : Forces 13 101 15 [1,4,7,0,3,14,6,0,13,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step438623 : Forces 13 101 16 [1,4,7,0,3,0,6,14,13,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438624 : Forces 13 101 16 [1,4,7,15,3,0,6,14,13,9,8,2] [] Required := by
  refine collision 0 5 8 11 30 ?_
  decide +kernel

theorem step446714 : Forces 13 101 17 [1,4,7,0,3,15,6,14,13,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step446715 : Forces 13 101 17 [1,4,7,16,3,15,6,14,13,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step438625 : Forces 13 101 16 [1,4,7,0,3,15,6,14,13,9,8,2] [] Required := by
  refine splitGap ?_ step446714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418602 : Forces 13 101 15 [1,4,7,0,3,0,6,14,13,9,8,2] [] Required := by
  refine splitGap ?_ step438623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438624⟩, True.intro⟩, step438625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377739 : Forces 13 101 14 [1,4,7,0,3,0,6,0,13,9,8,2] [] Required := by
  refine splitGap ?_ step418599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418600⟩, True.intro⟩, step418601⟩, True.intro⟩, step418602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304608 : Forces 13 101 13 [1,4,7,0,3,0,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step377735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377736⟩, True.intro⟩, step377737⟩, True.intro⟩, step377738⟩, step377739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211988 : Forces 13 101 12 [1,4,7,0,3,0,6,0,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step304608
  decide +kernel

theorem step135363 : Forces 13 101 11 [1,4,7,0,3,0,6,0,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step211988
  decide +kernel

theorem step75446 : Forces 13 101 10 [1,4,7,0,3,0,6,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step135363
  decide +kernel

theorem step35495 : Forces 13 101 9 [1,4,7,0,3,0,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step75441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75442⟩, True.intro⟩, step75443⟩, True.intro⟩, step75444⟩, step75445⟩, step75446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15849 : Forces 13 101 8 [1,4,7,0,3,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step35489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35490⟩, True.intro⟩, step35491⟩, True.intro⟩, step35492⟩, step35493⟩, step35494⟩, step35495⟩, True.intro⟩
  decide +kernel

theorem step15850 : Forces 13 101 8 [1,4,0,7,3,0,6,0,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e44831439882c518828c2),(1,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step35496 : Forces 13 101 9 [1,4,0,0,3,7,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step35497 : Forces 13 101 9 [1,4,8,0,3,7,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step35498 : Forces 13 101 9 [1,4,0,8,3,7,6,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6596552907128309414420844718838c2),(2,p 0x32baa4210),(2,p 0x32aa64210)] ?_
  decide +kernel

theorem step35499 : Forces 13 101 9 [1,4,0,0,3,7,6,8,0,0,0,2] [] Required := by
  refine priced 9996 [(166,p 0x65964c4a0624e312618929544818840c2),(41,p 0x65964c4a0624e292614929344818840c2),(166,p 0x65964c4a0624e29261492933c618830c2),(83,p 0x19653252812938d1c318818c2),(1204,p 0xcb2992940b1c318818c2),(83,p 0xcaa992940b1c318818c2)] ?_
  decide +kernel

theorem step75447 : Forces 13 101 10 [1,4,0,0,3,7,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step75448 : Forces 13 101 10 [1,4,9,0,3,7,6,0,8,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step75449 : Forces 13 101 10 [1,4,0,9,3,7,6,0,8,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x1964c524a928389418420a2c518820c2),(715,p 0xcb262924c941c420c24418820c2),(714,p 0x64a5284210)] ?_
  decide +kernel

theorem step75450 : Forces 13 101 10 [1,4,0,0,3,7,6,9,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step75451 : Forces 13 101 10 [1,4,0,0,3,7,6,0,8,9,0,2] [] Required := by
  refine priced 5001 [(36,p 0x3262d4316932620e29061482933c718838c2),(109,p 0x3262d4316932520e29061282913c718838c2),(616,p 0x64c5a8990838d1c318818c2),(326,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step304609 : Forces 13 101 13 [1,4,0,0,3,7,6,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step304610 : Forces 13 101 13 [1,4,12,0,3,7,6,0,8,0,9,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step304611 : Forces 13 101 13 [1,4,0,12,3,7,6,0,8,0,9,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a4992907128309414420834618830c2),(166,p 0x64c524a928389418420a34618830c2)] ?_
  decide +kernel

theorem step304612 : Forces 13 101 13 [1,4,0,0,3,7,6,12,8,0,9,2] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520628e294614a2913c618830c2),(555,p 0xc94a48d1c318818c2)] ?_
  decide +kernel

theorem step418603 : Forces 13 101 15 [1,4,0,0,3,7,6,0,8,12,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step418604 : Forces 13 101 15 [1,4,14,0,3,7,6,0,8,12,9,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2908)] ?_
  decide +kernel

theorem step438626 : Forces 13 101 16 [1,4,0,14,3,7,6,0,8,12,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step438627 : Forces 13 101 16 [1,4,15,14,3,7,6,0,8,12,9,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step438628 : Forces 13 101 16 [1,4,0,14,3,7,6,15,8,12,9,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step418605 : Forces 13 101 15 [1,4,0,14,3,7,6,0,8,12,9,2] [] Required := by
  refine splitGap ?_ step438626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418606 : Forces 13 101 15 [1,4,0,0,3,7,6,14,8,12,9,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step377740 : Forces 13 101 14 [1,4,0,0,3,7,6,0,8,12,9,2] [] Required := by
  refine splitGap ?_ step418603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418604⟩, step418605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304613 : Forces 13 101 13 [1,4,0,0,3,7,6,0,8,12,9,2] [] Required := by
  refine advance 5 7 ?_ step377740
  decide +kernel

theorem step211989 : Forces 13 101 12 [1,4,0,0,3,7,6,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step304609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304610⟩, step304611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304612⟩, True.intro⟩, step304613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135364 : Forces 13 101 11 [1,4,0,0,3,7,6,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step211989
  decide +kernel

theorem step75452 : Forces 13 101 10 [1,4,0,0,3,7,6,0,8,0,9,2] [] Required := by
  refine advance 4 6 ?_ step135364
  decide +kernel

theorem step35500 : Forces 13 101 9 [1,4,0,0,3,7,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step75447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75448⟩, step75449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75450⟩, True.intro⟩, step75451⟩, step75452⟩, True.intro⟩
  decide +kernel

theorem step35501 : Forces 13 101 9 [1,4,0,0,3,7,6,0,0,8,0,2] [] Required := by
  refine priced 10002 [(351,p 0x64c5a8cb2620e29061482913c718838c2),(789,p 0x3262d4553210710830d1c318818c2),(790,p 0x64c5a8a90840b1c318818c2),(88,p 0x62d64c84202108)] ?_
  decide +kernel

theorem step35502 : Forces 13 101 9 [1,4,0,0,3,7,6,0,0,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step15851 : Forces 13 101 8 [1,4,0,0,3,7,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step35496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35497⟩, step35498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35499⟩, step35500⟩, step35501⟩, step35502⟩, True.intro⟩
  decide +kernel

end Pure13L101
