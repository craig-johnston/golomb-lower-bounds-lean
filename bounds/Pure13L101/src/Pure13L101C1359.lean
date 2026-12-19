import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step142343 : Forces 13 101 11 [1,4,0,0,7,0,0,3,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step220384 : Forces 13 101 12 [1,4,10,0,7,0,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step384187 : Forces 13 101 14 [1,4,10,11,7,0,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step384188 : Forces 13 101 14 [1,4,10,11,7,13,0,3,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step384189 : Forces 13 101 14 [1,4,10,11,7,0,13,3,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step384190 : Forces 13 101 14 [1,4,10,11,7,0,0,3,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313609 : Forces 13 101 13 [1,4,10,11,7,0,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384188⟩, step384189⟩, True.intro⟩, True.intro⟩, step384190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220385 : Forces 13 101 12 [1,4,10,11,7,0,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313609
  decide +kernel

theorem step384191 : Forces 13 101 14 [1,4,10,0,7,11,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447618 : Forces 13 101 17 [1,4,10,13,7,11,0,3,9,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447619 : Forces 13 101 17 [1,4,10,13,7,11,16,3,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step447620 : Forces 13 101 17 [1,4,10,13,7,11,0,3,9,16,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step440184 : Forces 13 101 16 [1,4,10,13,7,11,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step447618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447619⟩, True.intro⟩, True.intro⟩, step447620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422087 : Forces 13 101 15 [1,4,10,13,7,11,0,3,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440184
  decide +kernel

theorem step384192 : Forces 13 101 14 [1,4,10,13,7,11,0,3,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step422087
  decide +kernel

theorem step384193 : Forces 13 101 14 [1,4,10,0,7,11,13,3,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step447621 : Forces 13 101 17 [1,4,10,0,7,11,0,3,9,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447622 : Forces 13 101 17 [1,4,10,16,7,11,0,3,9,13,6,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step447623 : Forces 13 101 17 [1,4,10,0,7,11,16,3,9,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step440185 : Forces 13 101 16 [1,4,10,0,7,11,0,3,9,13,6,2] [] Required := by
  refine splitGap ?_ step447621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447622⟩, True.intro⟩, True.intro⟩, step447623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422088 : Forces 13 101 15 [1,4,10,0,7,11,0,3,9,13,6,2] [] Required := by
  refine advance 0 3 ?_ step440185
  decide +kernel

theorem step384194 : Forces 13 101 14 [1,4,10,0,7,11,0,3,9,13,6,2] [] Required := by
  refine advance 1 3 ?_ step422088
  decide +kernel

theorem step313610 : Forces 13 101 13 [1,4,10,0,7,11,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384192⟩, True.intro⟩, True.intro⟩, step384193⟩, True.intro⟩, True.intro⟩, step384194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220386 : Forces 13 101 12 [1,4,10,0,7,11,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313610
  decide +kernel

theorem step220387 : Forces 13 101 12 [1,4,10,0,7,0,11,3,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step220388 : Forces 13 101 12 [1,4,10,0,7,0,0,3,9,11,6,2] [] Required := by
  refine priced 5 [(1,p 0x1344631458841842082102),(1,p 0x318c)] ?_
  decide +kernel

theorem step142344 : Forces 13 101 11 [1,4,10,0,7,0,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220385⟩, True.intro⟩, step220386⟩, step220387⟩, True.intro⟩, True.intro⟩, step220388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220389 : Forces 13 101 12 [1,4,0,10,7,0,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step384195 : Forces 13 101 14 [1,4,11,10,7,0,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step422089 : Forces 13 101 15 [1,4,11,10,7,13,0,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422090 : Forces 13 101 15 [1,4,11,10,7,13,14,3,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step422091 : Forces 13 101 15 [1,4,11,10,7,13,0,3,9,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step384196 : Forces 13 101 14 [1,4,11,10,7,13,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422090⟩, True.intro⟩, True.intro⟩, step422091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384197 : Forces 13 101 14 [1,4,11,10,7,0,13,3,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step384198 : Forces 13 101 14 [1,4,11,10,7,0,0,3,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313611 : Forces 13 101 13 [1,4,11,10,7,0,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384196⟩, step384197⟩, True.intro⟩, True.intro⟩, step384198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220390 : Forces 13 101 12 [1,4,11,10,7,0,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313611
  decide +kernel

theorem step384199 : Forces 13 101 14 [1,4,0,10,7,11,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step384200 : Forces 13 101 14 [1,4,13,10,7,11,0,3,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step422092 : Forces 13 101 15 [1,4,0,10,7,11,13,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422093 : Forces 13 101 15 [1,4,14,10,7,11,13,3,9,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step422094 : Forces 13 101 15 [1,4,0,10,7,11,13,3,9,14,6,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step384201 : Forces 13 101 14 [1,4,0,10,7,11,13,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384202 : Forces 13 101 14 [1,4,0,10,7,11,0,3,9,13,6,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step313612 : Forces 13 101 13 [1,4,0,10,7,11,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384201⟩, True.intro⟩, True.intro⟩, step384202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220391 : Forces 13 101 12 [1,4,0,10,7,11,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313612
  decide +kernel

theorem step384203 : Forces 13 101 14 [1,4,0,10,7,0,11,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step384204 : Forces 13 101 14 [1,4,13,10,7,0,11,3,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step440186 : Forces 13 101 16 [1,4,0,10,7,13,11,3,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440187 : Forces 13 101 16 [1,4,15,10,7,13,11,3,9,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step440188 : Forces 13 101 16 [1,4,0,10,7,13,11,3,9,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step422095 : Forces 13 101 15 [1,4,0,10,7,13,11,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step440186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384205 : Forces 13 101 14 [1,4,0,10,7,13,11,3,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step422095
  decide +kernel

theorem step384206 : Forces 13 101 14 [1,4,0,10,7,0,11,3,9,13,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step313613 : Forces 13 101 13 [1,4,0,10,7,0,11,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384204⟩, True.intro⟩, True.intro⟩, step384205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220392 : Forces 13 101 12 [1,4,0,10,7,0,11,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313613
  decide +kernel

theorem step220393 : Forces 13 101 12 [1,4,0,10,7,0,0,3,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step142345 : Forces 13 101 11 [1,4,0,10,7,0,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220390⟩, True.intro⟩, True.intro⟩, step220391⟩, step220392⟩, True.intro⟩, True.intro⟩, step220393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220394 : Forces 13 101 12 [1,4,0,0,7,10,0,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step384207 : Forces 13 101 14 [1,4,11,0,7,10,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422096 : Forces 13 101 15 [1,4,11,13,7,10,0,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422097 : Forces 13 101 15 [1,4,11,13,7,10,14,3,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step422098 : Forces 13 101 15 [1,4,11,13,7,10,0,3,9,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step384208 : Forces 13 101 14 [1,4,11,13,7,10,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422097⟩, True.intro⟩, True.intro⟩, step422098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384209 : Forces 13 101 14 [1,4,11,0,7,10,13,3,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step422099 : Forces 13 101 15 [1,4,11,0,7,10,0,3,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step422100 : Forces 13 101 15 [1,4,11,14,7,10,0,3,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step422101 : Forces 13 101 15 [1,4,11,0,7,10,14,3,9,13,6,2] [] Required := by
  refine collision 4 7 7 11 31 ?_
  decide +kernel

theorem step384210 : Forces 13 101 14 [1,4,11,0,7,10,0,3,9,13,6,2] [] Required := by
  refine splitGap ?_ step422099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422100⟩, True.intro⟩, True.intro⟩, step422101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313614 : Forces 13 101 13 [1,4,11,0,7,10,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384208⟩, True.intro⟩, True.intro⟩, step384209⟩, True.intro⟩, True.intro⟩, step384210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220395 : Forces 13 101 12 [1,4,11,0,7,10,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313614
  decide +kernel

theorem step384211 : Forces 13 101 14 [1,4,0,11,7,10,0,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step384212 : Forces 13 101 14 [1,4,13,11,7,10,0,3,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step422102 : Forces 13 101 15 [1,4,0,11,7,10,13,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422103 : Forces 13 101 15 [1,4,14,11,7,10,13,3,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step422104 : Forces 13 101 15 [1,4,0,11,7,10,13,3,9,14,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step384213 : Forces 13 101 14 [1,4,0,11,7,10,13,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384214 : Forces 13 101 14 [1,4,0,11,7,10,0,3,9,13,6,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step313615 : Forces 13 101 13 [1,4,0,11,7,10,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384213⟩, True.intro⟩, True.intro⟩, step384214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220396 : Forces 13 101 12 [1,4,0,11,7,10,0,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313615
  decide +kernel

theorem step384215 : Forces 13 101 14 [1,4,0,0,7,10,11,3,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step384216 : Forces 13 101 14 [1,4,13,0,7,10,11,3,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step440189 : Forces 13 101 16 [1,4,0,13,7,10,11,3,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440190 : Forces 13 101 16 [1,4,15,13,7,10,11,3,9,0,6,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step440191 : Forces 13 101 16 [1,4,0,13,7,10,11,3,9,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step422105 : Forces 13 101 15 [1,4,0,13,7,10,11,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step440189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384217 : Forces 13 101 14 [1,4,0,13,7,10,11,3,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step422105
  decide +kernel

theorem step384218 : Forces 13 101 14 [1,4,0,0,7,10,11,3,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step313616 : Forces 13 101 13 [1,4,0,0,7,10,11,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step384215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384216⟩, step384217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220397 : Forces 13 101 12 [1,4,0,0,7,10,11,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313616
  decide +kernel

theorem step220398 : Forces 13 101 12 [1,4,0,0,7,10,0,3,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step142346 : Forces 13 101 11 [1,4,0,0,7,10,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220395⟩, step220396⟩, True.intro⟩, True.intro⟩, step220397⟩, True.intro⟩, True.intro⟩, step220398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220399 : Forces 13 101 12 [1,4,0,0,7,0,10,3,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step220400 : Forces 13 101 12 [1,4,11,0,7,0,10,3,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step422106 : Forces 13 101 15 [1,4,0,11,7,0,10,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step422107 : Forces 13 101 15 [1,4,14,11,7,0,10,3,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440192 : Forces 13 101 16 [1,4,0,11,7,14,10,3,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440193 : Forces 13 101 16 [1,4,15,11,7,14,10,3,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step440194 : Forces 13 101 16 [1,4,0,11,7,14,10,3,9,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step422108 : Forces 13 101 15 [1,4,0,11,7,14,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step440192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422109 : Forces 13 101 15 [1,4,0,11,7,0,10,3,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384219 : Forces 13 101 14 [1,4,0,11,7,0,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422107⟩, True.intro⟩, True.intro⟩, step422108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313617 : Forces 13 101 13 [1,4,0,11,7,0,10,3,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384219
  decide +kernel

theorem step220401 : Forces 13 101 12 [1,4,0,11,7,0,10,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313617
  decide +kernel

theorem step422110 : Forces 13 101 15 [1,4,0,0,7,11,10,3,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step422111 : Forces 13 101 15 [1,4,14,0,7,11,10,3,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step422112 : Forces 13 101 15 [1,4,0,14,7,11,10,3,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step422113 : Forces 13 101 15 [1,4,0,0,7,11,10,3,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384220 : Forces 13 101 14 [1,4,0,0,7,11,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step422110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422111⟩, step422112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313618 : Forces 13 101 13 [1,4,0,0,7,11,10,3,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384220
  decide +kernel

theorem step220402 : Forces 13 101 12 [1,4,0,0,7,11,10,3,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step313618
  decide +kernel

theorem step220403 : Forces 13 101 12 [1,4,0,0,7,0,10,3,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142347 : Forces 13 101 11 [1,4,0,0,7,0,10,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step220399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220400⟩, step220401⟩, True.intro⟩, step220402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142348 : Forces 13 101 11 [1,4,0,0,7,0,0,3,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step81574 : Forces 13 101 10 [1,4,0,0,7,0,0,3,9,0,6,2] [] Required := by
  refine splitGap ?_ step142343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142344⟩, step142345⟩, True.intro⟩, step142346⟩, step142347⟩, True.intro⟩, True.intro⟩, step142348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142349 : Forces 13 101 11 [1,4,0,0,7,0,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step142350 : Forces 13 101 11 [1,4,10,0,7,0,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step142351 : Forces 13 101 11 [1,4,0,10,7,0,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step142352 : Forces 13 101 11 [1,4,0,0,7,10,0,3,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step220404 : Forces 13 101 12 [1,4,0,0,7,0,10,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220405 : Forces 13 101 12 [1,4,11,0,7,0,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step313619 : Forces 13 101 13 [1,4,0,11,7,0,10,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313620 : Forces 13 101 13 [1,4,12,11,7,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step422114 : Forces 13 101 15 [1,4,0,11,7,12,10,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422115 : Forces 13 101 15 [1,4,14,11,7,12,10,3,0,9,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step422116 : Forces 13 101 15 [1,4,0,11,7,12,10,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384221 : Forces 13 101 14 [1,4,0,11,7,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step422114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313621 : Forces 13 101 13 [1,4,0,11,7,12,10,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step384221
  decide +kernel

theorem step313622 : Forces 13 101 13 [1,4,0,11,7,0,10,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220406 : Forces 13 101 12 [1,4,0,11,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313620⟩, True.intro⟩, True.intro⟩, step313621⟩, True.intro⟩, True.intro⟩, step313622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313623 : Forces 13 101 13 [1,4,0,0,7,11,10,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step313624 : Forces 13 101 13 [1,4,12,0,7,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step422117 : Forces 13 101 15 [1,4,0,12,7,11,10,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422118 : Forces 13 101 15 [1,4,14,12,7,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step422119 : Forces 13 101 15 [1,4,0,12,7,11,10,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384222 : Forces 13 101 14 [1,4,0,12,7,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step422117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313625 : Forces 13 101 13 [1,4,0,12,7,11,10,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step384222
  decide +kernel

theorem step313626 : Forces 13 101 13 [1,4,0,0,7,11,10,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220407 : Forces 13 101 12 [1,4,0,0,7,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313624⟩, step313625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220408 : Forces 13 101 12 [1,4,0,0,7,0,10,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142353 : Forces 13 101 11 [1,4,0,0,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step220404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220405⟩, step220406⟩, True.intro⟩, step220407⟩, True.intro⟩, True.intro⟩, step220408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142354 : Forces 13 101 11 [1,4,0,0,7,0,0,3,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step81575 : Forces 13 101 10 [1,4,0,0,7,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step142349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142350⟩, step142351⟩, True.intro⟩, step142352⟩, step142353⟩, True.intro⟩, step142354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81576 : Forces 13 101 10 [1,4,0,0,0,7,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step142355 : Forces 13 101 11 [1,4,9,0,0,7,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step220409 : Forces 13 101 12 [1,4,9,10,0,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step313627 : Forces 13 101 13 [1,4,9,10,11,7,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step313628 : Forces 13 101 13 [1,4,9,10,11,7,12,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step313629 : Forces 13 101 13 [1,4,9,10,11,7,0,3,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step313630 : Forces 13 101 13 [1,4,9,10,11,7,0,3,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step220410 : Forces 13 101 12 [1,4,9,10,11,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313628⟩, True.intro⟩, step313629⟩, step313630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220411 : Forces 13 101 12 [1,4,9,10,0,7,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step220412 : Forces 13 101 12 [1,4,9,10,0,7,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step220413 : Forces 13 101 12 [1,4,9,10,0,7,0,3,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step142356 : Forces 13 101 11 [1,4,9,10,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220410⟩, True.intro⟩, step220411⟩, True.intro⟩, step220412⟩, step220413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220414 : Forces 13 101 12 [1,4,9,0,10,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step313631 : Forces 13 101 13 [1,4,9,11,10,7,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step313632 : Forces 13 101 13 [1,4,9,11,10,7,12,3,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x195494a04a4e)] ?_
  decide +kernel

theorem step313633 : Forces 13 101 13 [1,4,9,11,10,7,0,3,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step313634 : Forces 13 101 13 [1,4,9,11,10,7,0,3,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step220415 : Forces 13 101 12 [1,4,9,11,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313632⟩, True.intro⟩, step313633⟩, step313634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220416 : Forces 13 101 12 [1,4,9,0,10,7,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step220417 : Forces 13 101 12 [1,4,9,0,10,7,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step220418 : Forces 13 101 12 [1,4,9,0,10,7,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step142357 : Forces 13 101 11 [1,4,9,0,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220415⟩, True.intro⟩, True.intro⟩, step220416⟩, True.intro⟩, step220417⟩, step220418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142358 : Forces 13 101 11 [1,4,9,0,0,7,10,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142359 : Forces 13 101 11 [1,4,9,0,0,7,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step220419 : Forces 13 101 12 [1,4,9,0,0,7,0,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step313635 : Forces 13 101 13 [1,4,9,11,0,7,0,3,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step440195 : Forces 13 101 16 [1,4,9,11,12,7,0,3,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440196 : Forces 13 101 16 [1,4,9,11,12,7,15,3,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step440197 : Forces 13 101 16 [1,4,9,11,12,7,0,3,15,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step422120 : Forces 13 101 15 [1,4,9,11,12,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step440195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440196⟩, True.intro⟩, step440197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384223 : Forces 13 101 14 [1,4,9,11,12,7,0,3,0,10,6,2] [] Required := by
  refine advance 0 3 ?_ step422120
  decide +kernel

theorem step313636 : Forces 13 101 13 [1,4,9,11,12,7,0,3,0,10,6,2] [] Required := by
  refine advance 1 3 ?_ step384223
  decide +kernel

theorem step313637 : Forces 13 101 13 [1,4,9,11,0,7,12,3,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step313638 : Forces 13 101 13 [1,4,9,11,0,7,0,3,12,10,6,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step220420 : Forces 13 101 12 [1,4,9,11,0,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step313635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313636⟩, True.intro⟩, step313637⟩, True.intro⟩, step313638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220421 : Forces 13 101 12 [1,4,9,0,11,7,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step220422 : Forces 13 101 12 [1,4,9,0,0,7,11,3,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step220423 : Forces 13 101 12 [1,4,9,0,0,7,0,3,11,10,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step142360 : Forces 13 101 11 [1,4,9,0,0,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step220419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220420⟩, step220421⟩, True.intro⟩, step220422⟩, True.intro⟩, step220423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81577 : Forces 13 101 10 [1,4,9,0,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142356⟩, step142357⟩, True.intro⟩, step142358⟩, True.intro⟩, step142359⟩, step142360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142361 : Forces 13 101 11 [1,4,0,9,0,7,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220424 : Forces 13 101 12 [1,4,10,9,0,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step313639 : Forces 13 101 13 [1,4,10,9,11,7,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step313640 : Forces 13 101 13 [1,4,10,9,11,7,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step313641 : Forces 13 101 13 [1,4,10,9,11,7,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step313642 : Forces 13 101 13 [1,4,10,9,11,7,0,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step220425 : Forces 13 101 12 [1,4,10,9,11,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313640⟩, True.intro⟩, step313641⟩, step313642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220426 : Forces 13 101 12 [1,4,10,9,0,7,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step220427 : Forces 13 101 12 [1,4,10,9,0,7,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step220428 : Forces 13 101 12 [1,4,10,9,0,7,0,3,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step142362 : Forces 13 101 11 [1,4,10,9,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220425⟩, True.intro⟩, step220426⟩, True.intro⟩, step220427⟩, step220428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220429 : Forces 13 101 12 [1,4,0,9,10,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313643 : Forces 13 101 13 [1,4,11,9,10,7,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step313644 : Forces 13 101 13 [1,4,11,9,10,7,12,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313645 : Forces 13 101 13 [1,4,11,9,10,7,0,3,12,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step313646 : Forces 13 101 13 [1,4,11,9,10,7,0,3,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step220430 : Forces 13 101 12 [1,4,11,9,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313644⟩, True.intro⟩, step313645⟩, step313646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313647 : Forces 13 101 13 [1,4,0,9,10,7,11,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313648 : Forces 13 101 13 [1,4,12,9,10,7,11,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step313649 : Forces 13 101 13 [1,4,0,9,10,7,11,3,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313650 : Forces 13 101 13 [1,4,0,9,10,7,11,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step220431 : Forces 13 101 12 [1,4,0,9,10,7,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313649⟩, step313650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313651 : Forces 13 101 13 [1,4,0,9,10,7,0,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313652 : Forces 13 101 13 [1,4,12,9,10,7,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step313653 : Forces 13 101 13 [1,4,0,9,10,7,12,3,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313654 : Forces 13 101 13 [1,4,0,9,10,7,0,3,11,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step220432 : Forces 13 101 12 [1,4,0,9,10,7,0,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313653⟩, True.intro⟩, True.intro⟩, step313654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220433 : Forces 13 101 12 [1,4,0,9,10,7,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step142363 : Forces 13 101 11 [1,4,0,9,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220431⟩, True.intro⟩, step220432⟩, step220433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220434 : Forces 13 101 12 [1,4,0,9,0,7,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220435 : Forces 13 101 12 [1,4,11,9,0,7,10,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step220436 : Forces 13 101 12 [1,4,0,9,11,7,10,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step313655 : Forces 13 101 13 [1,4,0,9,0,7,10,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step313656 : Forces 13 101 13 [1,4,12,9,0,7,10,3,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step440198 : Forces 13 101 16 [1,4,0,9,12,7,10,3,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440199 : Forces 13 101 16 [1,4,15,9,12,7,10,3,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step440200 : Forces 13 101 16 [1,4,0,9,12,7,10,3,11,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step422121 : Forces 13 101 15 [1,4,0,9,12,7,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step440198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384224 : Forces 13 101 14 [1,4,0,9,12,7,10,3,11,0,6,2] [] Required := by
  refine advance 7 9 ?_ step422121
  decide +kernel

theorem step313657 : Forces 13 101 13 [1,4,0,9,12,7,10,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384224
  decide +kernel

theorem step313658 : Forces 13 101 13 [1,4,0,9,0,7,10,3,11,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step220437 : Forces 13 101 12 [1,4,0,9,0,7,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313656⟩, True.intro⟩, step313657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220438 : Forces 13 101 12 [1,4,0,9,0,7,10,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step142364 : Forces 13 101 11 [1,4,0,9,0,7,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220435⟩, True.intro⟩, step220436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220437⟩, step220438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220439 : Forces 13 101 12 [1,4,0,9,0,7,0,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step313659 : Forces 13 101 13 [1,4,11,9,0,7,0,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422122 : Forces 13 101 15 [1,4,11,9,12,7,0,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422123 : Forces 13 101 15 [1,4,11,9,12,7,14,3,10,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step422124 : Forces 13 101 15 [1,4,11,9,12,7,0,3,10,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step384225 : Forces 13 101 14 [1,4,11,9,12,7,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422123⟩, True.intro⟩, True.intro⟩, step422124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313660 : Forces 13 101 13 [1,4,11,9,12,7,0,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384225
  decide +kernel

theorem step313661 : Forces 13 101 13 [1,4,11,9,0,7,12,3,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step313662 : Forces 13 101 13 [1,4,11,9,0,7,0,3,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step220440 : Forces 13 101 12 [1,4,11,9,0,7,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313660⟩, True.intro⟩, step313661⟩, True.intro⟩, True.intro⟩, step313662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313663 : Forces 13 101 13 [1,4,0,9,11,7,0,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422125 : Forces 13 101 15 [1,4,12,9,11,7,0,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422126 : Forces 13 101 15 [1,4,12,9,11,7,14,3,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step422127 : Forces 13 101 15 [1,4,12,9,11,7,0,3,10,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step384226 : Forces 13 101 14 [1,4,12,9,11,7,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422126⟩, True.intro⟩, True.intro⟩, step422127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313664 : Forces 13 101 13 [1,4,12,9,11,7,0,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384226
  decide +kernel

theorem step422128 : Forces 13 101 15 [1,4,0,9,11,7,12,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422129 : Forces 13 101 15 [1,4,14,9,11,7,12,3,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step422130 : Forces 13 101 15 [1,4,0,9,11,7,12,3,10,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step384227 : Forces 13 101 14 [1,4,0,9,11,7,12,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313665 : Forces 13 101 13 [1,4,0,9,11,7,12,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384227
  decide +kernel

theorem step313666 : Forces 13 101 13 [1,4,0,9,11,7,0,3,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step220441 : Forces 13 101 12 [1,4,0,9,11,7,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313665⟩, True.intro⟩, True.intro⟩, step313666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313667 : Forces 13 101 13 [1,4,0,9,0,7,11,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step313668 : Forces 13 101 13 [1,4,12,9,0,7,11,3,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step313669 : Forces 13 101 13 [1,4,0,9,12,7,11,3,10,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step313670 : Forces 13 101 13 [1,4,0,9,0,7,11,3,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step220442 : Forces 13 101 12 [1,4,0,9,0,7,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313668⟩, True.intro⟩, step313669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220443 : Forces 13 101 12 [1,4,0,9,0,7,0,3,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142365 : Forces 13 101 11 [1,4,0,9,0,7,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220440⟩, True.intro⟩, step220441⟩, True.intro⟩, step220442⟩, True.intro⟩, True.intro⟩, step220443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220444 : Forces 13 101 12 [1,4,0,9,0,7,0,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220445 : Forces 13 101 12 [1,4,11,9,0,7,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step220446 : Forces 13 101 12 [1,4,0,9,11,7,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step220447 : Forces 13 101 12 [1,4,0,9,0,7,11,3,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step220448 : Forces 13 101 12 [1,4,0,9,0,7,0,3,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142366 : Forces 13 101 11 [1,4,0,9,0,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step220444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220445⟩, True.intro⟩, step220446⟩, True.intro⟩, step220447⟩, True.intro⟩, step220448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81578 : Forces 13 101 10 [1,4,0,9,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142362⟩, True.intro⟩, step142363⟩, True.intro⟩, step142364⟩, True.intro⟩, step142365⟩, step142366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142367 : Forces 13 101 11 [1,4,0,0,9,7,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220449 : Forces 13 101 12 [1,4,10,0,9,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step313671 : Forces 13 101 13 [1,4,10,11,9,7,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step313672 : Forces 13 101 13 [1,4,10,11,9,7,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step313673 : Forces 13 101 13 [1,4,10,11,9,7,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step313674 : Forces 13 101 13 [1,4,10,11,9,7,0,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step220450 : Forces 13 101 12 [1,4,10,11,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313672⟩, True.intro⟩, step313673⟩, step313674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220451 : Forces 13 101 12 [1,4,10,0,9,7,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step220452 : Forces 13 101 12 [1,4,10,0,9,7,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step313675 : Forces 13 101 13 [1,4,10,0,9,7,0,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384228 : Forces 13 101 14 [1,4,10,12,9,7,0,3,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step384229 : Forces 13 101 14 [1,4,10,12,9,7,13,3,0,11,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step384230 : Forces 13 101 14 [1,4,10,12,9,7,0,3,13,11,6,2] [] Required := by
  refine collision 1 5 7 12 35 ?_
  decide +kernel

theorem step313676 : Forces 13 101 13 [1,4,10,12,9,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step384228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384229⟩, True.intro⟩, step384230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313677 : Forces 13 101 13 [1,4,10,0,9,7,12,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313678 : Forces 13 101 13 [1,4,10,0,9,7,0,3,12,11,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step220453 : Forces 13 101 12 [1,4,10,0,9,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step313675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313676⟩, True.intro⟩, True.intro⟩, step313677⟩, True.intro⟩, step313678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142368 : Forces 13 101 11 [1,4,10,0,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220450⟩, True.intro⟩, True.intro⟩, step220451⟩, True.intro⟩, step220452⟩, step220453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220454 : Forces 13 101 12 [1,4,0,10,9,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step220455 : Forces 13 101 12 [1,4,11,10,9,7,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step313679 : Forces 13 101 13 [1,4,0,10,9,7,11,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step313680 : Forces 13 101 13 [1,4,12,10,9,7,11,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step313681 : Forces 13 101 13 [1,4,0,10,9,7,11,3,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313682 : Forces 13 101 13 [1,4,0,10,9,7,11,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step220456 : Forces 13 101 12 [1,4,0,10,9,7,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313681⟩, step313682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313683 : Forces 13 101 13 [1,4,0,10,9,7,0,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313684 : Forces 13 101 13 [1,4,12,10,9,7,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313685 : Forces 13 101 13 [1,4,0,10,9,7,12,3,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step313686 : Forces 13 101 13 [1,4,0,10,9,7,0,3,11,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step220457 : Forces 13 101 12 [1,4,0,10,9,7,0,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313685⟩, True.intro⟩, True.intro⟩, step313686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220458 : Forces 13 101 12 [1,4,0,10,9,7,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step142369 : Forces 13 101 11 [1,4,0,10,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220456⟩, True.intro⟩, step220457⟩, step220458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220459 : Forces 13 101 12 [1,4,0,0,9,7,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step220460 : Forces 13 101 12 [1,4,11,0,9,7,10,3,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step220461 : Forces 13 101 12 [1,4,0,11,9,7,10,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step313687 : Forces 13 101 13 [1,4,0,0,9,7,10,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step313688 : Forces 13 101 13 [1,4,12,0,9,7,10,3,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step440201 : Forces 13 101 16 [1,4,0,12,9,7,10,3,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440202 : Forces 13 101 16 [1,4,15,12,9,7,10,3,11,0,6,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step440203 : Forces 13 101 16 [1,4,0,12,9,7,10,3,11,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step422131 : Forces 13 101 15 [1,4,0,12,9,7,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step440201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384231 : Forces 13 101 14 [1,4,0,12,9,7,10,3,11,0,6,2] [] Required := by
  refine advance 7 9 ?_ step422131
  decide +kernel

theorem step313689 : Forces 13 101 13 [1,4,0,12,9,7,10,3,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step384231
  decide +kernel

theorem step313690 : Forces 13 101 13 [1,4,0,0,9,7,10,3,11,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step220462 : Forces 13 101 12 [1,4,0,0,9,7,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313688⟩, step313689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220463 : Forces 13 101 12 [1,4,0,0,9,7,10,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step142370 : Forces 13 101 11 [1,4,0,0,9,7,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220460⟩, step220461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220462⟩, step220463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220464 : Forces 13 101 12 [1,4,0,0,9,7,0,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step220465 : Forces 13 101 12 [1,4,11,0,9,7,0,3,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step313691 : Forces 13 101 13 [1,4,0,11,9,7,0,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step313692 : Forces 13 101 13 [1,4,12,11,9,7,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step422132 : Forces 13 101 15 [1,4,0,11,9,7,12,3,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422133 : Forces 13 101 15 [1,4,14,11,9,7,12,3,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step422134 : Forces 13 101 15 [1,4,0,11,9,7,12,3,10,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step384232 : Forces 13 101 14 [1,4,0,11,9,7,12,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step422132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313693 : Forces 13 101 13 [1,4,0,11,9,7,12,3,10,0,6,2] [] Required := by
  refine advance 7 9 ?_ step384232
  decide +kernel

theorem step313694 : Forces 13 101 13 [1,4,0,11,9,7,0,3,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step220466 : Forces 13 101 12 [1,4,0,11,9,7,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313693⟩, True.intro⟩, True.intro⟩, step313694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313695 : Forces 13 101 13 [1,4,0,0,9,7,11,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step313696 : Forces 13 101 13 [1,4,12,0,9,7,11,3,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313697 : Forces 13 101 13 [1,4,0,12,9,7,11,3,10,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step313698 : Forces 13 101 13 [1,4,0,0,9,7,11,3,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step220467 : Forces 13 101 12 [1,4,0,0,9,7,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step313695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313696⟩, step313697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313699 : Forces 13 101 13 [1,4,0,0,9,7,0,3,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step313700 : Forces 13 101 13 [1,4,12,0,9,7,0,3,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step313701 : Forces 13 101 13 [1,4,0,12,9,7,0,3,10,11,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step313702 : Forces 13 101 13 [1,4,0,0,9,7,12,3,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step220468 : Forces 13 101 12 [1,4,0,0,9,7,0,3,10,11,6,2] [] Required := by
  refine splitGap ?_ step313699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313700⟩, step313701⟩, True.intro⟩, True.intro⟩, step313702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142371 : Forces 13 101 11 [1,4,0,0,9,7,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step220464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220465⟩, step220466⟩, True.intro⟩, True.intro⟩, step220467⟩, True.intro⟩, True.intro⟩, step220468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142372 : Forces 13 101 11 [1,4,0,0,9,7,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step81579 : Forces 13 101 10 [1,4,0,0,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step142367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142368⟩, step142369⟩, True.intro⟩, True.intro⟩, step142370⟩, True.intro⟩, step142371⟩, step142372⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
