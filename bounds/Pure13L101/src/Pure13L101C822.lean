import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32065 : Forces 13 101 9 [1,3,0,0,5,0,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step68195 : Forces 13 101 10 [1,3,8,0,5,0,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step68196 : Forces 13 101 10 [1,3,8,9,5,0,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step124510 : Forces 13 101 11 [1,3,8,0,5,9,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step124511 : Forces 13 101 11 [1,3,8,10,5,9,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step368094 : Forces 13 101 14 [1,3,8,0,5,9,10,6,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368095 : Forces 13 101 14 [1,3,8,13,5,9,10,6,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step368096 : Forces 13 101 14 [1,3,8,0,5,9,10,6,13,7,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step449612 : Forces 13 101 18 [1,3,8,0,5,9,10,6,0,7,13,2] [17] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step449613 : Forces 13 101 18 [1,3,8,17,5,9,10,6,0,7,13,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step449614 : Forces 13 101 18 [1,3,8,0,5,9,10,6,17,7,13,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step445883 : Forces 13 101 17 [1,3,8,0,5,9,10,6,0,7,13,2] [] Required := by
  refine splitGap ?_ step449612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436246 : Forces 13 101 16 [1,3,8,0,5,9,10,6,0,7,13,2] [] Required := by
  refine advance 6 8 ?_ step445883
  decide +kernel

theorem step413688 : Forces 13 101 15 [1,3,8,0,5,9,10,6,0,7,13,2] [] Required := by
  refine advance 10 12 ?_ step436246
  decide +kernel

theorem step368097 : Forces 13 101 14 [1,3,8,0,5,9,10,6,0,7,13,2] [] Required := by
  refine advance 4 6 ?_ step413688
  decide +kernel

theorem step288211 : Forces 13 101 13 [1,3,8,0,5,9,10,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step368094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368096⟩, True.intro⟩, step368097⟩, True.intro⟩
  decide +kernel

theorem step198371 : Forces 13 101 12 [1,3,8,0,5,9,10,6,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step288211
  decide +kernel

theorem step124512 : Forces 13 101 11 [1,3,8,0,5,9,10,6,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step198371
  decide +kernel

theorem step124513 : Forces 13 101 11 [1,3,8,0,5,9,0,6,10,7,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124514 : Forces 13 101 11 [1,3,8,0,5,9,0,6,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68197 : Forces 13 101 10 [1,3,8,0,5,9,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step124510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124511⟩, True.intro⟩, True.intro⟩, step124512⟩, True.intro⟩, step124513⟩, True.intro⟩, step124514⟩, True.intro⟩
  decide +kernel

theorem step124515 : Forces 13 101 11 [1,3,8,0,5,0,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124516 : Forces 13 101 11 [1,3,8,10,5,0,9,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step124517 : Forces 13 101 11 [1,3,8,0,5,10,9,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step124518 : Forces 13 101 11 [1,3,8,0,5,0,9,6,10,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124519 : Forces 13 101 11 [1,3,8,0,5,0,9,6,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68198 : Forces 13 101 10 [1,3,8,0,5,0,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step124515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124516⟩, True.intro⟩, step124517⟩, True.intro⟩, True.intro⟩, step124518⟩, True.intro⟩, step124519⟩, True.intro⟩
  decide +kernel

theorem step68199 : Forces 13 101 10 [1,3,8,0,5,0,0,6,9,7,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step68200 : Forces 13 101 10 [1,3,8,0,5,0,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32066 : Forces 13 101 9 [1,3,8,0,5,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step68195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68196⟩, True.intro⟩, step68197⟩, step68198⟩, True.intro⟩, step68199⟩, True.intro⟩, step68200⟩, True.intro⟩
  decide +kernel

theorem step68201 : Forces 13 101 10 [1,3,0,8,5,0,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step68202 : Forces 13 101 10 [1,3,9,8,5,0,0,6,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step68203 : Forces 13 101 10 [1,3,0,8,5,9,0,6,0,7,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step124520 : Forces 13 101 11 [1,3,0,8,5,0,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124521 : Forces 13 101 11 [1,3,10,8,5,0,9,6,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124522 : Forces 13 101 11 [1,3,0,8,5,10,9,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step124523 : Forces 13 101 11 [1,3,0,8,5,0,9,6,10,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step198372 : Forces 13 101 12 [1,3,0,8,5,0,9,6,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198373 : Forces 13 101 12 [1,3,11,8,5,0,9,6,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413689 : Forces 13 101 15 [1,3,0,8,5,11,9,6,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413690 : Forces 13 101 15 [1,3,14,8,5,11,9,6,0,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413691 : Forces 13 101 15 [1,3,0,8,5,11,9,6,14,7,10,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step368098 : Forces 13 101 14 [1,3,0,8,5,11,9,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step413689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288212 : Forces 13 101 13 [1,3,0,8,5,11,9,6,0,7,10,2] [] Required := by
  refine advance 3 5 ?_ step368098
  decide +kernel

theorem step198374 : Forces 13 101 12 [1,3,0,8,5,11,9,6,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step288212
  decide +kernel

theorem step198375 : Forces 13 101 12 [1,3,0,8,5,0,9,6,11,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124524 : Forces 13 101 11 [1,3,0,8,5,0,9,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step198372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198373⟩, True.intro⟩, True.intro⟩, step198374⟩, True.intro⟩, True.intro⟩, step198375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68204 : Forces 13 101 10 [1,3,0,8,5,0,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step124520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124521⟩, True.intro⟩, True.intro⟩, step124522⟩, True.intro⟩, True.intro⟩, step124523⟩, True.intro⟩, step124524⟩, True.intro⟩
  decide +kernel

theorem step68205 : Forces 13 101 10 [1,3,0,8,5,0,0,6,9,7,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step124525 : Forces 13 101 11 [1,3,0,8,5,0,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step124526 : Forces 13 101 11 [1,3,10,8,5,0,0,6,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step288213 : Forces 13 101 13 [1,3,0,8,5,10,0,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288214 : Forces 13 101 13 [1,3,12,8,5,10,0,6,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step288215 : Forces 13 101 13 [1,3,0,8,5,10,12,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step288216 : Forces 13 101 13 [1,3,0,8,5,10,0,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step198376 : Forces 13 101 12 [1,3,0,8,5,10,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step288213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288215⟩, True.intro⟩, step288216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124527 : Forces 13 101 11 [1,3,0,8,5,10,0,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step198376
  decide +kernel

theorem step124528 : Forces 13 101 11 [1,3,0,8,5,0,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step124529 : Forces 13 101 11 [1,3,0,8,5,0,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step68206 : Forces 13 101 10 [1,3,0,8,5,0,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step124525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124526⟩, True.intro⟩, True.intro⟩, step124527⟩, step124528⟩, True.intro⟩, step124529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32067 : Forces 13 101 9 [1,3,0,8,5,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step68201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68202⟩, True.intro⟩, True.intro⟩, step68203⟩, step68204⟩, True.intro⟩, step68205⟩, True.intro⟩, step68206⟩, True.intro⟩
  decide +kernel

theorem step68207 : Forces 13 101 10 [1,3,0,0,5,8,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step68208 : Forces 13 101 10 [1,3,9,0,5,8,0,6,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step68209 : Forces 13 101 10 [1,3,0,9,5,8,0,6,0,7,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step124530 : Forces 13 101 11 [1,3,0,0,5,8,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step124531 : Forces 13 101 11 [1,3,10,0,5,8,9,6,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step124532 : Forces 13 101 11 [1,3,0,10,5,8,9,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step124533 : Forces 13 101 11 [1,3,0,0,5,8,9,6,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step124534 : Forces 13 101 11 [1,3,0,0,5,8,9,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step68210 : Forces 13 101 10 [1,3,0,0,5,8,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step124530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124531⟩, step124532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124533⟩, True.intro⟩, step124534⟩, True.intro⟩
  decide +kernel

theorem step124535 : Forces 13 101 11 [1,3,0,0,5,8,0,6,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124536 : Forces 13 101 11 [1,3,10,0,5,8,0,6,9,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step124537 : Forces 13 101 11 [1,3,0,10,5,8,0,6,9,7,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step124538 : Forces 13 101 11 [1,3,0,0,5,8,10,6,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step198377 : Forces 13 101 12 [1,3,0,0,5,8,0,6,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step198378 : Forces 13 101 12 [1,3,11,0,5,8,0,6,9,7,10,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step198379 : Forces 13 101 12 [1,3,0,11,5,8,0,6,9,7,10,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step198380 : Forces 13 101 12 [1,3,0,0,5,8,11,6,9,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step124539 : Forces 13 101 11 [1,3,0,0,5,8,0,6,9,7,10,2] [] Required := by
  refine splitGap ?_ step198377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198378⟩, step198379⟩, True.intro⟩, True.intro⟩, step198380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68211 : Forces 13 101 10 [1,3,0,0,5,8,0,6,9,7,0,2] [] Required := by
  refine splitGap ?_ step124535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124536⟩, step124537⟩, True.intro⟩, True.intro⟩, step124538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124539⟩, True.intro⟩
  decide +kernel

theorem step124540 : Forces 13 101 11 [1,3,0,0,5,8,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step124541 : Forces 13 101 11 [1,3,10,0,5,8,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step288217 : Forces 13 101 13 [1,3,0,10,5,8,0,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288218 : Forces 13 101 13 [1,3,12,10,5,8,0,6,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step288219 : Forces 13 101 13 [1,3,0,10,5,8,12,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step288220 : Forces 13 101 13 [1,3,0,10,5,8,0,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step198381 : Forces 13 101 12 [1,3,0,10,5,8,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step288217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288219⟩, True.intro⟩, step288220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124542 : Forces 13 101 11 [1,3,0,10,5,8,0,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step198381
  decide +kernel

theorem step124543 : Forces 13 101 11 [1,3,0,0,5,8,10,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step124544 : Forces 13 101 11 [1,3,0,0,5,8,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step68212 : Forces 13 101 10 [1,3,0,0,5,8,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step124540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124541⟩, step124542⟩, True.intro⟩, True.intro⟩, step124543⟩, True.intro⟩, step124544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32068 : Forces 13 101 9 [1,3,0,0,5,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step68207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68208⟩, step68209⟩, True.intro⟩, True.intro⟩, step68210⟩, True.intro⟩, step68211⟩, True.intro⟩, step68212⟩, True.intro⟩
  decide +kernel

theorem step68213 : Forces 13 101 10 [1,3,0,0,5,0,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124545 : Forces 13 101 11 [1,3,9,0,5,0,8,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124546 : Forces 13 101 11 [1,3,9,10,5,0,8,6,0,7,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step198382 : Forces 13 101 12 [1,3,9,0,5,10,8,6,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step198383 : Forces 13 101 12 [1,3,9,11,5,10,8,6,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step198384 : Forces 13 101 12 [1,3,9,0,5,10,8,6,11,7,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step198385 : Forces 13 101 12 [1,3,9,0,5,10,8,6,0,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step124547 : Forces 13 101 11 [1,3,9,0,5,10,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step198382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198384⟩, True.intro⟩, step198385⟩, True.intro⟩
  decide +kernel

theorem step124548 : Forces 13 101 11 [1,3,9,0,5,0,8,6,10,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124549 : Forces 13 101 11 [1,3,9,0,5,0,8,6,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68214 : Forces 13 101 10 [1,3,9,0,5,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step124545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124546⟩, True.intro⟩, step124547⟩, True.intro⟩, True.intro⟩, step124548⟩, True.intro⟩, step124549⟩, True.intro⟩
  decide +kernel

theorem step68215 : Forces 13 101 10 [1,3,0,9,5,0,8,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step68216 : Forces 13 101 10 [1,3,0,0,5,9,8,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68217 : Forces 13 101 10 [1,3,0,0,5,0,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124550 : Forces 13 101 11 [1,3,0,0,5,0,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124551 : Forces 13 101 11 [1,3,10,0,5,0,8,6,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step288221 : Forces 13 101 13 [1,3,0,10,5,0,8,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288222 : Forces 13 101 13 [1,3,12,10,5,0,8,6,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step368099 : Forces 13 101 14 [1,3,0,10,5,12,8,6,0,7,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step368100 : Forces 13 101 14 [1,3,13,10,5,12,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368101 : Forces 13 101 14 [1,3,0,10,5,12,8,6,13,7,9,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step288223 : Forces 13 101 13 [1,3,0,10,5,12,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step368099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288224 : Forces 13 101 13 [1,3,0,10,5,0,8,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step198386 : Forces 13 101 12 [1,3,0,10,5,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step288221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288222⟩, True.intro⟩, True.intro⟩, step288223⟩, True.intro⟩, True.intro⟩, step288224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124552 : Forces 13 101 11 [1,3,0,10,5,0,8,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step198386
  decide +kernel

theorem step124553 : Forces 13 101 11 [1,3,0,0,5,10,8,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step124554 : Forces 13 101 11 [1,3,0,0,5,0,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step68218 : Forces 13 101 10 [1,3,0,0,5,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step124550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124551⟩, step124552⟩, True.intro⟩, step124553⟩, True.intro⟩, True.intro⟩, step124554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32069 : Forces 13 101 9 [1,3,0,0,5,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step68213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68214⟩, step68215⟩, True.intro⟩, step68216⟩, True.intro⟩, True.intro⟩, step68217⟩, True.intro⟩, step68218⟩, True.intro⟩
  decide +kernel

theorem step32070 : Forces 13 101 9 [1,3,0,0,5,0,0,6,8,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step68219 : Forces 13 101 10 [1,3,0,0,5,0,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step68220 : Forces 13 101 10 [1,3,9,0,5,0,0,6,0,7,8,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step198387 : Forces 13 101 12 [1,3,0,9,5,0,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step198388 : Forces 13 101 12 [1,3,11,9,5,0,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step288225 : Forces 13 101 13 [1,3,0,9,5,11,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288226 : Forces 13 101 13 [1,3,12,9,5,11,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step368102 : Forces 13 101 14 [1,3,0,9,5,11,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step368103 : Forces 13 101 14 [1,3,13,9,5,11,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368104 : Forces 13 101 14 [1,3,0,9,5,11,12,6,13,7,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step288227 : Forces 13 101 13 [1,3,0,9,5,11,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step368102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288228 : Forces 13 101 13 [1,3,0,9,5,11,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step198389 : Forces 13 101 12 [1,3,0,9,5,11,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step288225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288227⟩, True.intro⟩, step288228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198390 : Forces 13 101 12 [1,3,0,9,5,0,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step198391 : Forces 13 101 12 [1,3,0,9,5,0,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step124555 : Forces 13 101 11 [1,3,0,9,5,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step198387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198388⟩, True.intro⟩, True.intro⟩, step198389⟩, step198390⟩, True.intro⟩, step198391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68221 : Forces 13 101 10 [1,3,0,9,5,0,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124555
  decide +kernel

theorem step198392 : Forces 13 101 12 [1,3,0,0,5,9,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step198393 : Forces 13 101 12 [1,3,11,0,5,9,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step288229 : Forces 13 101 13 [1,3,0,11,5,9,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step288230 : Forces 13 101 13 [1,3,12,11,5,9,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step368105 : Forces 13 101 14 [1,3,0,11,5,9,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step368106 : Forces 13 101 14 [1,3,13,11,5,9,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368107 : Forces 13 101 14 [1,3,0,11,5,9,12,6,13,7,8,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step288231 : Forces 13 101 13 [1,3,0,11,5,9,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step368105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288232 : Forces 13 101 13 [1,3,0,11,5,9,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step198394 : Forces 13 101 12 [1,3,0,11,5,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step288229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288231⟩, True.intro⟩, step288232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198395 : Forces 13 101 12 [1,3,0,0,5,9,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step198396 : Forces 13 101 12 [1,3,0,0,5,9,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step124556 : Forces 13 101 11 [1,3,0,0,5,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step198392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198393⟩, step198394⟩, True.intro⟩, True.intro⟩, step198395⟩, True.intro⟩, step198396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68222 : Forces 13 101 10 [1,3,0,0,5,9,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124556
  decide +kernel

theorem step68223 : Forces 13 101 10 [1,3,0,0,5,0,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step68224 : Forces 13 101 10 [1,3,0,0,5,0,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step32071 : Forces 13 101 9 [1,3,0,0,5,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step68219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68220⟩, step68221⟩, True.intro⟩, step68222⟩, step68223⟩, True.intro⟩, step68224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14417 : Forces 13 101 8 [1,3,0,0,5,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step32065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32066⟩, step32067⟩, True.intro⟩, step32068⟩, step32069⟩, True.intro⟩, step32070⟩, True.intro⟩, step32071⟩, True.intro⟩
  decide +kernel

end Pure13L101
