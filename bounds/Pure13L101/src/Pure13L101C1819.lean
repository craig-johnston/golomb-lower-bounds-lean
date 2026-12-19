import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45326 : Forces 13 101 9 [2,1,0,0,0,0,0,6,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45327 : Forces 13 101 9 [2,1,8,0,0,0,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step93527 : Forces 13 101 10 [2,1,0,8,0,0,0,6,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step93528 : Forces 13 101 10 [2,1,9,8,0,0,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156493 : Forces 13 101 11 [2,1,0,8,9,0,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step156494 : Forces 13 101 11 [2,1,10,8,9,0,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396089 : Forces 13 101 14 [2,1,0,8,9,10,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396090 : Forces 13 101 14 [2,1,13,8,9,10,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396091 : Forces 13 101 14 [2,1,0,8,9,10,13,6,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396092 : Forces 13 101 14 [2,1,0,8,9,10,0,6,13,5,7,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step333406 : Forces 13 101 13 [2,1,0,8,9,10,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396091⟩, True.intro⟩, step396092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238144 : Forces 13 101 12 [2,1,0,8,9,10,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333406
  decide +kernel

theorem step156495 : Forces 13 101 11 [2,1,0,8,9,10,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238144
  decide +kernel

theorem step156496 : Forces 13 101 11 [2,1,0,8,9,0,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156497 : Forces 13 101 11 [2,1,0,8,9,0,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93529 : Forces 13 101 10 [2,1,0,8,9,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156494⟩, True.intro⟩, True.intro⟩, step156495⟩, step156496⟩, True.intro⟩, step156497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156498 : Forces 13 101 11 [2,1,0,8,0,9,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156499 : Forces 13 101 11 [2,1,10,8,0,9,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396093 : Forces 13 101 14 [2,1,0,8,10,9,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396094 : Forces 13 101 14 [2,1,13,8,10,9,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396095 : Forces 13 101 14 [2,1,0,8,10,9,13,6,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396096 : Forces 13 101 14 [2,1,0,8,10,9,0,6,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step333407 : Forces 13 101 13 [2,1,0,8,10,9,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396095⟩, True.intro⟩, step396096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238145 : Forces 13 101 12 [2,1,0,8,10,9,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333407
  decide +kernel

theorem step156500 : Forces 13 101 11 [2,1,0,8,10,9,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238145
  decide +kernel

theorem step156501 : Forces 13 101 11 [2,1,0,8,0,9,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156502 : Forces 13 101 11 [2,1,0,8,0,9,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93530 : Forces 13 101 10 [2,1,0,8,0,9,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156499⟩, True.intro⟩, step156500⟩, True.intro⟩, step156501⟩, True.intro⟩, step156502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156503 : Forces 13 101 11 [2,1,0,8,0,0,9,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156504 : Forces 13 101 11 [2,1,10,8,0,0,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396097 : Forces 13 101 14 [2,1,0,8,10,0,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396098 : Forces 13 101 14 [2,1,13,8,10,0,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429122 : Forces 13 101 15 [2,1,0,8,10,13,9,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429123 : Forces 13 101 15 [2,1,14,8,10,13,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429124 : Forces 13 101 15 [2,1,0,8,10,13,9,6,14,5,7,4] [] Required := by
  refine collision 4 7 7 11 32 ?_
  decide +kernel

theorem step396099 : Forces 13 101 14 [2,1,0,8,10,13,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step429122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396100 : Forces 13 101 14 [2,1,0,8,10,0,9,6,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step333408 : Forces 13 101 13 [2,1,0,8,10,0,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396098⟩, True.intro⟩, True.intro⟩, step396099⟩, True.intro⟩, True.intro⟩, step396100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238146 : Forces 13 101 12 [2,1,0,8,10,0,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333408
  decide +kernel

theorem step156505 : Forces 13 101 11 [2,1,0,8,10,0,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238146
  decide +kernel

theorem step396101 : Forces 13 101 14 [2,1,0,8,0,10,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396102 : Forces 13 101 14 [2,1,13,8,0,10,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429125 : Forces 13 101 15 [2,1,0,8,13,10,9,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429126 : Forces 13 101 15 [2,1,14,8,13,10,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429127 : Forces 13 101 15 [2,1,0,8,13,10,9,6,14,5,7,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step396103 : Forces 13 101 14 [2,1,0,8,13,10,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step429125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396104 : Forces 13 101 14 [2,1,0,8,0,10,9,6,13,5,7,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step333409 : Forces 13 101 13 [2,1,0,8,0,10,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396102⟩, True.intro⟩, step396103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238147 : Forces 13 101 12 [2,1,0,8,0,10,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333409
  decide +kernel

theorem step156506 : Forces 13 101 11 [2,1,0,8,0,10,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238147
  decide +kernel

theorem step156507 : Forces 13 101 11 [2,1,0,8,0,0,9,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93531 : Forces 13 101 10 [2,1,0,8,0,0,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156504⟩, True.intro⟩, step156505⟩, step156506⟩, True.intro⟩, True.intro⟩, step156507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93532 : Forces 13 101 10 [2,1,0,8,0,0,0,6,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45328 : Forces 13 101 9 [2,1,0,8,0,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step93527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93528⟩, True.intro⟩, step93529⟩, step93530⟩, step93531⟩, True.intro⟩, step93532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93533 : Forces 13 101 10 [2,1,0,0,8,0,0,6,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93534 : Forces 13 101 10 [2,1,9,0,8,0,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156508 : Forces 13 101 11 [2,1,0,9,8,0,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step156509 : Forces 13 101 11 [2,1,10,9,8,0,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396105 : Forces 13 101 14 [2,1,0,9,8,10,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396106 : Forces 13 101 14 [2,1,13,9,8,10,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429128 : Forces 13 101 15 [2,1,0,9,8,10,13,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429129 : Forces 13 101 15 [2,1,14,9,8,10,13,6,0,5,7,4] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step429130 : Forces 13 101 15 [2,1,0,9,8,10,13,6,14,5,7,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step396107 : Forces 13 101 14 [2,1,0,9,8,10,13,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step429128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396108 : Forces 13 101 14 [2,1,0,9,8,10,0,6,13,5,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step333410 : Forces 13 101 13 [2,1,0,9,8,10,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396107⟩, True.intro⟩, step396108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238148 : Forces 13 101 12 [2,1,0,9,8,10,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333410
  decide +kernel

theorem step156510 : Forces 13 101 11 [2,1,0,9,8,10,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238148
  decide +kernel

theorem step156511 : Forces 13 101 11 [2,1,0,9,8,0,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156512 : Forces 13 101 11 [2,1,0,9,8,0,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93535 : Forces 13 101 10 [2,1,0,9,8,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156509⟩, True.intro⟩, True.intro⟩, step156510⟩, step156511⟩, True.intro⟩, step156512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156513 : Forces 13 101 11 [2,1,0,0,8,9,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156514 : Forces 13 101 11 [2,1,10,0,8,9,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396109 : Forces 13 101 14 [2,1,0,10,8,9,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396110 : Forces 13 101 14 [2,1,13,10,8,9,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429131 : Forces 13 101 15 [2,1,0,10,8,9,13,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429132 : Forces 13 101 15 [2,1,14,10,8,9,13,6,0,5,7,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step429133 : Forces 13 101 15 [2,1,0,10,8,9,13,6,14,5,7,4] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step396111 : Forces 13 101 14 [2,1,0,10,8,9,13,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step429131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396112 : Forces 13 101 14 [2,1,0,10,8,9,0,6,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step333411 : Forces 13 101 13 [2,1,0,10,8,9,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396111⟩, True.intro⟩, step396112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238149 : Forces 13 101 12 [2,1,0,10,8,9,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333411
  decide +kernel

theorem step156515 : Forces 13 101 11 [2,1,0,10,8,9,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238149
  decide +kernel

theorem step156516 : Forces 13 101 11 [2,1,0,0,8,9,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156517 : Forces 13 101 11 [2,1,0,0,8,9,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93536 : Forces 13 101 10 [2,1,0,0,8,9,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156514⟩, step156515⟩, True.intro⟩, True.intro⟩, step156516⟩, True.intro⟩, step156517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156518 : Forces 13 101 11 [2,1,0,0,8,0,9,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156519 : Forces 13 101 11 [2,1,10,0,8,0,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396113 : Forces 13 101 14 [2,1,0,10,8,0,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396114 : Forces 13 101 14 [2,1,13,10,8,0,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429134 : Forces 13 101 15 [2,1,0,10,8,13,9,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429135 : Forces 13 101 15 [2,1,14,10,8,13,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429136 : Forces 13 101 15 [2,1,0,10,8,13,9,6,14,5,7,4] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step396115 : Forces 13 101 14 [2,1,0,10,8,13,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step429134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396116 : Forces 13 101 14 [2,1,0,10,8,0,9,6,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step333412 : Forces 13 101 13 [2,1,0,10,8,0,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396114⟩, True.intro⟩, True.intro⟩, step396115⟩, True.intro⟩, True.intro⟩, step396116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238150 : Forces 13 101 12 [2,1,0,10,8,0,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333412
  decide +kernel

theorem step156520 : Forces 13 101 11 [2,1,0,10,8,0,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238150
  decide +kernel

theorem step396117 : Forces 13 101 14 [2,1,0,0,8,10,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step396118 : Forces 13 101 14 [2,1,13,0,8,10,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429137 : Forces 13 101 15 [2,1,0,13,8,10,9,6,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429138 : Forces 13 101 15 [2,1,14,13,8,10,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step429139 : Forces 13 101 15 [2,1,0,13,8,10,9,6,14,5,7,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step396119 : Forces 13 101 14 [2,1,0,13,8,10,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step429137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396120 : Forces 13 101 14 [2,1,0,0,8,10,9,6,13,5,7,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step333413 : Forces 13 101 13 [2,1,0,0,8,10,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396118⟩, step396119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238151 : Forces 13 101 12 [2,1,0,0,8,10,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333413
  decide +kernel

theorem step156521 : Forces 13 101 11 [2,1,0,0,8,10,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238151
  decide +kernel

theorem step156522 : Forces 13 101 11 [2,1,0,0,8,0,9,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93537 : Forces 13 101 10 [2,1,0,0,8,0,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156519⟩, step156520⟩, True.intro⟩, step156521⟩, True.intro⟩, True.intro⟩, step156522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93538 : Forces 13 101 10 [2,1,0,0,8,0,0,6,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step45329 : Forces 13 101 9 [2,1,0,0,8,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step93533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93534⟩, step93535⟩, True.intro⟩, step93536⟩, step93537⟩, True.intro⟩, step93538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93539 : Forces 13 101 10 [2,1,0,0,0,8,0,6,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93540 : Forces 13 101 10 [2,1,9,0,0,8,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156523 : Forces 13 101 11 [2,1,0,9,0,8,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156524 : Forces 13 101 11 [2,1,10,9,0,8,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396121 : Forces 13 101 14 [2,1,0,9,10,8,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396122 : Forces 13 101 14 [2,1,13,9,10,8,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396123 : Forces 13 101 14 [2,1,0,9,10,8,13,6,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step396124 : Forces 13 101 14 [2,1,0,9,10,8,0,6,13,5,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step333414 : Forces 13 101 13 [2,1,0,9,10,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396123⟩, True.intro⟩, step396124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238152 : Forces 13 101 12 [2,1,0,9,10,8,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333414
  decide +kernel

theorem step156525 : Forces 13 101 11 [2,1,0,9,10,8,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238152
  decide +kernel

theorem step156526 : Forces 13 101 11 [2,1,0,9,0,8,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156527 : Forces 13 101 11 [2,1,0,9,0,8,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93541 : Forces 13 101 10 [2,1,0,9,0,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156524⟩, True.intro⟩, step156525⟩, True.intro⟩, step156526⟩, True.intro⟩, step156527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156528 : Forces 13 101 11 [2,1,0,0,9,8,0,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156529 : Forces 13 101 11 [2,1,10,0,9,8,0,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396125 : Forces 13 101 14 [2,1,0,10,9,8,0,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396126 : Forces 13 101 14 [2,1,13,10,9,8,0,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396127 : Forces 13 101 14 [2,1,0,10,9,8,13,6,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step396128 : Forces 13 101 14 [2,1,0,10,9,8,0,6,13,5,7,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step333415 : Forces 13 101 13 [2,1,0,10,9,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396127⟩, True.intro⟩, step396128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238153 : Forces 13 101 12 [2,1,0,10,9,8,0,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333415
  decide +kernel

theorem step156530 : Forces 13 101 11 [2,1,0,10,9,8,0,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238153
  decide +kernel

theorem step156531 : Forces 13 101 11 [2,1,0,0,9,8,10,6,0,5,7,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step156532 : Forces 13 101 11 [2,1,0,0,9,8,0,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93542 : Forces 13 101 10 [2,1,0,0,9,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156529⟩, step156530⟩, True.intro⟩, True.intro⟩, step156531⟩, True.intro⟩, step156532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156533 : Forces 13 101 11 [2,1,0,0,0,8,9,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step156534 : Forces 13 101 11 [2,1,10,0,0,8,9,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396129 : Forces 13 101 14 [2,1,0,10,0,8,9,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396130 : Forces 13 101 14 [2,1,13,10,0,8,9,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396131 : Forces 13 101 14 [2,1,0,10,13,8,9,6,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step396132 : Forces 13 101 14 [2,1,0,10,0,8,9,6,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333416 : Forces 13 101 13 [2,1,0,10,0,8,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396130⟩, True.intro⟩, step396131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238154 : Forces 13 101 12 [2,1,0,10,0,8,9,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333416
  decide +kernel

theorem step156535 : Forces 13 101 11 [2,1,0,10,0,8,9,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238154
  decide +kernel

theorem step156536 : Forces 13 101 11 [2,1,0,0,10,8,9,6,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step156537 : Forces 13 101 11 [2,1,0,0,0,8,9,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93543 : Forces 13 101 10 [2,1,0,0,0,8,9,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156534⟩, step156535⟩, step156536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93544 : Forces 13 101 10 [2,1,0,0,0,8,0,6,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45330 : Forces 13 101 9 [2,1,0,0,0,8,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step93539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93540⟩, step93541⟩, step93542⟩, True.intro⟩, step93543⟩, True.intro⟩, step93544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93545 : Forces 13 101 10 [2,1,0,0,0,0,8,6,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step93546 : Forces 13 101 10 [2,1,9,0,0,0,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step156538 : Forces 13 101 11 [2,1,0,9,0,0,8,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156539 : Forces 13 101 11 [2,1,10,9,0,0,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396133 : Forces 13 101 14 [2,1,0,9,10,0,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396134 : Forces 13 101 14 [2,1,13,9,10,0,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443288 : Forces 13 101 16 [2,1,0,9,10,13,8,6,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443289 : Forces 13 101 16 [2,1,15,9,10,13,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443290 : Forces 13 101 16 [2,1,0,9,10,13,8,6,15,5,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step429140 : Forces 13 101 15 [2,1,0,9,10,13,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step443288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396135 : Forces 13 101 14 [2,1,0,9,10,13,8,6,0,5,7,4] [] Required := by
  refine advance 6 8 ?_ step429140
  decide +kernel

theorem step396136 : Forces 13 101 14 [2,1,0,9,10,0,8,6,13,5,7,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step333417 : Forces 13 101 13 [2,1,0,9,10,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396134⟩, True.intro⟩, True.intro⟩, step396135⟩, True.intro⟩, True.intro⟩, step396136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238155 : Forces 13 101 12 [2,1,0,9,10,0,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333417
  decide +kernel

theorem step156540 : Forces 13 101 11 [2,1,0,9,10,0,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238155
  decide +kernel

theorem step396137 : Forces 13 101 14 [2,1,0,9,0,10,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396138 : Forces 13 101 14 [2,1,13,9,0,10,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443291 : Forces 13 101 16 [2,1,0,9,13,10,8,6,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443292 : Forces 13 101 16 [2,1,15,9,13,10,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443293 : Forces 13 101 16 [2,1,0,9,13,10,8,6,15,5,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step429141 : Forces 13 101 15 [2,1,0,9,13,10,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step443291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396139 : Forces 13 101 14 [2,1,0,9,13,10,8,6,0,5,7,4] [] Required := by
  refine advance 6 8 ?_ step429141
  decide +kernel

theorem step396140 : Forces 13 101 14 [2,1,0,9,0,10,8,6,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step333418 : Forces 13 101 13 [2,1,0,9,0,10,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396138⟩, True.intro⟩, step396139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238156 : Forces 13 101 12 [2,1,0,9,0,10,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333418
  decide +kernel

theorem step156541 : Forces 13 101 11 [2,1,0,9,0,10,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238156
  decide +kernel

theorem step156542 : Forces 13 101 11 [2,1,0,9,0,0,8,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93547 : Forces 13 101 10 [2,1,0,9,0,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156539⟩, True.intro⟩, step156540⟩, step156541⟩, True.intro⟩, True.intro⟩, step156542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156543 : Forces 13 101 11 [2,1,0,0,9,0,8,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156544 : Forces 13 101 11 [2,1,10,0,9,0,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396141 : Forces 13 101 14 [2,1,0,10,9,0,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396142 : Forces 13 101 14 [2,1,13,10,9,0,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443294 : Forces 13 101 16 [2,1,0,10,9,13,8,6,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443295 : Forces 13 101 16 [2,1,15,10,9,13,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443296 : Forces 13 101 16 [2,1,0,10,9,13,8,6,15,5,7,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step429142 : Forces 13 101 15 [2,1,0,10,9,13,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step443294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396143 : Forces 13 101 14 [2,1,0,10,9,13,8,6,0,5,7,4] [] Required := by
  refine advance 6 8 ?_ step429142
  decide +kernel

theorem step396144 : Forces 13 101 14 [2,1,0,10,9,0,8,6,13,5,7,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step333419 : Forces 13 101 13 [2,1,0,10,9,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396142⟩, True.intro⟩, True.intro⟩, step396143⟩, True.intro⟩, True.intro⟩, step396144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238157 : Forces 13 101 12 [2,1,0,10,9,0,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333419
  decide +kernel

theorem step156545 : Forces 13 101 11 [2,1,0,10,9,0,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238157
  decide +kernel

theorem step156546 : Forces 13 101 11 [2,1,0,0,9,10,8,6,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step156547 : Forces 13 101 11 [2,1,0,0,9,0,8,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93548 : Forces 13 101 10 [2,1,0,0,9,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156544⟩, step156545⟩, True.intro⟩, step156546⟩, True.intro⟩, True.intro⟩, step156547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156548 : Forces 13 101 11 [2,1,0,0,0,9,8,6,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step156549 : Forces 13 101 11 [2,1,10,0,0,9,8,6,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step396145 : Forces 13 101 14 [2,1,0,10,0,9,8,6,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396146 : Forces 13 101 14 [2,1,13,10,0,9,8,6,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396147 : Forces 13 101 14 [2,1,0,10,13,9,8,6,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step396148 : Forces 13 101 14 [2,1,0,10,0,9,8,6,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333420 : Forces 13 101 13 [2,1,0,10,0,9,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step396145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396146⟩, True.intro⟩, step396147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238158 : Forces 13 101 12 [2,1,0,10,0,9,8,6,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step333420
  decide +kernel

theorem step156550 : Forces 13 101 11 [2,1,0,10,0,9,8,6,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step238158
  decide +kernel

theorem step156551 : Forces 13 101 11 [2,1,0,0,10,9,8,6,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step156552 : Forces 13 101 11 [2,1,0,0,0,9,8,6,10,5,7,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93549 : Forces 13 101 10 [2,1,0,0,0,9,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step156548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156549⟩, step156550⟩, step156551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93550 : Forces 13 101 10 [2,1,0,0,0,0,8,6,9,5,7,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step45331 : Forces 13 101 9 [2,1,0,0,0,0,8,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step93545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93546⟩, step93547⟩, step93548⟩, step93549⟩, True.intro⟩, True.intro⟩, step93550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45332 : Forces 13 101 9 [2,1,0,0,0,0,0,6,8,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step20023 : Forces 13 101 8 [2,1,0,0,0,0,0,6,0,5,7,4] [] Required := by
  refine splitGap ?_ step45326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45327⟩, step45328⟩, step45329⟩, step45330⟩, step45331⟩, True.intro⟩, step45332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9036 : Forces 13 101 7 [2,1,0,0,0,0,0,0,6,5,0,4] [] Required := by
  refine priced 10003 [(33,p 0x19316a18b49955344f34618830c2),(228,p 0x19316a18b49755344f2c518828c2),(195,p 0x19316a18b4955513cd2c518828c2),(98,p 0x19316a18b4954d13cd2c518820c2),(749,p 0x19316a18b4954d13cd24418818c2),(98,p 0x19316a18b49544f3cd24418818c2),(260,p 0x19316a16b4933cf34b1c318818c2),(33,p 0x79a294a)] ?_
  decide +kernel

theorem step20024 : Forces 13 101 8 [2,1,0,0,0,0,0,0,0,5,6,4] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step20025 : Forces 13 101 8 [2,1,7,0,0,0,0,0,0,5,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step45333 : Forces 13 101 9 [2,1,0,7,0,0,0,0,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step45334 : Forces 13 101 9 [2,1,8,7,0,0,0,0,0,5,6,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step45335 : Forces 13 101 9 [2,1,0,7,8,0,0,0,0,5,6,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step45336 : Forces 13 101 9 [2,1,0,7,0,8,0,0,0,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93551 : Forces 13 101 10 [2,1,0,7,0,0,8,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93552 : Forces 13 101 10 [2,1,9,7,0,0,8,0,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step333421 : Forces 13 101 13 [2,1,0,7,9,0,8,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333422 : Forces 13 101 13 [2,1,12,7,9,0,8,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396149 : Forces 13 101 14 [2,1,0,7,9,12,8,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step396150 : Forces 13 101 14 [2,1,13,7,9,12,8,0,0,5,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step396151 : Forces 13 101 14 [2,1,0,7,9,12,8,13,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step396152 : Forces 13 101 14 [2,1,0,7,9,12,8,0,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step333423 : Forces 13 101 13 [2,1,0,7,9,12,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step396149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396151⟩, step396152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396153 : Forces 13 101 14 [2,1,0,7,9,0,8,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396154 : Forces 13 101 14 [2,1,13,7,9,0,8,12,0,5,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step429143 : Forces 13 101 15 [2,1,0,7,9,13,8,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429144 : Forces 13 101 15 [2,1,14,7,9,13,8,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429145 : Forces 13 101 15 [2,1,0,7,9,13,8,12,14,5,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step396155 : Forces 13 101 14 [2,1,0,7,9,13,8,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step429143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396156 : Forces 13 101 14 [2,1,0,7,9,0,8,12,13,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step333424 : Forces 13 101 13 [2,1,0,7,9,0,8,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step396153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396154⟩, True.intro⟩, True.intro⟩, step396155⟩, True.intro⟩, True.intro⟩, step396156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333425 : Forces 13 101 13 [2,1,0,7,9,0,8,0,12,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x32520e44731439882c518828c2)] ?_
  decide +kernel

theorem step238159 : Forces 13 101 12 [2,1,0,7,9,0,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step333421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333422⟩, True.intro⟩, True.intro⟩, step333423⟩, True.intro⟩, step333424⟩, step333425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156553 : Forces 13 101 11 [2,1,0,7,9,0,8,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238159
  decide +kernel

theorem step93553 : Forces 13 101 10 [2,1,0,7,9,0,8,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156553
  decide +kernel

theorem step93554 : Forces 13 101 10 [2,1,0,7,0,9,8,0,0,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step333426 : Forces 13 101 13 [2,1,0,7,0,0,8,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step333427 : Forces 13 101 13 [2,1,12,7,0,0,8,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396157 : Forces 13 101 14 [2,1,0,7,12,0,8,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396158 : Forces 13 101 14 [2,1,13,7,12,0,8,9,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429146 : Forces 13 101 15 [2,1,0,7,12,13,8,9,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429147 : Forces 13 101 15 [2,1,14,7,12,13,8,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429148 : Forces 13 101 15 [2,1,0,7,12,13,8,9,14,5,6,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step396159 : Forces 13 101 14 [2,1,0,7,12,13,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step429146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396160 : Forces 13 101 14 [2,1,0,7,12,0,8,9,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step333428 : Forces 13 101 13 [2,1,0,7,12,0,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step396157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396158⟩, True.intro⟩, True.intro⟩, step396159⟩, True.intro⟩, True.intro⟩, step396160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396161 : Forces 13 101 14 [2,1,0,7,0,12,8,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396162 : Forces 13 101 14 [2,1,13,7,0,12,8,9,0,5,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step396163 : Forces 13 101 14 [2,1,0,7,13,12,8,9,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step396164 : Forces 13 101 14 [2,1,0,7,0,12,8,9,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333429 : Forces 13 101 13 [2,1,0,7,0,12,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step396161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396162⟩, True.intro⟩, step396163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333430 : Forces 13 101 13 [2,1,0,7,0,0,8,9,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step238160 : Forces 13 101 12 [2,1,0,7,0,0,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step333426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333427⟩, True.intro⟩, step333428⟩, step333429⟩, True.intro⟩, True.intro⟩, step333430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156554 : Forces 13 101 11 [2,1,0,7,0,0,8,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238160
  decide +kernel

theorem step93555 : Forces 13 101 10 [2,1,0,7,0,0,8,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156554
  decide +kernel

theorem step93556 : Forces 13 101 10 [2,1,0,7,0,0,8,0,9,5,6,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45337 : Forces 13 101 9 [2,1,0,7,0,0,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step93551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93552⟩, True.intro⟩, step93553⟩, step93554⟩, True.intro⟩, step93555⟩, step93556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93557 : Forces 13 101 10 [2,1,0,7,0,0,0,8,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step93558 : Forces 13 101 10 [2,1,9,7,0,0,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step93559 : Forces 13 101 10 [2,1,0,7,9,0,0,8,0,5,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step93560 : Forces 13 101 10 [2,1,0,7,0,9,0,8,0,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step333431 : Forces 13 101 13 [2,1,0,7,0,0,9,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step333432 : Forces 13 101 13 [2,1,12,7,0,0,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step396165 : Forces 13 101 14 [2,1,0,7,12,0,9,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396166 : Forces 13 101 14 [2,1,13,7,12,0,9,8,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429149 : Forces 13 101 15 [2,1,0,7,12,13,9,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429150 : Forces 13 101 15 [2,1,14,7,12,13,9,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429151 : Forces 13 101 15 [2,1,0,7,12,13,9,8,14,5,6,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step396167 : Forces 13 101 14 [2,1,0,7,12,13,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step429149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396168 : Forces 13 101 14 [2,1,0,7,12,0,9,8,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step333433 : Forces 13 101 13 [2,1,0,7,12,0,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step396165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396166⟩, True.intro⟩, True.intro⟩, step396167⟩, True.intro⟩, True.intro⟩, step396168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396169 : Forces 13 101 14 [2,1,0,7,0,12,9,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396170 : Forces 13 101 14 [2,1,13,7,0,12,9,8,0,5,6,4] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step429152 : Forces 13 101 15 [2,1,0,7,13,12,9,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429153 : Forces 13 101 15 [2,1,14,7,13,12,9,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429154 : Forces 13 101 15 [2,1,0,7,13,12,9,8,14,5,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step396171 : Forces 13 101 14 [2,1,0,7,13,12,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step429152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396172 : Forces 13 101 14 [2,1,0,7,0,12,9,8,13,5,6,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step333434 : Forces 13 101 13 [2,1,0,7,0,12,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step396169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396170⟩, True.intro⟩, step396171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333435 : Forces 13 101 13 [2,1,0,7,0,0,9,8,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step238161 : Forces 13 101 12 [2,1,0,7,0,0,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step333431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333432⟩, True.intro⟩, step333433⟩, step333434⟩, True.intro⟩, True.intro⟩, step333435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156555 : Forces 13 101 11 [2,1,0,7,0,0,9,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step238161
  decide +kernel

theorem step93561 : Forces 13 101 10 [2,1,0,7,0,0,9,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step156555
  decide +kernel

theorem step93562 : Forces 13 101 10 [2,1,0,7,0,0,0,8,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45338 : Forces 13 101 9 [2,1,0,7,0,0,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step93557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93558⟩, True.intro⟩, step93559⟩, step93560⟩, step93561⟩, True.intro⟩, step93562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45339 : Forces 13 101 9 [2,1,0,7,0,0,0,0,8,5,6,4] [] Required := by
  refine priced 9999 [(690,p 0xcaa99e39482c518828c2),(344,p 0xaa689e394824418820c2),(345,p 0x9a279e314824418818c2)] ?_
  decide +kernel

theorem step20026 : Forces 13 101 8 [2,1,0,7,0,0,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step45333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45334⟩, True.intro⟩, step45335⟩, step45336⟩, step45337⟩, step45338⟩, step45339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
