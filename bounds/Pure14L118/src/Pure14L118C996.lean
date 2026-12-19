import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22407 : Forces 14 118 10 [3,1,0,0,6,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step22408 : Forces 14 118 10 [3,1,9,0,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0xdb6d96941544831468c41862082902),(98,p 0xdb6d96941544831468a41852082902),(98,p 0xdb6d96941344831468a41852082902),(784,p 0xdb6a94941344831468a41852082902),(98,p 0xdaa99294113463142108),(2059,p 0x5d525291e318c)] ?_
  decide +kernel

theorem step22409 : Forces 14 118 10 [3,1,0,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 40 [(2,p 0xdb6d9694154c8314418834618828c2),(1,p 0xdb6d9694154c831439882c518828c2),(1,p 0xdb6b94941344731439882c518828c2),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step42093 : Forces 14 118 11 [3,1,0,0,6,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step42094 : Forces 14 118 11 [3,1,10,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(238,p 0x6db6cd4a0a94730939478c41862083102),(714,p 0x6db5ca4a0990730839468a41852082902),(477,p 0xcaa992940839c2108),(1190,p 0x175494a439ce)] ?_
  decide +kernel

theorem step42095 : Forces 14 118 11 [3,1,0,10,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step80474 : Forces 14 118 12 [3,1,0,0,6,9,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step80475 : Forces 14 118 12 [3,1,11,0,6,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80476 : Forces 14 118 12 [3,1,0,11,6,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step80477 : Forces 14 118 12 [3,1,0,0,6,9,10,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step128540 : Forces 14 118 13 [3,1,0,0,6,9,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128541 : Forces 14 118 13 [3,1,12,0,6,9,10,8,0,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step128542 : Forces 14 118 13 [3,1,0,12,6,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step128543 : Forces 14 118 13 [3,1,0,0,6,9,10,8,12,11,0,5,2] [] Required := by
  refine priced 10000 [(625,p 0x366ad435691ab41134618830c2),(625,p 0xd96b50b1c318818c2),(312,p 0xe18c4)] ?_
  decide +kernel

theorem step128544 : Forces 14 118 13 [3,1,0,0,6,9,10,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step80478 : Forces 14 118 12 [3,1,0,0,6,9,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step128540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128541⟩, step128542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128543⟩, True.intro⟩, step128544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80479 : Forces 14 118 12 [3,1,0,0,6,9,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42096 : Forces 14 118 11 [3,1,0,0,6,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80475⟩, step80476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80477⟩, step80478⟩, step80479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42097 : Forces 14 118 11 [3,1,0,0,6,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step80480 : Forces 14 118 12 [3,1,0,0,6,9,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80481 : Forces 14 118 12 [3,1,11,0,6,9,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80482 : Forces 14 118 12 [3,1,0,11,6,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step128545 : Forces 14 118 13 [3,1,0,0,6,9,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172586 : Forces 14 118 15 [3,1,12,0,6,9,11,8,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172587 : Forces 14 118 15 [3,1,12,14,6,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step186337 : Forces 14 118 18 [3,1,12,0,6,9,11,8,14,10,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186338 : Forces 14 118 18 [3,1,12,17,6,9,11,8,14,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step186339 : Forces 14 118 18 [3,1,12,0,6,9,11,8,14,10,17,5,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step184633 : Forces 14 118 17 [3,1,12,0,6,9,11,8,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step186337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180271 : Forces 14 118 16 [3,1,12,0,6,9,11,8,14,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step184633
  decide +kernel

theorem step172588 : Forces 14 118 15 [3,1,12,0,6,9,11,8,14,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step180271
  decide +kernel

theorem step172589 : Forces 14 118 15 [3,1,12,0,6,9,11,8,0,10,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step158524 : Forces 14 118 14 [3,1,12,0,6,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step172586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172588⟩, True.intro⟩, step172589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128546 : Forces 14 118 13 [3,1,12,0,6,9,11,8,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158524
  decide +kernel

theorem step128547 : Forces 14 118 13 [3,1,0,12,6,9,11,8,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step128548 : Forces 14 118 13 [3,1,0,0,6,9,11,8,12,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step128549 : Forces 14 118 13 [3,1,0,0,6,9,11,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80483 : Forces 14 118 12 [3,1,0,0,6,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step128545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128546⟩, step128547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128548⟩, True.intro⟩, step128549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80484 : Forces 14 118 12 [3,1,0,0,6,9,0,8,11,10,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step128550 : Forces 14 118 13 [3,1,0,0,6,9,0,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step128551 : Forces 14 118 13 [3,1,12,0,6,9,0,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128552 : Forces 14 118 13 [3,1,0,12,6,9,0,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step128553 : Forces 14 118 13 [3,1,0,0,6,9,12,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step128554 : Forces 14 118 13 [3,1,0,0,6,9,0,8,12,10,11,5,2] [] Required := by
  refine priced 10001 [(248,p 0x1524e612728f34618828c2),(249,p 0x1524e612728f2c518828c2),(404,p 0x1320e610728d2c518828c2),(341,p 0x111ce60e728b1c318818c2),(93,p 0x88e730b1c318818c2),(31,p 0x1073891c318818c2)] ?_
  decide +kernel

theorem step80485 : Forces 14 118 12 [3,1,0,0,6,9,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step128550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128551⟩, step128552⟩, True.intro⟩, True.intro⟩, step128553⟩, True.intro⟩, step128554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42098 : Forces 14 118 11 [3,1,0,0,6,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step80480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80481⟩, step80482⟩, True.intro⟩, True.intro⟩, step80483⟩, True.intro⟩, step80484⟩, True.intro⟩, step80485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42099 : Forces 14 118 11 [3,1,0,0,6,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step22410 : Forces 14 118 10 [3,1,0,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42094⟩, step42095⟩, True.intro⟩, True.intro⟩, step42096⟩, True.intro⟩, step42097⟩, step42098⟩, step42099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42100 : Forces 14 118 11 [3,1,0,0,6,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step42101 : Forces 14 118 11 [3,1,10,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6db5ca4a0524e4c831468a41852082902),(527,p 0x6db54a4a04a4e44831468a41852082902),(526,p 0x36aa64a503c63142108),(526,p 0x175494a4318c),(1053,p 0xbaa4a52),(526,p 0x2a4a52)] ?_
  decide +kernel

theorem step42102 : Forces 14 118 11 [3,1,0,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6db6cb4a0524e4c831441882c518828c2),(370,p 0x6db5ca4a04a4e4c831439882c518828c2),(185,p 0x6db5ca4a04a4e44731431882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step80486 : Forces 14 118 12 [3,1,0,0,6,10,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step80487 : Forces 14 118 12 [3,1,11,0,6,10,9,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x1b6d5292814938949868a41852082902),(1364,p 0x6d54c94a02108),(454,p 0x5d54c94a02108)] ?_
  decide +kernel

theorem step80488 : Forces 14 118 12 [3,1,0,11,6,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step80489 : Forces 14 118 12 [3,1,0,0,6,10,9,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step128555 : Forces 14 118 13 [3,1,0,0,6,10,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128556 : Forces 14 118 13 [3,1,12,0,6,10,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128557 : Forces 14 118 13 [3,1,0,12,6,10,9,8,0,11,0,5,2] [] Required := by
  refine priced 10000 [(248,p 0xd9ab51b31281493894984a4a34618828c2),(249,p 0xd9ab51b2d281493894984a4a2c518828c2),(404,p 0x366ad45ca4a04a4e2c518828c2),(31,p 0x1b356a2a52501c318818c2),(31,p 0x1b316a2a4a501c318818c2),(341,p 0x1b2d6a2a4a501c318818c2),(62,p 0x1b2d6a264a501c318818c2)] ?_
  decide +kernel

theorem step158525 : Forces 14 118 14 [3,1,0,0,6,10,9,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step158526 : Forces 14 118 14 [3,1,13,0,6,10,9,8,12,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step158527 : Forces 14 118 14 [3,1,0,13,6,10,9,8,12,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step158528 : Forces 14 118 14 [3,1,0,0,6,10,9,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step128558 : Forces 14 118 13 [3,1,0,0,6,10,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step158525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158526⟩, step158527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128559 : Forces 14 118 13 [3,1,0,0,6,10,9,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step80490 : Forces 14 118 12 [3,1,0,0,6,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step128555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128556⟩, step128557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128558⟩, True.intro⟩, step128559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80491 : Forces 14 118 12 [3,1,0,0,6,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42103 : Forces 14 118 11 [3,1,0,0,6,10,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80487⟩, step80488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80489⟩, step80490⟩, step80491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80492 : Forces 14 118 12 [3,1,0,0,6,0,9,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step158529 : Forces 14 118 14 [3,1,11,0,6,0,9,8,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step158530 : Forces 14 118 14 [3,1,11,13,6,0,9,8,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step158531 : Forces 14 118 14 [3,1,11,0,6,13,9,8,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step172590 : Forces 14 118 15 [3,1,11,0,6,0,9,8,10,13,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step172591 : Forces 14 118 15 [3,1,11,14,6,0,9,8,10,13,0,5,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step172592 : Forces 14 118 15 [3,1,11,0,6,14,9,8,10,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step172593 : Forces 14 118 15 [3,1,11,0,6,0,9,8,10,13,14,5,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step158532 : Forces 14 118 14 [3,1,11,0,6,0,9,8,10,13,0,5,2] [] Required := by
  refine splitGap ?_ step172590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172591⟩, True.intro⟩, step172592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158533 : Forces 14 118 14 [3,1,11,0,6,0,9,8,10,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step128560 : Forces 14 118 13 [3,1,11,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step158529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158530⟩, True.intro⟩, step158531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158532⟩, step158533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80493 : Forces 14 118 12 [3,1,11,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step128560
  decide +kernel

theorem step80494 : Forces 14 118 12 [3,1,0,11,6,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step80495 : Forces 14 118 12 [3,1,0,0,6,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step80496 : Forces 14 118 12 [3,1,0,0,6,0,9,8,10,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step80497 : Forces 14 118 12 [3,1,0,0,6,0,9,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42104 : Forces 14 118 11 [3,1,0,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80493⟩, step80494⟩, True.intro⟩, step80495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80496⟩, step80497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80498 : Forces 14 118 12 [3,1,0,0,6,0,9,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80499 : Forces 14 118 12 [3,1,11,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step80500 : Forces 14 118 12 [3,1,0,11,6,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step80501 : Forces 14 118 12 [3,1,0,0,6,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step80502 : Forces 14 118 12 [3,1,0,0,6,0,9,8,11,10,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step128561 : Forces 14 118 13 [3,1,0,0,6,0,9,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step128562 : Forces 14 118 13 [3,1,12,0,6,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128563 : Forces 14 118 13 [3,1,0,12,6,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step128564 : Forces 14 118 13 [3,1,0,0,6,12,9,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step128565 : Forces 14 118 13 [3,1,0,0,6,0,9,8,12,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step80503 : Forces 14 118 12 [3,1,0,0,6,0,9,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step128561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128562⟩, step128563⟩, True.intro⟩, step128564⟩, True.intro⟩, True.intro⟩, step128565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42105 : Forces 14 118 11 [3,1,0,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step80498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80499⟩, step80500⟩, True.intro⟩, step80501⟩, True.intro⟩, True.intro⟩, step80502⟩, True.intro⟩, step80503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42106 : Forces 14 118 11 [3,1,0,0,6,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step22411 : Forces 14 118 10 [3,1,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42101⟩, step42102⟩, True.intro⟩, step42103⟩, True.intro⟩, True.intro⟩, step42104⟩, step42105⟩, step42106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42107 : Forces 14 118 11 [3,1,0,0,6,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step42108 : Forces 14 118 11 [3,1,10,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step42109 : Forces 14 118 11 [3,1,0,10,6,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x6db35491aa4154c9314418834618830c2),(85,p 0x6db354916a4154c831439882c518828c2),(342,p 0x6db2d4914a41344731431882c518828c2),(598,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step42110 : Forces 14 118 11 [3,1,0,0,6,10,0,8,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step80504 : Forces 14 118 12 [3,1,0,0,6,0,10,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step158534 : Forces 14 118 14 [3,1,11,0,6,0,10,8,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step158535 : Forces 14 118 14 [3,1,11,13,6,0,10,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step158536 : Forces 14 118 14 [3,1,11,0,6,13,10,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step172594 : Forces 14 118 15 [3,1,11,0,6,0,10,8,9,13,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step172595 : Forces 14 118 15 [3,1,11,14,6,0,10,8,9,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step172596 : Forces 14 118 15 [3,1,11,0,6,14,10,8,9,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step172597 : Forces 14 118 15 [3,1,11,0,6,0,10,8,9,13,14,5,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step158537 : Forces 14 118 14 [3,1,11,0,6,0,10,8,9,13,0,5,2] [] Required := by
  refine splitGap ?_ step172594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172595⟩, True.intro⟩, step172596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158538 : Forces 14 118 14 [3,1,11,0,6,0,10,8,9,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step128566 : Forces 14 118 13 [3,1,11,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step158534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158535⟩, True.intro⟩, step158536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158537⟩, step158538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80505 : Forces 14 118 12 [3,1,11,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step128566
  decide +kernel

theorem step80506 : Forces 14 118 12 [3,1,0,11,6,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step80507 : Forces 14 118 12 [3,1,0,0,6,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step80508 : Forces 14 118 12 [3,1,0,0,6,0,10,8,9,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step80509 : Forces 14 118 12 [3,1,0,0,6,0,10,8,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42111 : Forces 14 118 11 [3,1,0,0,6,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80505⟩, step80506⟩, True.intro⟩, step80507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80508⟩, step80509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42112 : Forces 14 118 11 [3,1,0,0,6,0,0,8,9,10,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42113 : Forces 14 118 11 [3,1,0,0,6,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22412 : Forces 14 118 10 [3,1,0,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42108⟩, step42109⟩, True.intro⟩, step42110⟩, step42111⟩, True.intro⟩, True.intro⟩, step42112⟩, step42113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42114 : Forces 14 118 11 [3,1,0,0,6,0,0,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step42115 : Forces 14 118 11 [3,1,10,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10005 [(132,p 0x6cd5a8d9a941554931478c41862083102),(175,p 0x6cd5a8d9694154c831468a41852082902),(88,p 0x6cd5a8b9494154c831468a41852082902),(658,p 0x6cd5a8b94941344831468a41852082902),(1447,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step42116 : Forces 14 118 11 [3,1,0,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(78,p 0x6cd5a8d9694154c8314418834618830c2),(155,p 0x6cd5a8d9694154c8314418834518828c2),(542,p 0x6cd5a8d9694154c8314398834518828c2),(155,p 0x6cd5a8b94941544831439882c518828c2),(78,p 0x6cd5a8a94941344831439882c518828c2)] ?_
  decide +kernel

theorem step80510 : Forces 14 118 12 [3,1,0,0,6,10,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80511 : Forces 14 118 12 [3,1,11,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x366ad46cc4a0a92730939478c41862083102),(645,p 0x366ad45ca4a0990730839468a41852082902),(1935,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step80512 : Forces 14 118 12 [3,1,0,11,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step128567 : Forces 14 118 13 [3,1,0,0,6,10,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128568 : Forces 14 118 13 [3,1,12,0,6,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128569 : Forces 14 118 13 [3,1,0,12,6,10,11,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(257,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step128570 : Forces 14 118 13 [3,1,0,0,6,10,11,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step128571 : Forces 14 118 13 [3,1,0,0,6,10,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80513 : Forces 14 118 12 [3,1,0,0,6,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128568⟩, step128569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128570⟩, True.intro⟩, step128571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80514 : Forces 14 118 12 [3,1,0,0,6,10,0,8,11,9,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80515 : Forces 14 118 12 [3,1,0,0,6,10,0,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42117 : Forces 14 118 11 [3,1,0,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step80510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80511⟩, step80512⟩, True.intro⟩, True.intro⟩, step80513⟩, True.intro⟩, step80514⟩, True.intro⟩, step80515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80516 : Forces 14 118 12 [3,1,0,0,6,0,10,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80517 : Forces 14 118 12 [3,1,11,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step80518 : Forces 14 118 12 [3,1,0,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x366ad46cb4a0524e4c8314398834518828c2),(257,p 0x366ad45ca4a04a4e44831439882c518828c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step128572 : Forces 14 118 13 [3,1,0,0,6,11,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172598 : Forces 14 118 15 [3,1,12,0,6,11,10,8,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172599 : Forces 14 118 15 [3,1,12,14,6,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step180272 : Forces 14 118 16 [3,1,12,0,6,11,10,8,14,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180273 : Forces 14 118 16 [3,1,12,15,6,11,10,8,14,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step180274 : Forces 14 118 16 [3,1,12,0,6,11,10,8,14,9,15,5,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step172600 : Forces 14 118 15 [3,1,12,0,6,11,10,8,14,9,0,5,2] [] Required := by
  refine splitGap ?_ step180272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172601 : Forces 14 118 15 [3,1,12,0,6,11,10,8,0,9,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step158539 : Forces 14 118 14 [3,1,12,0,6,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step172598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172600⟩, True.intro⟩, step172601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128573 : Forces 14 118 13 [3,1,12,0,6,11,10,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158539
  decide +kernel

theorem step128574 : Forces 14 118 13 [3,1,0,12,6,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step128575 : Forces 14 118 13 [3,1,0,0,6,11,10,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step128576 : Forces 14 118 13 [3,1,0,0,6,11,10,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step80519 : Forces 14 118 12 [3,1,0,0,6,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128573⟩, step128574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128575⟩, True.intro⟩, step128576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80520 : Forces 14 118 12 [3,1,0,0,6,0,10,8,11,9,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step80521 : Forces 14 118 12 [3,1,0,0,6,0,10,8,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42118 : Forces 14 118 11 [3,1,0,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step80516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80517⟩, step80518⟩, True.intro⟩, step80519⟩, True.intro⟩, True.intro⟩, step80520⟩, True.intro⟩, step80521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42119 : Forces 14 118 11 [3,1,0,0,6,0,0,8,10,9,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42120 : Forces 14 118 11 [3,1,0,0,6,0,0,8,0,9,10,5,2] [] Required := by
  refine priced 9999 [(648,p 0x1b2d282a890628f2c518828c2),(185,p 0x1929282688e628d2c518828c2),(93,p 0x1525282288e628d24418820c2),(648,p 0x1525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step22413 : Forces 14 118 10 [3,1,0,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42115⟩, step42116⟩, True.intro⟩, step42117⟩, step42118⟩, True.intro⟩, step42119⟩, True.intro⟩, step42120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42121 : Forces 14 118 11 [3,1,0,0,6,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step42122 : Forces 14 118 11 [3,1,10,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step42123 : Forces 14 118 11 [3,1,0,10,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step42124 : Forces 14 118 11 [3,1,0,0,6,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step80522 : Forces 14 118 12 [3,1,0,0,6,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80523 : Forces 14 118 12 [3,1,11,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b5ca4a04a4e44831458a41852082902),(1,p 0xaa64a503c63142108),(1,p 0x2a99294063182108)] ?_
  decide +kernel

theorem step128577 : Forces 14 118 13 [3,1,0,11,6,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128578 : Forces 14 118 13 [3,1,12,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128579 : Forces 14 118 13 [3,1,0,11,6,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step158540 : Forces 14 118 14 [3,1,0,11,6,0,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158541 : Forces 14 118 14 [3,1,13,11,6,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158542 : Forces 14 118 14 [3,1,0,11,6,13,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158543 : Forces 14 118 14 [3,1,0,11,6,0,10,8,12,13,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x4c831441882c518828c2),(1,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step128580 : Forces 14 118 13 [3,1,0,11,6,0,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step158540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158541⟩, True.intro⟩, True.intro⟩, step158542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128581 : Forces 14 118 13 [3,1,0,11,6,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 10001 [(667,p 0x6cb4a0524e4c831439882c518828c2),(444,p 0x5ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step80524 : Forces 14 118 12 [3,1,0,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128578⟩, True.intro⟩, True.intro⟩, step128579⟩, True.intro⟩, True.intro⟩, step128580⟩, step128581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128582 : Forces 14 118 13 [3,1,0,0,6,11,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step128583 : Forces 14 118 13 [3,1,12,0,6,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128584 : Forces 14 118 13 [3,1,0,12,6,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step128585 : Forces 14 118 13 [3,1,0,0,6,11,10,8,12,0,9,5,2] [] Required := by
  refine priced 9999 [(588,p 0x366a92354814a39134618828c2),(1177,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step128586 : Forces 14 118 13 [3,1,0,0,6,11,10,8,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step80525 : Forces 14 118 12 [3,1,0,0,6,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128583⟩, step128584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128585⟩, step128586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128587 : Forces 14 118 13 [3,1,0,0,6,0,10,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128588 : Forces 14 118 13 [3,1,12,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128589 : Forces 14 118 13 [3,1,0,12,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step128590 : Forces 14 118 13 [3,1,0,0,6,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step128591 : Forces 14 118 13 [3,1,0,0,6,0,10,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step80526 : Forces 14 118 12 [3,1,0,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step128587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128588⟩, step128589⟩, True.intro⟩, step128590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80527 : Forces 14 118 12 [3,1,0,0,6,0,10,8,0,11,9,5,2] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c990628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(278,p 0x5494a078e628b1c318818c2),(556,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step42125 : Forces 14 118 11 [3,1,0,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step80522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80523⟩, step80524⟩, True.intro⟩, step80525⟩, True.intro⟩, True.intro⟩, step80526⟩, step80527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80528 : Forces 14 118 12 [3,1,0,0,6,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step80529 : Forces 14 118 12 [3,1,11,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b2d4914a41344731468a41852082902),(3,p 0xb94a4913463142908),(1,p 0x52944463182908),(3,p 0x52944463182108)] ?_
  decide +kernel

theorem step80530 : Forces 14 118 12 [3,1,0,11,6,0,0,8,10,0,9,5,2] [] Required := by
  refine priced 10000 [(222,p 0x1b35491aa4154c9314418834618830c2),(667,p 0x1b354916a4134c831439882c518828c2),(444,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step80531 : Forces 14 118 12 [3,1,0,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1b35491aa41524e612729134618830c2),(833,p 0x5ca52488e730b1c318818c2),(278,p 0xa52888e730b1c318818c2)] ?_
  decide +kernel

theorem step80532 : Forces 14 118 12 [3,1,0,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine priced 10003 [(244,p 0x1b35491aa40a51c992629134618828c2),(488,p 0x1b354918a40a51c992628f2c518828c2),(975,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step80533 : Forces 14 118 12 [3,1,0,0,6,0,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step42126 : Forces 14 118 11 [3,1,0,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step80528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80529⟩, step80530⟩, True.intro⟩, step80531⟩, step80532⟩, True.intro⟩, True.intro⟩, step80533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42127 : Forces 14 118 11 [3,1,0,0,6,0,0,8,0,10,9,5,2] [] Required := by
  refine priced 9999 [(648,p 0x1b2d282a890628f2c518828c2),(185,p 0x1929282688e628d2c518828c2),(93,p 0x1525282288e628d24418820c2),(648,p 0x1525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step22414 : Forces 14 118 10 [3,1,0,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42122⟩, step42123⟩, True.intro⟩, step42124⟩, step42125⟩, True.intro⟩, step42126⟩, step42127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12127 : Forces 14 118 9 [3,1,0,0,6,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22408⟩, step22409⟩, True.intro⟩, step22410⟩, step22411⟩, True.intro⟩, step22412⟩, step22413⟩, step22414⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
