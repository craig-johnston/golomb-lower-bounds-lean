import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45305 : Forces 13 101 9 [2,1,0,0,7,0,0,6,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step45306 : Forces 13 101 9 [2,1,8,0,7,0,0,6,0,5,0,4] [] Required := by
  refine priced 10003 [(625,p 0x64c5a8c9894154c831468a41852082902),(417,p 0x64c5a8b94941344831468a41852082902),(625,p 0x192d6a12948f3463142108),(833,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step45307 : Forces 13 101 9 [2,1,0,8,7,0,0,6,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93467 : Forces 13 101 10 [2,1,0,0,7,8,0,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step93468 : Forces 13 101 10 [2,1,9,0,7,8,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step93469 : Forces 13 101 10 [2,1,0,9,7,8,0,6,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93470 : Forces 13 101 10 [2,1,0,0,7,8,9,6,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step93471 : Forces 13 101 10 [2,1,0,0,7,8,0,6,9,5,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step156448 : Forces 13 101 11 [2,1,0,0,7,8,0,6,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156449 : Forces 13 101 11 [2,1,10,0,7,8,0,6,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156450 : Forces 13 101 11 [2,1,0,10,7,8,0,6,0,5,9,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step156451 : Forces 13 101 11 [2,1,0,0,7,8,10,6,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step156452 : Forces 13 101 11 [2,1,0,0,7,8,0,6,10,5,9,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step93472 : Forces 13 101 10 [2,1,0,0,7,8,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step156448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156449⟩, step156450⟩, True.intro⟩, True.intro⟩, step156451⟩, True.intro⟩, step156452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45308 : Forces 13 101 9 [2,1,0,0,7,8,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93468⟩, step93469⟩, True.intro⟩, True.intro⟩, step93470⟩, True.intro⟩, step93471⟩, True.intro⟩, step93472⟩, True.intro⟩
  decide +kernel

theorem step93473 : Forces 13 101 10 [2,1,0,0,7,0,8,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step93474 : Forces 13 101 10 [2,1,9,0,7,0,8,6,0,5,0,4] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(1053,p 0xb5ac318c),(526,p 0x5ad6)] ?_
  decide +kernel

theorem step93475 : Forces 13 101 10 [2,1,0,9,7,0,8,6,0,5,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step93476 : Forces 13 101 10 [2,1,0,0,7,9,8,6,0,5,0,4] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step93477 : Forces 13 101 10 [2,1,0,0,7,0,8,6,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step93478 : Forces 13 101 10 [2,1,0,0,7,0,8,6,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step45309 : Forces 13 101 9 [2,1,0,0,7,0,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93474⟩, step93475⟩, True.intro⟩, step93476⟩, True.intro⟩, True.intro⟩, step93477⟩, True.intro⟩, step93478⟩, True.intro⟩
  decide +kernel

theorem step45310 : Forces 13 101 9 [2,1,0,0,7,0,0,6,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93479 : Forces 13 101 10 [2,1,0,0,7,0,0,6,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93480 : Forces 13 101 10 [2,1,9,0,7,0,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step156453 : Forces 13 101 11 [2,1,0,9,7,0,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step156454 : Forces 13 101 11 [2,1,10,9,7,0,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step156455 : Forces 13 101 11 [2,1,0,9,7,10,0,6,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step156456 : Forces 13 101 11 [2,1,0,9,7,0,10,6,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step156457 : Forces 13 101 11 [2,1,0,9,7,0,0,6,10,5,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step93481 : Forces 13 101 10 [2,1,0,9,7,0,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156454⟩, True.intro⟩, True.intro⟩, step156455⟩, step156456⟩, True.intro⟩, step156457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156458 : Forces 13 101 11 [2,1,0,0,7,9,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156459 : Forces 13 101 11 [2,1,10,0,7,9,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step156460 : Forces 13 101 11 [2,1,0,10,7,9,0,6,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step156461 : Forces 13 101 11 [2,1,0,0,7,9,10,6,0,5,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step156462 : Forces 13 101 11 [2,1,0,0,7,9,0,6,10,5,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step93482 : Forces 13 101 10 [2,1,0,0,7,9,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156459⟩, step156460⟩, True.intro⟩, True.intro⟩, step156461⟩, True.intro⟩, step156462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156463 : Forces 13 101 11 [2,1,0,0,7,0,9,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156464 : Forces 13 101 11 [2,1,10,0,7,0,9,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step156465 : Forces 13 101 11 [2,1,0,10,7,0,9,6,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step156466 : Forces 13 101 11 [2,1,0,0,7,10,9,6,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step156467 : Forces 13 101 11 [2,1,0,0,7,0,9,6,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93483 : Forces 13 101 10 [2,1,0,0,7,0,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156464⟩, step156465⟩, True.intro⟩, step156466⟩, True.intro⟩, True.intro⟩, step156467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93484 : Forces 13 101 10 [2,1,0,0,7,0,0,6,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step45311 : Forces 13 101 9 [2,1,0,0,7,0,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step93479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93480⟩, step93481⟩, True.intro⟩, step93482⟩, step93483⟩, True.intro⟩, step93484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20019 : Forces 13 101 8 [2,1,0,0,7,0,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step45305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45306⟩, step45307⟩, True.intro⟩, step45308⟩, step45309⟩, True.intro⟩, step45310⟩, True.intro⟩, step45311⟩, True.intro⟩
  decide +kernel

theorem step45312 : Forces 13 101 9 [2,1,0,0,0,7,0,6,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45313 : Forces 13 101 9 [2,1,8,0,0,7,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(339,p 0x64c5a8c98941528e62678c41862083102),(1017,p 0x64c5a8a94941120e61a58841842082102),(508,p 0x64c5a8a9294111ce61a2108),(339,p 0x16b58739c294a),(848,p 0xb5ac294a)] ?_
  decide +kernel

theorem step93485 : Forces 13 101 10 [2,1,0,8,0,7,0,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93486 : Forces 13 101 10 [2,1,9,8,0,7,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step93487 : Forces 13 101 10 [2,1,0,8,9,7,0,6,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93488 : Forces 13 101 10 [2,1,0,8,0,7,9,6,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93489 : Forces 13 101 10 [2,1,0,8,0,7,0,6,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156468 : Forces 13 101 11 [2,1,0,8,0,7,0,6,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156469 : Forces 13 101 11 [2,1,10,8,0,7,0,6,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156470 : Forces 13 101 11 [2,1,0,8,10,7,0,6,0,5,9,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step238128 : Forces 13 101 12 [2,1,0,8,0,7,10,6,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238129 : Forces 13 101 12 [2,1,11,8,0,7,10,6,0,5,9,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step238130 : Forces 13 101 12 [2,1,0,8,11,7,10,6,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step238131 : Forces 13 101 12 [2,1,0,8,0,7,10,6,11,5,9,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step156471 : Forces 13 101 11 [2,1,0,8,0,7,10,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step238128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238129⟩, True.intro⟩, step238130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156472 : Forces 13 101 11 [2,1,0,8,0,7,0,6,10,5,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93490 : Forces 13 101 10 [2,1,0,8,0,7,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step156468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156469⟩, True.intro⟩, step156470⟩, True.intro⟩, step156471⟩, True.intro⟩, step156472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45314 : Forces 13 101 9 [2,1,0,8,0,7,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93486⟩, True.intro⟩, step93487⟩, True.intro⟩, step93488⟩, True.intro⟩, step93489⟩, True.intro⟩, step93490⟩, True.intro⟩
  decide +kernel

theorem step93491 : Forces 13 101 10 [2,1,0,0,8,7,0,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step93492 : Forces 13 101 10 [2,1,9,0,8,7,0,6,0,5,0,4] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step93493 : Forces 13 101 10 [2,1,0,9,8,7,0,6,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step93494 : Forces 13 101 10 [2,1,0,0,8,7,9,6,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step93495 : Forces 13 101 10 [2,1,0,0,8,7,0,6,9,5,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step156473 : Forces 13 101 11 [2,1,0,0,8,7,0,6,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156474 : Forces 13 101 11 [2,1,10,0,8,7,0,6,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156475 : Forces 13 101 11 [2,1,0,10,8,7,0,6,0,5,9,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step238132 : Forces 13 101 12 [2,1,0,0,8,7,10,6,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step238133 : Forces 13 101 12 [2,1,11,0,8,7,10,6,0,5,9,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step238134 : Forces 13 101 12 [2,1,0,11,8,7,10,6,0,5,9,4] [] Required := by
  refine priced 9997 [(278,p 0x19312816938a4984a4a34618830c2),(555,p 0xc98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step238135 : Forces 13 101 12 [2,1,0,0,8,7,10,6,11,5,9,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step156476 : Forces 13 101 11 [2,1,0,0,8,7,10,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step238132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238133⟩, step238134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156477 : Forces 13 101 11 [2,1,0,0,8,7,0,6,10,5,9,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step93496 : Forces 13 101 10 [2,1,0,0,8,7,0,6,0,5,9,4] [] Required := by
  refine splitGap ?_ step156473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156474⟩, step156475⟩, True.intro⟩, True.intro⟩, step156476⟩, True.intro⟩, step156477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45315 : Forces 13 101 9 [2,1,0,0,8,7,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93492⟩, step93493⟩, True.intro⟩, True.intro⟩, step93494⟩, True.intro⟩, step93495⟩, True.intro⟩, step93496⟩, True.intro⟩
  decide +kernel

theorem step93497 : Forces 13 101 10 [2,1,0,0,0,7,8,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step93498 : Forces 13 101 10 [2,1,9,0,0,7,8,6,0,5,0,4] [] Required := by
  refine priced 10001 [(89,p 0x3262d464c4a0624e2d262a89041882083902),(415,p 0x19316a2a525025271e58841842082102),(1069,p 0xc98b51529281e58841842082102),(415,p 0xc98b51529281e2108),(475,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step93499 : Forces 13 101 10 [2,1,0,9,0,7,8,6,0,5,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(625,p 0x19316a2e525025271e314824418820c2),(208,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step93500 : Forces 13 101 10 [2,1,0,0,9,7,8,6,0,5,0,4] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step93501 : Forces 13 101 10 [2,1,0,0,0,7,8,6,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step93502 : Forces 13 101 10 [2,1,0,0,0,7,8,6,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step45316 : Forces 13 101 9 [2,1,0,0,0,7,8,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93498⟩, step93499⟩, step93500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93501⟩, True.intro⟩, step93502⟩, True.intro⟩
  decide +kernel

theorem step45317 : Forces 13 101 9 [2,1,0,0,0,7,0,6,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93503 : Forces 13 101 10 [2,1,0,0,0,7,0,6,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93504 : Forces 13 101 10 [2,1,9,0,0,7,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step156478 : Forces 13 101 11 [2,1,0,9,0,7,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156479 : Forces 13 101 11 [2,1,10,9,0,7,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step156480 : Forces 13 101 11 [2,1,0,9,10,7,0,6,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step156481 : Forces 13 101 11 [2,1,0,9,0,7,10,6,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step156482 : Forces 13 101 11 [2,1,0,9,0,7,0,6,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93505 : Forces 13 101 10 [2,1,0,9,0,7,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156479⟩, True.intro⟩, step156480⟩, True.intro⟩, step156481⟩, True.intro⟩, step156482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156483 : Forces 13 101 11 [2,1,0,0,9,7,0,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156484 : Forces 13 101 11 [2,1,10,0,9,7,0,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step238136 : Forces 13 101 12 [2,1,0,10,9,7,0,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238137 : Forces 13 101 12 [2,1,11,10,9,7,0,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step238138 : Forces 13 101 12 [2,1,0,10,9,7,11,6,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step238139 : Forces 13 101 12 [2,1,0,10,9,7,0,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step156485 : Forces 13 101 11 [2,1,0,10,9,7,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step238136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238138⟩, True.intro⟩, step238139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156486 : Forces 13 101 11 [2,1,0,0,9,7,10,6,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step156487 : Forces 13 101 11 [2,1,0,0,9,7,0,6,10,5,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step93506 : Forces 13 101 10 [2,1,0,0,9,7,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156484⟩, step156485⟩, True.intro⟩, True.intro⟩, step156486⟩, True.intro⟩, step156487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156488 : Forces 13 101 11 [2,1,0,0,0,7,9,6,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step156489 : Forces 13 101 11 [2,1,10,0,0,7,9,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step238140 : Forces 13 101 12 [2,1,0,10,0,7,9,6,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step238141 : Forces 13 101 12 [2,1,11,10,0,7,9,6,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step429119 : Forces 13 101 15 [2,1,0,10,11,7,9,6,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429120 : Forces 13 101 15 [2,1,14,10,11,7,9,6,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429121 : Forces 13 101 15 [2,1,0,10,11,7,9,6,14,5,8,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step396088 : Forces 13 101 14 [2,1,0,10,11,7,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step429119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333405 : Forces 13 101 13 [2,1,0,10,11,7,9,6,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step396088
  decide +kernel

theorem step238142 : Forces 13 101 12 [2,1,0,10,11,7,9,6,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step333405
  decide +kernel

theorem step238143 : Forces 13 101 12 [2,1,0,10,0,7,9,6,11,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step156490 : Forces 13 101 11 [2,1,0,10,0,7,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step238140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238141⟩, True.intro⟩, step238142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156491 : Forces 13 101 11 [2,1,0,0,10,7,9,6,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step156492 : Forces 13 101 11 [2,1,0,0,0,7,9,6,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step93507 : Forces 13 101 10 [2,1,0,0,0,7,9,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step156488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156489⟩, step156490⟩, step156491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93508 : Forces 13 101 10 [2,1,0,0,0,7,0,6,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45318 : Forces 13 101 9 [2,1,0,0,0,7,0,6,0,5,8,4] [] Required := by
  refine splitGap ?_ step93503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93504⟩, step93505⟩, step93506⟩, True.intro⟩, step93507⟩, True.intro⟩, step93508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20020 : Forces 13 101 8 [2,1,0,0,0,7,0,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step45312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45313⟩, step45314⟩, step45315⟩, True.intro⟩, step45316⟩, True.intro⟩, step45317⟩, True.intro⟩, step45318⟩, True.intro⟩
  decide +kernel

theorem step45319 : Forces 13 101 9 [2,1,0,0,0,0,7,6,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step45320 : Forces 13 101 9 [2,1,8,0,0,0,7,6,0,5,0,4] [] Required := by
  refine priced 10001 [(192,p 0x64c5a8b94940949c8a268a41852082902),(1154,p 0x64c5a8b94940949c89e58841842082102),(192,p 0x64c5a8a94940949c89e58841842082102),(193,p 0xc98b50a4a489a58841842082102),(577,p 0xc96b5094a47962108)] ?_
  decide +kernel

theorem step93509 : Forces 13 101 10 [2,1,0,8,0,0,7,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step93510 : Forces 13 101 10 [2,1,9,8,0,0,7,6,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step93511 : Forces 13 101 10 [2,1,0,8,9,0,7,6,0,5,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step93512 : Forces 13 101 10 [2,1,0,8,0,9,7,6,0,5,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93513 : Forces 13 101 10 [2,1,0,8,0,0,7,6,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step93514 : Forces 13 101 10 [2,1,0,8,0,0,7,6,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45321 : Forces 13 101 9 [2,1,0,8,0,0,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93510⟩, True.intro⟩, step93511⟩, step93512⟩, True.intro⟩, True.intro⟩, step93513⟩, True.intro⟩, step93514⟩, True.intro⟩
  decide +kernel

theorem step93515 : Forces 13 101 10 [2,1,0,0,8,0,7,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step93516 : Forces 13 101 10 [2,1,9,0,8,0,7,6,0,5,0,4] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(1053,p 0xb5ac318c),(526,p 0x5ad6)] ?_
  decide +kernel

theorem step93517 : Forces 13 101 10 [2,1,0,9,8,0,7,6,0,5,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step93518 : Forces 13 101 10 [2,1,0,0,8,9,7,6,0,5,0,4] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step93519 : Forces 13 101 10 [2,1,0,0,8,0,7,6,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step93520 : Forces 13 101 10 [2,1,0,0,8,0,7,6,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45322 : Forces 13 101 9 [2,1,0,0,8,0,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93516⟩, step93517⟩, True.intro⟩, step93518⟩, True.intro⟩, True.intro⟩, step93519⟩, True.intro⟩, step93520⟩, True.intro⟩
  decide +kernel

theorem step93521 : Forces 13 101 10 [2,1,0,0,0,8,7,6,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step93522 : Forces 13 101 10 [2,1,9,0,0,8,7,6,0,5,0,4] [] Required := by
  refine priced 10001 [(89,p 0x3262d464c4a0624e2d262a89041882083902),(415,p 0x19316a2a525025271e58841842082102),(1069,p 0xc98b51529281e58841842082102),(415,p 0xc98b51529281e2108),(475,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step93523 : Forces 13 101 10 [2,1,0,9,0,8,7,6,0,5,0,4] [] Required := by
  refine priced 10000 [(435,p 0x3262d464c4a05a4e292622414834618828c2),(869,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93524 : Forces 13 101 10 [2,1,0,0,9,8,7,6,0,5,0,4] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step93525 : Forces 13 101 10 [2,1,0,0,0,8,7,6,9,5,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step93526 : Forces 13 101 10 [2,1,0,0,0,8,7,6,0,5,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45323 : Forces 13 101 9 [2,1,0,0,0,8,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step93521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93522⟩, step93523⟩, step93524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93525⟩, True.intro⟩, step93526⟩, True.intro⟩
  decide +kernel

theorem step45324 : Forces 13 101 9 [2,1,0,0,0,0,7,6,8,5,0,4] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step45325 : Forces 13 101 9 [2,1,0,0,0,0,7,6,0,5,8,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step20021 : Forces 13 101 8 [2,1,0,0,0,0,7,6,0,5,0,4] [] Required := by
  refine splitGap ?_ step45319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45320⟩, step45321⟩, step45322⟩, step45323⟩, True.intro⟩, True.intro⟩, step45324⟩, True.intro⟩, step45325⟩, True.intro⟩
  decide +kernel

theorem step20022 : Forces 13 101 8 [2,1,0,0,0,0,0,6,7,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
