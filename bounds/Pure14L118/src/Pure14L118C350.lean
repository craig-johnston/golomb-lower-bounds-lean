import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8015 : Forces 14 118 9 [1,3,0,0,0,6,0,7,0,5,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a49cc44f34518828c2),(2,p 0x36d9ab51529282641cc3cd24418820c2),(2,p 0xd9ab59325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16490 : Forces 14 118 10 [1,3,8,0,0,6,0,7,0,5,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16491 : Forces 14 118 10 [1,3,8,9,0,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a9273111ca40c51852882942),(1,p 0x1b6cd5a8a94941320e61e3148),(1,p 0x6b18)] ?_
  decide +kernel

theorem step16492 : Forces 14 118 10 [1,3,8,0,9,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 9999 [(127,p 0xdb66ad46cd4a0b94730939478c41862083102),(379,p 0xdb66ad46cc4a0a94730939478c41862083102),(380,p 0xdb66ad45cb4a0990730839468a41852082902),(1139,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step16493 : Forces 14 118 10 [1,3,8,0,0,6,9,7,0,5,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0x6db356a2a525025272268841842082102),(555,p 0x6db356a2a525025271e68841842082102),(556,p 0x6db2d6a2a525025271e58841842082102),(555,p 0x36b96b51525281e2108)] ?_
  decide +kernel

theorem step16494 : Forces 14 118 10 [1,3,8,0,0,6,0,7,9,5,0,0,2] [] Required := by
  refine priced 9998 [(508,p 0xdb66ad435691ab41728e62268c41862083102),(339,p 0xdb66ad42d6916b41528e62268c41852082902),(85,p 0x36d96b51324e61a48841842082102),(85,p 0xd9ab5911ce61a2108),(85,p 0xd96b5911ce61a2108),(1017,p 0x6b18)] ?_
  decide +kernel

theorem step16495 : Forces 14 118 10 [1,3,8,0,0,6,0,7,0,5,9,0,2] [] Required := by
  refine priced 9999 [(41,p 0xd9ac58d628d9a941728e62268c41862083102),(779,p 0xd9ac58d628b96941324e62268a41842082102),(532,p 0xd9ac58d628b94941120e61e68a41842082102),(164,p 0x1b358b2a4a504483986922106),(533,p 0xd630294a)] ?_
  decide +kernel

theorem step16496 : Forces 14 118 10 [1,3,8,0,0,6,0,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 11 13 11 ?_
  decide +kernel

theorem step8016 : Forces 14 118 9 [1,3,8,0,0,6,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16491⟩, step16492⟩, True.intro⟩, step16493⟩, True.intro⟩, step16494⟩, True.intro⟩, step16495⟩, step16496⟩, True.intro⟩
  decide +kernel

theorem step8017 : Forces 14 118 9 [1,3,0,8,0,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cd5a8d9a941528e622414834618830c2),(833,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step16497 : Forces 14 118 10 [1,3,0,0,8,6,0,7,0,5,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16498 : Forces 14 118 10 [1,3,9,0,8,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 9999 [(127,p 0xdb66ad46cd4a0b94730939478c41862083102),(379,p 0xdb66ad46cc4a0a94730939478c41862083102),(380,p 0xdb66ad45cb4a0990730839468a41852082902),(1139,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step16499 : Forces 14 118 10 [1,3,0,9,8,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0x6db356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step16500 : Forces 14 118 10 [1,3,0,0,8,6,9,7,0,5,0,0,2] [] Required := by
  refine priced 10006 [(261,p 0xdb66ad46cd4a05a4e2d261492913c718838c2),(814,p 0x36d9ab515292812938d24418820c2),(228,p 0x36d9ab515292812938b24318818c2),(98,p 0x6cb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step16501 : Forces 14 118 10 [1,3,0,0,8,6,0,7,9,5,0,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step16502 : Forces 14 118 10 [1,3,0,0,8,6,0,7,0,5,9,0,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step30457 : Forces 14 118 11 [1,3,0,0,8,6,0,7,0,5,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step30458 : Forces 14 118 11 [1,3,10,0,8,6,0,7,0,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step30459 : Forces 14 118 11 [1,3,0,10,8,6,0,7,0,5,0,9,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a92730939441c834618830c2),(370,p 0x366ad45ca4a0990730839439c82c518828c2),(370,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step30460 : Forces 14 118 11 [1,3,0,0,8,6,10,7,0,5,0,9,2] [] Required := by
  refine priced 9997 [(270,p 0x366ad46cd4a05a4e29261492913c618830c2),(901,p 0xd9ab515292812938d24418820c2),(180,p 0xd9ab515292812938b24318818c2),(361,p 0x18c6)] ?_
  decide +kernel

theorem step30461 : Forces 14 118 11 [1,3,0,0,8,6,0,7,10,5,0,9,2] [] Required := by
  refine priced 10004 [(690,p 0x366ad4356918b41528e612728f34618830c2),(115,p 0x1b356a1ab49320e60e728d24418820c2),(344,p 0x6cb5a878e73091c318818c2)] ?_
  decide +kernel

theorem step30462 : Forces 14 118 11 [1,3,0,0,8,6,0,7,0,5,10,9,2] [] Required := by
  refine priced 9998 [(161,p 0xd9a941728e612729134618830c2),(968,p 0xb94941120e60e728d24418820c2),(323,p 0xa94941120e60e728d24318818c2),(322,p 0x54a4a0890730b1c318818c2)] ?_
  decide +kernel

theorem step16503 : Forces 14 118 10 [1,3,0,0,8,6,0,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step30457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30458⟩, step30459⟩, True.intro⟩, True.intro⟩, step30460⟩, True.intro⟩, step30461⟩, True.intro⟩, step30462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8018 : Forces 14 118 9 [1,3,0,0,8,6,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16498⟩, step16499⟩, True.intro⟩, True.intro⟩, step16500⟩, True.intro⟩, step16501⟩, True.intro⟩, step16502⟩, step16503⟩, True.intro⟩
  decide +kernel

theorem step8019 : Forces 14 118 9 [1,3,0,0,0,6,8,7,0,5,0,0,2] [] Required := by
  refine priced 10001 [(351,p 0x1b6cd5a8b94940a49c4a4c44f2c418820c2),(351,p 0x1b6cd5a8a94940a49c4a4c44d24418820c2),(175,p 0xdb66ad454a4a04a4e44d24418820c2),(527,p 0xdb66ad454a4a04a4e3cd24418820c2),(175,p 0xdb66ad454a4a04a4e3cd24318818c2),(175,p 0x6cb5ac52523c91c318818c2)] ?_
  decide +kernel

theorem step8020 : Forces 14 118 9 [1,3,0,0,0,6,0,7,8,5,0,0,2] [] Required := by
  refine priced 10001 [(617,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(124,p 0x1b6cd5a86ad235682a51cc3cd34518828c2),(123,p 0x6db2d6a2a49cc34924418820c2)] ?_
  decide +kernel

theorem step8021 : Forces 14 118 9 [1,3,0,0,0,6,0,7,0,5,8,0,2] [] Required := by
  refine priced 10000 [(225,p 0x1b358b1ac51b35282e51cc4d134618830c2),(90,p 0x1b358b1ac51729282641cc44d2c418820c2),(226,p 0x1b358b1ac51729282641cc3cd2c418820c2),(180,p 0x1b358b1ac51729282241cc3cd2c418820c2),(315,p 0x1b358b1ac51729282241cc3cd24418820c2),(90,p 0x1b358b1ac51729282241cc3cd24318818c2),(45,p 0x1b358b1ac51729282241cc3cb24318818c2),(315,p 0x1b358b1ac51529282241cc3cb24318818c2),(46,p 0xd9ac59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16504 : Forces 14 118 10 [1,3,0,0,0,6,0,7,0,5,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step56325 : Forces 14 118 12 [1,3,9,0,0,6,0,7,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step56326 : Forces 14 118 12 [1,3,9,11,0,6,0,7,0,5,0,8,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step164370 : Forces 14 118 15 [1,3,9,0,11,6,0,7,0,5,0,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step164371 : Forces 14 118 15 [1,3,9,14,11,6,0,7,0,5,0,8,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step175061 : Forces 14 118 16 [1,3,9,0,11,6,14,7,0,5,0,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175062 : Forces 14 118 16 [1,3,9,15,11,6,14,7,0,5,0,8,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step175063 : Forces 14 118 16 [1,3,9,0,11,6,14,7,15,5,0,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step175064 : Forces 14 118 16 [1,3,9,0,11,6,14,7,0,5,15,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step164372 : Forces 14 118 15 [1,3,9,0,11,6,14,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step175061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175063⟩, True.intro⟩, step175064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164373 : Forces 14 118 15 [1,3,9,0,11,6,0,7,14,5,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step164374 : Forces 14 118 15 [1,3,9,0,11,6,0,7,0,5,14,8,2] [] Required := by
  refine priced 5 [(1,p 0x5ca4a0890730739458841842082102)] ?_
  decide +kernel

theorem step138394 : Forces 14 118 14 [1,3,9,0,11,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step164370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164371⟩, True.intro⟩, True.intro⟩, step164372⟩, True.intro⟩, step164373⟩, True.intro⟩, step164374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96801 : Forces 14 118 13 [1,3,9,0,11,6,0,7,0,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step138394
  decide +kernel

theorem step56327 : Forces 14 118 12 [1,3,9,0,11,6,0,7,0,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step96801
  decide +kernel

theorem step164375 : Forces 14 118 15 [1,3,9,0,0,6,11,7,0,5,0,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step164376 : Forces 14 118 15 [1,3,9,14,0,6,11,7,0,5,0,8,2] [] Required := by
  refine priced 10002 [(357,p 0x1b356a365a5029271493111ca40c51862883142),(1072,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step175065 : Forces 14 118 16 [1,3,9,0,14,6,11,7,0,5,0,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175066 : Forces 14 118 16 [1,3,9,15,14,6,11,7,0,5,0,8,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step175067 : Forces 14 118 16 [1,3,9,0,14,6,11,7,15,5,0,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step175068 : Forces 14 118 16 [1,3,9,0,14,6,11,7,0,5,15,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step164377 : Forces 14 118 15 [1,3,9,0,14,6,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step175065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175067⟩, True.intro⟩, step175068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164378 : Forces 14 118 15 [1,3,9,0,0,6,11,7,14,5,0,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a1e58841842082102),(1428,p 0x2d6b1a2108),(1429,p 0x162108)] ?_
  decide +kernel

theorem step164379 : Forces 14 118 15 [1,3,9,0,0,6,11,7,0,5,14,8,2] [] Required := by
  refine collision 5 8 10 13 24 ?_
  decide +kernel

theorem step138395 : Forces 14 118 14 [1,3,9,0,0,6,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step164375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164376⟩, step164377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164378⟩, True.intro⟩, step164379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96802 : Forces 14 118 13 [1,3,9,0,0,6,11,7,0,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step138395
  decide +kernel

theorem step56328 : Forces 14 118 12 [1,3,9,0,0,6,11,7,0,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step96802
  decide +kernel

theorem step56329 : Forces 14 118 12 [1,3,9,0,0,6,0,7,11,5,0,8,2] [] Required := by
  refine priced 33 [(2,p 0x366ad435691ab41528e62678c41862083102),(1,p 0xd98b51320e61a58841842082102),(1,p 0x365ad44483986922106)] ?_
  decide +kernel

theorem step56330 : Forces 14 118 12 [1,3,9,0,0,6,0,7,0,5,11,8,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step30463 : Forces 14 118 11 [1,3,9,0,0,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56326⟩, step56327⟩, True.intro⟩, step56328⟩, True.intro⟩, step56329⟩, True.intro⟩, step56330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16505 : Forces 14 118 10 [1,3,9,0,0,6,0,7,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30463
  decide +kernel

theorem step16506 : Forces 14 118 10 [1,3,0,9,0,6,0,7,0,5,0,8,2] [] Required := by
  refine priced 10005 [(93,p 0x6cd5a8d9a941728e626414834618830c2),(231,p 0x6cd5a8d9a941728e622414834618830c2),(93,p 0x6cd5a8d96941528e622414834618830c2),(139,p 0x6cd5a8b94941320e61e31482c418820c2),(509,p 0x6cd5a8a94941320e61e314824418820c2),(139,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step56331 : Forces 14 118 12 [1,3,0,0,9,6,0,7,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step56332 : Forces 14 118 12 [1,3,11,0,9,6,0,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step56333 : Forces 14 118 12 [1,3,0,11,9,6,0,7,0,5,0,8,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x1b356a2a52504c839841ca24418820c2),(334,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step96803 : Forces 14 118 13 [1,3,0,0,9,6,11,7,0,5,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96804 : Forces 14 118 13 [1,3,12,0,9,6,11,7,0,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step96805 : Forces 14 118 13 [1,3,0,12,9,6,11,7,0,5,0,8,2] [] Required := by
  refine priced 9998 [(278,p 0x6cd5a8d96940a49c4a4c34618830c2),(555,p 0x6cd5a8d96940a49c4a4c34518828c2),(278,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step96806 : Forces 14 118 13 [1,3,0,0,9,6,11,7,12,5,0,8,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96807 : Forces 14 118 13 [1,3,0,0,9,6,11,7,0,5,12,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56334 : Forces 14 118 12 [1,3,0,0,9,6,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96804⟩, step96805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96806⟩, True.intro⟩, step96807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56335 : Forces 14 118 12 [1,3,0,0,9,6,0,7,11,5,0,8,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56336 : Forces 14 118 12 [1,3,0,0,9,6,0,7,0,5,11,8,2] [] Required := by
  refine priced 10000 [(256,p 0xd96941320e610728d2c518828c2),(513,p 0xb94941120e610728d2c418820c2),(1026,p 0xb94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step30464 : Forces 14 118 11 [1,3,0,0,9,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56332⟩, step56333⟩, True.intro⟩, True.intro⟩, step56334⟩, True.intro⟩, step56335⟩, True.intro⟩, step56336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16507 : Forces 14 118 10 [1,3,0,0,9,6,0,7,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30464
  decide +kernel

theorem step16508 : Forces 14 118 10 [1,3,0,0,0,6,9,7,0,5,0,8,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step16509 : Forces 14 118 10 [1,3,0,0,0,6,0,7,9,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad235682e51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34518828c2),(1,p 0x41ce2c91c318818c2)] ?_
  decide +kernel

theorem step16510 : Forces 14 118 10 [1,3,0,0,0,6,0,7,0,5,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step8022 : Forces 14 118 9 [1,3,0,0,0,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step16504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16505⟩, step16506⟩, step16507⟩, True.intro⟩, step16508⟩, True.intro⟩, step16509⟩, True.intro⟩, step16510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3377 : Forces 14 118 8 [1,3,0,0,0,6,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step8015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8016⟩, step8017⟩, step8018⟩, True.intro⟩, step8019⟩, True.intro⟩, step8020⟩, True.intro⟩, step8021⟩, step8022⟩, True.intro⟩
  decide +kernel

theorem step3378 : Forces 14 118 8 [1,3,0,0,0,6,0,0,7,5,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9ab50d5a4baa51cc4cf34618830c2),(263,p 0x36d9ab50d5a4aaa49cc3cd24418820c2),(264,p 0x36d9ab50d5a4aa641cc3cd24418820c2),(526,p 0xc63018c6)] ?_
  decide +kernel

theorem step3379 : Forces 14 118 8 [1,3,0,0,0,6,0,0,0,5,7,0,2] [] Required := by
  refine priced 10004 [(455,p 0x366b16358a36baa49cc44f34518828c2),(568,p 0x366b16358a2eaa241cc3cd24418820c2),(341,p 0x366b16358a2eaa241cc3cd24318818c2),(227,p 0x1b358b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step8023 : Forces 14 118 9 [1,3,0,0,0,6,0,0,0,5,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step30465 : Forces 14 118 11 [1,3,8,0,0,6,0,0,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step30466 : Forces 14 118 11 [1,3,8,10,0,6,0,0,0,5,0,7,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a8daea9473111ca40c51862883142),(223,p 0x6cd5a8daa990730f18a40a51852882942),(555,p 0xd9ab51555320e61e3148),(222,p 0xd9ab51555120e61e3148),(556,p 0x9a239ce)] ?_
  decide +kernel

theorem step30467 : Forces 14 118 11 [1,3,8,0,10,6,0,0,0,5,0,7,2] [] Required := by
  refine priced 10003 [(625,p 0x6cd5a8daea92730839478c41862083102),(313,p 0x6cd5a8aaa890730739468841842082102),(312,p 0x2d6b2689e39cc),(1563,p 0xb5ac9a239ce),(312,p 0x4210)] ?_
  decide +kernel

theorem step30468 : Forces 14 118 11 [1,3,8,0,0,6,10,0,0,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step138396 : Forces 14 118 14 [1,3,8,0,0,6,0,10,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step138397 : Forces 14 118 14 [1,3,8,13,0,6,0,10,0,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282241cc3c62902946),(1,p 0x6cb5a8a94941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step164380 : Forces 14 118 15 [1,3,8,0,13,6,0,10,0,5,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step164381 : Forces 14 118 15 [1,3,8,14,13,6,0,10,0,5,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step164382 : Forces 14 118 15 [1,3,8,0,13,6,14,10,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a068841842082102)] ?_
  decide +kernel

theorem step164383 : Forces 14 118 15 [1,3,8,0,13,6,0,10,14,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step164384 : Forces 14 118 15 [1,3,8,0,13,6,0,10,0,5,14,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step138398 : Forces 14 118 14 [1,3,8,0,13,6,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step164380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164381⟩, True.intro⟩, True.intro⟩, step164382⟩, True.intro⟩, step164383⟩, True.intro⟩, step164384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138399 : Forces 14 118 14 [1,3,8,0,0,6,13,10,0,5,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529281e58841842082102),(1666,p 0x2529162108)] ?_
  decide +kernel

theorem step138400 : Forces 14 118 14 [1,3,8,0,0,6,0,10,13,5,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51120e61a58841842082102),(1666,p 0x1ce7162108),(1667,p 0x739c294a)] ?_
  decide +kernel

theorem step138401 : Forces 14 118 14 [1,3,8,0,0,6,0,10,0,5,13,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xa94941120e61a58841842082102),(1428,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step96808 : Forces 14 118 13 [1,3,8,0,0,6,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138397⟩, step138398⟩, True.intro⟩, step138399⟩, True.intro⟩, step138400⟩, True.intro⟩, step138401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56337 : Forces 14 118 12 [1,3,8,0,0,6,0,10,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step96808
  decide +kernel

theorem step30469 : Forces 14 118 11 [1,3,8,0,0,6,0,10,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step56337
  decide +kernel

theorem step30470 : Forces 14 118 11 [1,3,8,0,0,6,0,0,10,5,0,7,2] [] Required := by
  refine priced 9998 [(222,p 0x6cd5a86ad265528e62278c41862083102),(222,p 0x6cd5a86ad25d528e62278c41862083102),(667,p 0x6cd5a85ad255320e61e58841842082102),(222,p 0x5ad644f1ce61a2108),(445,p 0x16b5911ce71a2108),(222,p 0x111ce7162108)] ?_
  decide +kernel

theorem step30471 : Forces 14 118 11 [1,3,8,0,0,6,0,0,0,5,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x5513c73986922106)] ?_
  decide +kernel

theorem step16511 : Forces 14 118 10 [1,3,8,0,0,6,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30466⟩, step30467⟩, True.intro⟩, step30468⟩, step30469⟩, step30470⟩, True.intro⟩, step30471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8024 : Forces 14 118 9 [1,3,8,0,0,6,0,0,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16511
  decide +kernel

theorem step8025 : Forces 14 118 9 [1,3,0,8,0,6,0,0,0,5,0,7,2] [] Required := by
  refine priced 9997 [(222,p 0xd9ab51b65528e622414834618830c2),(111,p 0xd9ab51b5d528e622414834618830c2),(111,p 0xd9ab51b5d524e622394834618830c2),(667,p 0xd9ab51755320e61e314824418820c2),(111,p 0xd9ab51555320e61e314824418820c2),(222,p 0x39ce)] ?_
  decide +kernel

theorem step30472 : Forces 14 118 11 [1,3,0,0,8,6,0,0,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step30473 : Forces 14 118 11 [1,3,10,0,8,6,0,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step30474 : Forces 14 118 11 [1,3,0,10,8,6,0,0,0,5,0,7,2] [] Required := by
  refine priced 9998 [(278,p 0x6cd5a8daea92730839441c834618830c2),(555,p 0x6cd5a8daea92730839439c834518828c2),(278,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step56338 : Forces 14 118 12 [1,3,0,0,8,6,10,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step56339 : Forces 14 118 12 [1,3,11,0,8,6,10,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step56340 : Forces 14 118 12 [1,3,0,11,8,6,10,0,0,5,0,7,2] [] Required := by
  refine priced 101 [(4,p 0x366ad46d72907128308414420834618830c2),(5,p 0x1b356a36b948389418420a34518828c2),(1,p 0x6cd5a8aa2420e1c318818c2),(5,p 0xb5ac4210)] ?_
  decide +kernel

theorem step96809 : Forces 14 118 13 [1,3,0,0,8,6,10,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96810 : Forces 14 118 13 [1,3,12,0,8,6,10,11,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96811 : Forces 14 118 13 [1,3,0,12,8,6,10,11,0,5,0,7,2] [] Required := by
  refine priced 9998 [(278,p 0x6cd5a8d96940a49c4a4c34618830c2),(555,p 0x6cd5a8d96940a49c4a4c34518828c2),(278,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step96812 : Forces 14 118 13 [1,3,0,0,8,6,10,11,12,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96813 : Forces 14 118 13 [1,3,0,0,8,6,10,11,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step56341 : Forces 14 118 12 [1,3,0,0,8,6,10,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96810⟩, step96811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96812⟩, True.intro⟩, step96813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56342 : Forces 14 118 12 [1,3,0,0,8,6,10,0,11,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56343 : Forces 14 118 12 [1,3,0,0,8,6,10,0,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step30475 : Forces 14 118 11 [1,3,0,0,8,6,10,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56339⟩, step56340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56341⟩, step56342⟩, True.intro⟩, step56343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56344 : Forces 14 118 12 [1,3,0,0,8,6,0,10,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step56345 : Forces 14 118 12 [1,3,11,0,8,6,0,10,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step56346 : Forces 14 118 12 [1,3,0,11,8,6,0,10,0,5,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x1b356a2a52504c839841ca24418820c2),(334,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step96814 : Forces 14 118 13 [1,3,0,0,8,6,11,10,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138402 : Forces 14 118 14 [1,3,12,0,8,6,11,10,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138403 : Forces 14 118 14 [1,3,12,13,8,6,11,10,0,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step138404 : Forces 14 118 14 [1,3,12,0,8,6,11,10,13,5,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab40b59c78c41862083102)] ?_
  decide +kernel

theorem step138405 : Forces 14 118 14 [1,3,12,0,8,6,11,10,0,5,13,7,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step96815 : Forces 14 118 13 [1,3,12,0,8,6,11,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138404⟩, True.intro⟩, step138405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96816 : Forces 14 118 13 [1,3,0,12,8,6,11,10,0,5,0,7,2] [] Required := by
  refine priced 9998 [(278,p 0x6cd5a8d96940a49c4a4c34618830c2),(555,p 0x6cd5a8d96940a49c4a4c34518828c2),(278,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step96817 : Forces 14 118 13 [1,3,0,0,8,6,11,10,12,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96818 : Forces 14 118 13 [1,3,0,0,8,6,11,10,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step56347 : Forces 14 118 12 [1,3,0,0,8,6,11,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96815⟩, step96816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96817⟩, True.intro⟩, step96818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56348 : Forces 14 118 12 [1,3,0,0,8,6,0,10,11,5,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56349 : Forces 14 118 12 [1,3,0,0,8,6,0,10,0,5,11,7,2] [] Required := by
  refine priced 10000 [(256,p 0xd96941320e610728d2c518828c2),(513,p 0xb94941120e610728d2c418820c2),(1026,p 0xb94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step30476 : Forces 14 118 11 [1,3,0,0,8,6,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56345⟩, step56346⟩, True.intro⟩, True.intro⟩, step56347⟩, True.intro⟩, step56348⟩, True.intro⟩, step56349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56350 : Forces 14 118 12 [1,3,0,0,8,6,0,0,10,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step56351 : Forces 14 118 12 [1,3,11,0,8,6,0,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56352 : Forces 14 118 12 [1,3,0,11,8,6,0,0,10,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step96819 : Forces 14 118 13 [1,3,0,0,8,6,11,0,10,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96820 : Forces 14 118 13 [1,3,12,0,8,6,11,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96821 : Forces 14 118 13 [1,3,0,12,8,6,11,0,10,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96822 : Forces 14 118 13 [1,3,0,0,8,6,11,12,10,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96823 : Forces 14 118 13 [1,3,0,0,8,6,11,0,10,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56353 : Forces 14 118 12 [1,3,0,0,8,6,11,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step96819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96820⟩, step96821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96822⟩, True.intro⟩, True.intro⟩, step96823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56354 : Forces 14 118 12 [1,3,0,0,8,6,0,11,10,5,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56355 : Forces 14 118 12 [1,3,0,0,8,6,0,0,10,5,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step30477 : Forces 14 118 11 [1,3,0,0,8,6,0,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step56350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56351⟩, step56352⟩, True.intro⟩, True.intro⟩, step56353⟩, step56354⟩, True.intro⟩, True.intro⟩, step56355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30478 : Forces 14 118 11 [1,3,0,0,8,6,0,0,0,5,10,7,2] [] Required := by
  refine priced 10000 [(833,p 0x195511ce60e728d24418820c2),(1667,p 0x154d11ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step16512 : Forces 14 118 10 [1,3,0,0,8,6,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30473⟩, step30474⟩, True.intro⟩, True.intro⟩, step30475⟩, step30476⟩, step30477⟩, True.intro⟩, step30478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8026 : Forces 14 118 9 [1,3,0,0,8,6,0,0,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16512
  decide +kernel

end Pure14L118
