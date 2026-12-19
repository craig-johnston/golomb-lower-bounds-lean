import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25099 : Forces 14 118 11 [1,6,0,0,0,4,8,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step46569 : Forces 14 118 12 [1,6,10,0,0,4,8,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step46570 : Forces 14 118 12 [1,6,10,11,0,4,8,0,0,9,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46571 : Forces 14 118 12 [1,6,10,0,11,4,8,0,0,9,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step46572 : Forces 14 118 12 [1,6,10,0,0,4,8,11,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step132137 : Forces 14 118 14 [1,6,10,0,0,4,8,0,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160288 : Forces 14 118 15 [1,6,10,13,0,4,8,0,11,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160289 : Forces 14 118 15 [1,6,10,13,14,4,8,0,11,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a94838a418420a),(715,p 0x3662d44c841c420c)] ?_
  decide +kernel

theorem step173506 : Forces 14 118 16 [1,6,10,13,0,4,8,14,11,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step173507 : Forces 14 118 16 [1,6,10,13,15,4,8,14,11,9,0,2,3] [] Required := by
  refine collision 2 6 6 10 42 ?_
  decide +kernel

theorem step173508 : Forces 14 118 16 [1,6,10,13,0,4,8,14,11,9,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160290 : Forces 14 118 15 [1,6,10,13,0,4,8,14,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step173506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160291 : Forces 14 118 15 [1,6,10,13,0,4,8,0,11,9,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132138 : Forces 14 118 14 [1,6,10,13,0,4,8,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step160288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160289⟩, True.intro⟩, True.intro⟩, step160290⟩, True.intro⟩, True.intro⟩, step160291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132139 : Forces 14 118 14 [1,6,10,0,13,4,8,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step160292 : Forces 14 118 15 [1,6,10,0,0,4,8,13,11,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step160293 : Forces 14 118 15 [1,6,10,14,0,4,8,13,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step173509 : Forces 14 118 16 [1,6,10,0,14,4,8,13,11,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173510 : Forces 14 118 16 [1,6,10,15,14,4,8,13,11,9,0,2,3] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step173511 : Forces 14 118 16 [1,6,10,0,14,4,8,13,11,9,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160294 : Forces 14 118 15 [1,6,10,0,14,4,8,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step173509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160295 : Forces 14 118 15 [1,6,10,0,0,4,8,13,11,9,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132140 : Forces 14 118 14 [1,6,10,0,0,4,8,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step160292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160293⟩, step160294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132141 : Forces 14 118 14 [1,6,10,0,0,4,8,0,11,9,13,2,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e68841842082102)] ?_
  decide +kernel

theorem step85059 : Forces 14 118 13 [1,6,10,0,0,4,8,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step132137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132138⟩, step132139⟩, True.intro⟩, True.intro⟩, step132140⟩, True.intro⟩, True.intro⟩, step132141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46573 : Forces 14 118 12 [1,6,10,0,0,4,8,0,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85059
  decide +kernel

theorem step46574 : Forces 14 118 12 [1,6,10,0,0,4,8,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25100 : Forces 14 118 11 [1,6,10,0,0,4,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46570⟩, step46571⟩, True.intro⟩, True.intro⟩, step46572⟩, step46573⟩, True.intro⟩, step46574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46575 : Forces 14 118 12 [1,6,0,10,0,4,8,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step46576 : Forces 14 118 12 [1,6,11,10,0,4,8,0,0,9,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46577 : Forces 14 118 12 [1,6,0,10,11,4,8,0,0,9,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46d7290714830941442083c618830c2),(790,p 0xd9ab5154c841c420c24318818c2),(789,p 0x4a52)] ?_
  decide +kernel

theorem step46578 : Forces 14 118 12 [1,6,0,10,0,4,8,11,0,9,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step46579 : Forces 14 118 12 [1,6,0,10,0,4,8,0,11,9,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x366ad435692a520e290622394834518828c2),(625,p 0x366ad431692a4a0e25061e39482c418820c2),(208,p 0x1b356a2a4a0e25061e314824418820c2),(208,p 0x18c6)] ?_
  decide +kernel

theorem step46580 : Forces 14 118 12 [1,6,0,10,0,4,8,0,0,9,11,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xaaa4a0e21061e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step25101 : Forces 14 118 11 [1,6,0,10,0,4,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46576⟩, True.intro⟩, step46577⟩, True.intro⟩, True.intro⟩, step46578⟩, step46579⟩, True.intro⟩, step46580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46581 : Forces 14 118 12 [1,6,0,0,10,4,8,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step46582 : Forces 14 118 12 [1,6,11,0,10,4,8,0,0,9,0,2,3] [] Required := by
  refine priced 5003 [(278,p 0x366ad46d5290714830941488e41862083102),(833,p 0x1ab59544841c2108)] ?_
  decide +kernel

theorem step46583 : Forces 14 118 12 [1,6,0,11,10,4,8,0,0,9,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46d7290714830941442083c618830c2),(790,p 0xd9ab5154c841c420c24318818c2),(789,p 0x4a52)] ?_
  decide +kernel

theorem step46584 : Forces 14 118 12 [1,6,0,0,10,4,8,11,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a5250252712930d24418820c2)] ?_
  decide +kernel

theorem step132142 : Forces 14 118 14 [1,6,0,0,10,4,8,0,11,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step132143 : Forces 14 118 14 [1,6,13,0,10,4,8,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step132144 : Forces 14 118 14 [1,6,0,13,10,4,8,0,11,9,0,2,3] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab49b290714830941442083c618830c2),(214,p 0xd9ab50d5a4a928389418420a34518828c2),(171,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step132145 : Forces 14 118 14 [1,6,0,0,10,4,8,13,11,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step132146 : Forces 14 118 14 [1,6,0,0,10,4,8,0,11,9,13,2,3] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step85060 : Forces 14 118 13 [1,6,0,0,10,4,8,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step132142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132143⟩, step132144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132145⟩, True.intro⟩, True.intro⟩, step132146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46585 : Forces 14 118 12 [1,6,0,0,10,4,8,0,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85060
  decide +kernel

theorem step46586 : Forces 14 118 12 [1,6,0,0,10,4,8,0,0,9,11,2,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step25102 : Forces 14 118 11 [1,6,0,0,10,4,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46582⟩, step46583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46584⟩, step46585⟩, True.intro⟩, step46586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25103 : Forces 14 118 11 [1,6,0,0,0,4,8,10,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step46587 : Forces 14 118 12 [1,6,0,0,0,4,8,0,10,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step132147 : Forces 14 118 14 [1,6,11,0,0,4,8,0,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160296 : Forces 14 118 15 [1,6,11,13,0,4,8,0,10,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160297 : Forces 14 118 15 [1,6,11,13,14,4,8,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step160298 : Forces 14 118 15 [1,6,11,13,0,4,8,14,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step160299 : Forces 14 118 15 [1,6,11,13,0,4,8,0,10,9,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132148 : Forces 14 118 14 [1,6,11,13,0,4,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step160296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160297⟩, True.intro⟩, True.intro⟩, step160298⟩, True.intro⟩, True.intro⟩, step160299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132149 : Forces 14 118 14 [1,6,11,0,13,4,8,0,10,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step132150 : Forces 14 118 14 [1,6,11,0,0,4,8,13,10,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692278c41842082102)] ?_
  decide +kernel

theorem step132151 : Forces 14 118 14 [1,6,11,0,0,4,8,0,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85061 : Forces 14 118 13 [1,6,11,0,0,4,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step132147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132148⟩, step132149⟩, True.intro⟩, True.intro⟩, step132150⟩, True.intro⟩, True.intro⟩, step132151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46588 : Forces 14 118 12 [1,6,11,0,0,4,8,0,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step85061
  decide +kernel

theorem step46589 : Forces 14 118 12 [1,6,0,11,0,4,8,0,10,9,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x366ad435692a520e290622394834518828c2),(625,p 0x366ad431692a4a0e25061e39482c418820c2),(208,p 0x1b356a2a4a0e25061e314824418820c2),(208,p 0x18c6)] ?_
  decide +kernel

theorem step46590 : Forces 14 118 12 [1,6,0,0,11,4,8,0,10,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250610828f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step46591 : Forces 14 118 12 [1,6,0,0,0,4,8,11,10,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step46592 : Forces 14 118 12 [1,6,0,0,0,4,8,0,10,9,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step25104 : Forces 14 118 11 [1,6,0,0,0,4,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step46587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46588⟩, step46589⟩, step46590⟩, True.intro⟩, True.intro⟩, step46591⟩, True.intro⟩, True.intro⟩, step46592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25105 : Forces 14 118 11 [1,6,0,0,0,4,8,0,0,9,10,2,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step13279 : Forces 14 118 10 [1,6,0,0,0,4,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25100⟩, step25101⟩, step25102⟩, True.intro⟩, True.intro⟩, step25103⟩, step25104⟩, True.intro⟩, step25105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13280 : Forces 14 118 10 [1,6,0,0,0,4,8,0,0,0,9,2,3] [] Required := by
  refine priced 10002 [(870,p 0x6db54941c4a0c44f2c418820c2),(434,p 0x6554c841c420c3cd24418820c2),(435,p 0x2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step13281 : Forces 14 118 10 [1,6,0,0,0,4,0,8,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step25106 : Forces 14 118 11 [1,6,9,0,0,4,0,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25107 : Forces 14 118 11 [1,6,9,10,0,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step46593 : Forces 14 118 12 [1,6,9,0,10,4,0,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46594 : Forces 14 118 12 [1,6,9,11,10,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46595 : Forces 14 118 12 [1,6,9,0,10,4,11,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85062 : Forces 14 118 13 [1,6,9,0,10,4,0,8,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step85063 : Forces 14 118 13 [1,6,9,12,10,4,0,8,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step85064 : Forces 14 118 13 [1,6,9,0,10,4,12,8,11,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85065 : Forces 14 118 13 [1,6,9,0,10,4,0,8,11,12,0,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48d5a0a94730939478c41862083102),(715,p 0x62d63c73982108)] ?_
  decide +kernel

theorem step85066 : Forces 14 118 13 [1,6,9,0,10,4,0,8,11,0,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46596 : Forces 14 118 12 [1,6,9,0,10,4,0,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step85062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85063⟩, True.intro⟩, True.intro⟩, step85064⟩, True.intro⟩, True.intro⟩, step85065⟩, step85066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85067 : Forces 14 118 13 [1,6,9,0,10,4,0,8,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85068 : Forces 14 118 13 [1,6,9,12,10,4,0,8,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85069 : Forces 14 118 13 [1,6,9,0,10,4,12,8,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step132152 : Forces 14 118 14 [1,6,9,0,10,4,0,8,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132153 : Forces 14 118 14 [1,6,9,13,10,4,0,8,12,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step132154 : Forces 14 118 14 [1,6,9,0,10,4,13,8,12,11,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132155 : Forces 14 118 14 [1,6,9,0,10,4,0,8,12,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85070 : Forces 14 118 13 [1,6,9,0,10,4,0,8,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step132152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132153⟩, True.intro⟩, True.intro⟩, step132154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85071 : Forces 14 118 13 [1,6,9,0,10,4,0,8,0,11,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46597 : Forces 14 118 12 [1,6,9,0,10,4,0,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step85067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85068⟩, True.intro⟩, True.intro⟩, step85069⟩, True.intro⟩, step85070⟩, True.intro⟩, step85071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46598 : Forces 14 118 12 [1,6,9,0,10,4,0,8,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25108 : Forces 14 118 11 [1,6,9,0,10,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46594⟩, True.intro⟩, True.intro⟩, step46595⟩, True.intro⟩, step46596⟩, step46597⟩, step46598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25109 : Forces 14 118 11 [1,6,9,0,0,4,10,8,0,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6db54a4a04a4e25262268a41842082102),(1,p 0x6d55494a06922106)] ?_
  decide +kernel

theorem step46599 : Forces 14 118 12 [1,6,9,0,0,4,0,8,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step85072 : Forces 14 118 13 [1,6,9,11,0,4,0,8,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step85073 : Forces 14 118 13 [1,6,9,11,12,4,0,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85074 : Forces 14 118 13 [1,6,9,11,0,4,12,8,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step132156 : Forces 14 118 14 [1,6,9,11,0,4,0,8,10,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step132157 : Forces 14 118 14 [1,6,9,11,13,4,0,8,10,12,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step132158 : Forces 14 118 14 [1,6,9,11,0,4,13,8,10,12,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x356b1a2948)] ?_
  decide +kernel

theorem step132159 : Forces 14 118 14 [1,6,9,11,0,4,0,8,10,12,13,2,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step85075 : Forces 14 118 13 [1,6,9,11,0,4,0,8,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step132156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132157⟩, True.intro⟩, step132158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85076 : Forces 14 118 13 [1,6,9,11,0,4,0,8,10,0,12,2,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step46600 : Forces 14 118 12 [1,6,9,11,0,4,0,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step85072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85073⟩, True.intro⟩, step85074⟩, True.intro⟩, True.intro⟩, step85075⟩, step85076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46601 : Forces 14 118 12 [1,6,9,0,11,4,0,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46602 : Forces 14 118 12 [1,6,9,0,0,4,11,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85077 : Forces 14 118 13 [1,6,9,0,0,4,0,8,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85078 : Forces 14 118 13 [1,6,9,12,0,4,0,8,10,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step85079 : Forces 14 118 13 [1,6,9,0,12,4,0,8,10,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85080 : Forces 14 118 13 [1,6,9,0,0,4,12,8,10,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85081 : Forces 14 118 13 [1,6,9,0,0,4,0,8,10,11,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step46603 : Forces 14 118 12 [1,6,9,0,0,4,0,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step85077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85078⟩, step85079⟩, True.intro⟩, step85080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46604 : Forces 14 118 12 [1,6,9,0,0,4,0,8,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25110 : Forces 14 118 11 [1,6,9,0,0,4,0,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46600⟩, step46601⟩, True.intro⟩, step46602⟩, True.intro⟩, True.intro⟩, step46603⟩, step46604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46605 : Forces 14 118 12 [1,6,9,0,0,4,0,8,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46606 : Forces 14 118 12 [1,6,9,11,0,4,0,8,0,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step46607 : Forces 14 118 12 [1,6,9,0,11,4,0,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46608 : Forces 14 118 12 [1,6,9,0,0,4,11,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85082 : Forces 14 118 13 [1,6,9,0,0,4,0,8,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85083 : Forces 14 118 13 [1,6,9,12,0,4,0,8,11,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step85084 : Forces 14 118 13 [1,6,9,0,12,4,0,8,11,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85085 : Forces 14 118 13 [1,6,9,0,0,4,12,8,11,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85086 : Forces 14 118 13 [1,6,9,0,0,4,0,8,11,10,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step46609 : Forces 14 118 12 [1,6,9,0,0,4,0,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step85082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85083⟩, step85084⟩, True.intro⟩, step85085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46610 : Forces 14 118 12 [1,6,9,0,0,4,0,8,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25111 : Forces 14 118 11 [1,6,9,0,0,4,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46606⟩, step46607⟩, True.intro⟩, step46608⟩, True.intro⟩, step46609⟩, True.intro⟩, step46610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25112 : Forces 14 118 11 [1,6,9,0,0,4,0,8,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13282 : Forces 14 118 10 [1,6,9,0,0,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25107⟩, step25108⟩, True.intro⟩, step25109⟩, True.intro⟩, step25110⟩, step25111⟩, step25112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25113 : Forces 14 118 11 [1,6,0,9,0,4,0,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25114 : Forces 14 118 11 [1,6,10,9,0,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step25115 : Forces 14 118 11 [1,6,0,9,10,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 204 [(13,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6ca4a0992730839441c834618830c2),(1,p 0x6db6ca4a0990730839439c834618830c2),(6,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step25116 : Forces 14 118 11 [1,6,0,9,0,4,10,8,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step46611 : Forces 14 118 12 [1,6,0,9,0,4,0,8,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step46612 : Forces 14 118 12 [1,6,11,9,0,4,0,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step46613 : Forces 14 118 12 [1,6,0,9,11,4,0,8,10,0,0,2,3] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step46614 : Forces 14 118 12 [1,6,0,9,0,4,11,8,10,0,0,2,3] [] Required := by
  refine priced 73 [(1,p 0x36d9aa48c520528e29462649483c618830c2),(2,p 0xdb65a92294822394824418820c2),(2,p 0xdb6529229481e394824418820c2),(4,p 0xdb6529229481e314824418820c2),(2,p 0x6db29491e314824418820c2)] ?_
  decide +kernel

theorem step46615 : Forces 14 118 12 [1,6,0,9,0,4,0,8,10,11,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x366ad435691ab41528e626414834618830c2),(209,p 0x366ad435691ab41528e622394834618830c2),(833,p 0xd9ab51320e61e314824418820c2)] ?_
  decide +kernel

theorem step85087 : Forces 14 118 13 [1,6,0,9,0,4,0,8,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85088 : Forces 14 118 13 [1,6,12,9,0,4,0,8,10,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step85089 : Forces 14 118 13 [1,6,0,9,12,4,0,8,10,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85090 : Forces 14 118 13 [1,6,0,9,0,4,12,8,10,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85091 : Forces 14 118 13 [1,6,0,9,0,4,0,8,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46616 : Forces 14 118 12 [1,6,0,9,0,4,0,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step85087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85088⟩, True.intro⟩, step85089⟩, True.intro⟩, step85090⟩, True.intro⟩, True.intro⟩, step85091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25117 : Forces 14 118 11 [1,6,0,9,0,4,0,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step46611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46612⟩, True.intro⟩, step46613⟩, True.intro⟩, step46614⟩, True.intro⟩, True.intro⟩, step46615⟩, step46616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25118 : Forces 14 118 11 [1,6,0,9,0,4,0,8,0,10,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step46617 : Forces 14 118 12 [1,6,0,9,0,4,0,8,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step46618 : Forces 14 118 12 [1,6,11,9,0,4,0,8,0,0,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step46619 : Forces 14 118 12 [1,6,0,9,11,4,0,8,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46620 : Forces 14 118 12 [1,6,0,9,0,4,11,8,0,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step132160 : Forces 14 118 14 [1,6,0,9,0,4,0,8,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132161 : Forces 14 118 14 [1,6,13,9,0,4,0,8,11,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step160300 : Forces 14 118 15 [1,6,0,9,13,4,0,8,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160301 : Forces 14 118 15 [1,6,14,9,13,4,0,8,11,0,10,2,3] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48c520992730839439c8),(1539,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step160302 : Forces 14 118 15 [1,6,0,9,13,4,14,8,11,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step160303 : Forces 14 118 15 [1,6,0,9,13,4,0,8,11,14,10,2,3] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step132162 : Forces 14 118 14 [1,6,0,9,13,4,0,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step160300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160302⟩, True.intro⟩, True.intro⟩, step160303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160304 : Forces 14 118 15 [1,6,0,9,0,4,13,8,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160305 : Forces 14 118 15 [1,6,14,9,0,4,13,8,11,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step180585 : Forces 14 118 17 [1,6,0,9,14,4,13,8,11,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180586 : Forces 14 118 17 [1,6,16,9,14,4,13,8,11,0,10,2,3] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step180587 : Forces 14 118 17 [1,6,0,9,14,4,13,8,11,16,10,2,3] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step173512 : Forces 14 118 16 [1,6,0,9,14,4,13,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step180585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160306 : Forces 14 118 15 [1,6,0,9,14,4,13,8,11,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173512
  decide +kernel

theorem step160307 : Forces 14 118 15 [1,6,0,9,0,4,13,8,11,14,10,2,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step132163 : Forces 14 118 14 [1,6,0,9,0,4,13,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step160304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160305⟩, True.intro⟩, step160306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132164 : Forces 14 118 14 [1,6,0,9,0,4,0,8,11,13,10,2,3] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step85092 : Forces 14 118 13 [1,6,0,9,0,4,0,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step132160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132161⟩, True.intro⟩, step132162⟩, True.intro⟩, step132163⟩, True.intro⟩, True.intro⟩, step132164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46621 : Forces 14 118 12 [1,6,0,9,0,4,0,8,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85092
  decide +kernel

theorem step46622 : Forces 14 118 12 [1,6,0,9,0,4,0,8,0,11,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step25119 : Forces 14 118 11 [1,6,0,9,0,4,0,8,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step46617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46618⟩, True.intro⟩, step46619⟩, True.intro⟩, step46620⟩, True.intro⟩, step46621⟩, step46622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13283 : Forces 14 118 10 [1,6,0,9,0,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25114⟩, True.intro⟩, step25115⟩, True.intro⟩, step25116⟩, True.intro⟩, step25117⟩, step25118⟩, step25119⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
