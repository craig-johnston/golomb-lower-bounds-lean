import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16569 : Forces 14 118 10 [1,3,0,7,0,0,0,0,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a2394834518828c2),(2,p 0x1b356a2aaa689e314824418820c2),(2,p 0xd5ac9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step16570 : Forces 14 118 10 [1,3,9,7,0,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab51755544d18a40a51852882942)] ?_
  decide +kernel

theorem step16571 : Forces 14 118 10 [1,3,0,7,9,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ab51b5d54c8314418834618830c2),(614,p 0xd9ab51b5d544831439882c518828c2),(88,p 0xd9ab51755344831439882c518828c2),(88,p 0xd9ab517551447314318824418820c2),(438,p 0x89e318c)] ?_
  decide +kernel

theorem step30546 : Forces 14 118 11 [1,3,0,7,0,9,0,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step30547 : Forces 14 118 11 [1,3,10,7,0,9,0,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a8daea9473111ca40c51862883142),(223,p 0x6cd5a8daa990730f18a40a51852882942),(555,p 0xd9ab51555320e61e3148),(222,p 0xd9ab51555120e61e3148),(556,p 0x9a239ce)] ?_
  decide +kernel

theorem step30548 : Forces 14 118 11 [1,3,0,7,10,9,0,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(351,p 0x6cd5a8daea92730839441c834618830c2),(526,p 0x6cd5a8daea90730839439c82c518828c2),(176,p 0x366ad45d544839839ca24418820c2),(526,p 0x2239ce)] ?_
  decide +kernel

theorem step56520 : Forces 14 118 12 [1,3,0,7,0,9,10,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56521 : Forces 14 118 12 [1,3,11,7,0,9,10,0,0,5,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45d5290710830f18a40a51852882942),(1,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step56522 : Forces 14 118 12 [1,3,0,7,11,9,10,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step97040 : Forces 14 118 13 [1,3,0,7,0,9,10,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97041 : Forces 14 118 13 [1,3,12,7,0,9,10,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step97042 : Forces 14 118 13 [1,3,0,7,12,9,10,11,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step138473 : Forces 14 118 14 [1,3,0,7,0,9,10,11,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step138474 : Forces 14 118 14 [1,3,13,7,0,9,10,11,12,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step138475 : Forces 14 118 14 [1,3,0,7,13,9,10,11,12,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138476 : Forces 14 118 14 [1,3,0,7,0,9,10,11,12,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97043 : Forces 14 118 13 [1,3,0,7,0,9,10,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138474⟩, True.intro⟩, step138475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97044 : Forces 14 118 13 [1,3,0,7,0,9,10,11,0,5,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step56523 : Forces 14 118 12 [1,3,0,7,0,9,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97041⟩, True.intro⟩, step97042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97043⟩, True.intro⟩, step97044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56524 : Forces 14 118 12 [1,3,0,7,0,9,10,0,11,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step56525 : Forces 14 118 12 [1,3,0,7,0,9,10,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30549 : Forces 14 118 11 [1,3,0,7,0,9,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56521⟩, True.intro⟩, step56522⟩, True.intro⟩, True.intro⟩, step56523⟩, step56524⟩, True.intro⟩, step56525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56526 : Forces 14 118 12 [1,3,0,7,0,9,0,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step56527 : Forces 14 118 12 [1,3,11,7,0,9,0,10,0,5,0,6,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step97045 : Forces 14 118 13 [1,3,0,7,11,9,0,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97046 : Forces 14 118 13 [1,3,12,7,11,9,0,10,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138477 : Forces 14 118 14 [1,3,0,7,11,9,12,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138478 : Forces 14 118 14 [1,3,13,7,11,9,12,10,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step138479 : Forces 14 118 14 [1,3,0,7,11,9,12,10,13,5,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step138480 : Forces 14 118 14 [1,3,0,7,11,9,12,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97047 : Forces 14 118 13 [1,3,0,7,11,9,12,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138479⟩, True.intro⟩, step138480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97048 : Forces 14 118 13 [1,3,0,7,11,9,0,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step97049 : Forces 14 118 13 [1,3,0,7,11,9,0,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56528 : Forces 14 118 12 [1,3,0,7,11,9,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97047⟩, True.intro⟩, step97048⟩, True.intro⟩, step97049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97050 : Forces 14 118 13 [1,3,0,7,0,9,11,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97051 : Forces 14 118 13 [1,3,12,7,0,9,11,10,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step97052 : Forces 14 118 13 [1,3,0,7,12,9,11,10,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step138481 : Forces 14 118 14 [1,3,0,7,0,9,11,10,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step138482 : Forces 14 118 14 [1,3,13,7,0,9,11,10,12,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step138483 : Forces 14 118 14 [1,3,0,7,13,9,11,10,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step138484 : Forces 14 118 14 [1,3,0,7,0,9,11,10,12,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97053 : Forces 14 118 13 [1,3,0,7,0,9,11,10,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138482⟩, True.intro⟩, step138483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97054 : Forces 14 118 13 [1,3,0,7,0,9,11,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56529 : Forces 14 118 12 [1,3,0,7,0,9,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97051⟩, True.intro⟩, step97052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97053⟩, True.intro⟩, step97054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56530 : Forces 14 118 12 [1,3,0,7,0,9,0,10,11,5,0,6,2] [] Required := by
  refine priced 10001 [(185,p 0x366ad4356916b41528e622394834618830c2),(556,p 0x366ad4356916b41528e622394834518828c2),(370,p 0x1b356a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step56531 : Forces 14 118 12 [1,3,0,7,0,9,0,10,0,5,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step30550 : Forces 14 118 11 [1,3,0,7,0,9,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56527⟩, True.intro⟩, step56528⟩, True.intro⟩, step56529⟩, True.intro⟩, step56530⟩, True.intro⟩, step56531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30551 : Forces 14 118 11 [1,3,0,7,0,9,0,0,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step30552 : Forces 14 118 11 [1,3,0,7,0,9,0,0,0,5,10,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step16572 : Forces 14 118 10 [1,3,0,7,0,9,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30547⟩, True.intro⟩, step30548⟩, True.intro⟩, step30549⟩, step30550⟩, step30551⟩, True.intro⟩, step30552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30553 : Forces 14 118 11 [1,3,0,7,0,0,9,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30554 : Forces 14 118 11 [1,3,10,7,0,0,9,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x6cd5a8baa520e4cf1ca40a51852882942),(715,p 0xd96b5154c841c7962948),(357,p 0xd96b51544841c7962948),(714,p 0x16b59544841c7962948)] ?_
  decide +kernel

theorem step30555 : Forces 14 118 11 [1,3,0,7,10,0,9,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8daa520e4c831441882c518828c2),(371,p 0x6cd5a8daa520e44831439882c518828c2),(370,p 0x6cd5a8caa520e44831439882c518828c2),(370,p 0x16b588420318c)] ?_
  decide +kernel

theorem step56532 : Forces 14 118 12 [1,3,0,7,0,10,9,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56533 : Forces 14 118 12 [1,3,11,7,0,10,9,0,0,5,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45d5290710830f18a40a51852882942),(1,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step56534 : Forces 14 118 12 [1,3,0,7,11,10,9,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step97055 : Forces 14 118 13 [1,3,0,7,0,10,9,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97056 : Forces 14 118 13 [1,3,12,7,0,10,9,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step97057 : Forces 14 118 13 [1,3,0,7,12,10,9,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step97058 : Forces 14 118 13 [1,3,0,7,0,10,9,11,12,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97059 : Forces 14 118 13 [1,3,0,7,0,10,9,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56535 : Forces 14 118 12 [1,3,0,7,0,10,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97056⟩, True.intro⟩, step97057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97058⟩, True.intro⟩, step97059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56536 : Forces 14 118 12 [1,3,0,7,0,10,9,0,11,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step56537 : Forces 14 118 12 [1,3,0,7,0,10,9,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30556 : Forces 14 118 11 [1,3,0,7,0,10,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56533⟩, True.intro⟩, step56534⟩, True.intro⟩, True.intro⟩, step56535⟩, step56536⟩, True.intro⟩, step56537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56538 : Forces 14 118 12 [1,3,0,7,0,0,9,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step56539 : Forces 14 118 12 [1,3,11,7,0,0,9,10,0,5,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e44f18a40a51852882942),(1,p 0x366ad45ca4a0524e44d14a40a51852882942),(1,p 0x366ad454a4a0524e44d14a40a51852882942)] ?_
  decide +kernel

theorem step56540 : Forces 14 118 12 [1,3,0,7,11,0,9,10,0,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad46cb4a0524e44831439882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step97060 : Forces 14 118 13 [1,3,0,7,0,11,9,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97061 : Forces 14 118 13 [1,3,12,7,0,11,9,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step97062 : Forces 14 118 13 [1,3,0,7,12,11,9,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97063 : Forces 14 118 13 [1,3,0,7,0,11,9,10,12,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97064 : Forces 14 118 13 [1,3,0,7,0,11,9,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56541 : Forces 14 118 12 [1,3,0,7,0,11,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97061⟩, True.intro⟩, step97062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97063⟩, True.intro⟩, step97064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56542 : Forces 14 118 12 [1,3,0,7,0,0,9,10,11,5,0,6,2] [] Required := by
  refine priced 10000 [(769,p 0x1b356a1ab48b5a0aa2394834518828c2),(110,p 0xd9ab50b5a489e31482c518828c2),(220,p 0xd9ab50b5a489a294824418820c2)] ?_
  decide +kernel

theorem step56543 : Forces 14 118 12 [1,3,0,7,0,0,9,10,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30557 : Forces 14 118 11 [1,3,0,7,0,0,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56539⟩, True.intro⟩, step56540⟩, step56541⟩, True.intro⟩, True.intro⟩, step56542⟩, True.intro⟩, step56543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30558 : Forces 14 118 11 [1,3,0,7,0,0,9,0,10,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step30559 : Forces 14 118 11 [1,3,0,7,0,0,9,0,0,5,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step16573 : Forces 14 118 10 [1,3,0,7,0,0,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30554⟩, True.intro⟩, step30555⟩, step30556⟩, True.intro⟩, step30557⟩, step30558⟩, True.intro⟩, step30559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30560 : Forces 14 118 11 [1,3,0,7,0,0,0,9,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step30561 : Forces 14 118 11 [1,3,10,7,0,0,0,9,0,5,0,6,2] [] Required := by
  refine priced 10000 [(405,p 0x6cd5a8b96941544f18a40a51852882942),(541,p 0x6cd5a8a94941544f18a40a51852882942),(135,p 0xd9ab51529282689e3148),(405,p 0xd9ab51529282689a2948),(271,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step30562 : Forces 14 118 11 [1,3,0,7,10,0,0,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(175,p 0x6cd5a8d9694154c8314418834618830c2),(702,p 0x6cd5a8d96941544831439882c518828c2),(176,p 0x6cd5a8b94941344831439882c518828c2),(351,p 0x1e318c)] ?_
  decide +kernel

theorem step56544 : Forces 14 118 12 [1,3,0,7,0,10,0,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step56545 : Forces 14 118 12 [1,3,11,7,0,10,0,9,0,5,0,6,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step97065 : Forces 14 118 13 [1,3,0,7,11,10,0,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97066 : Forces 14 118 13 [1,3,12,7,11,10,0,9,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step97067 : Forces 14 118 13 [1,3,0,7,11,10,12,9,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step97068 : Forces 14 118 13 [1,3,0,7,11,10,0,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step97069 : Forces 14 118 13 [1,3,0,7,11,10,0,9,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step56546 : Forces 14 118 12 [1,3,0,7,11,10,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97067⟩, True.intro⟩, step97068⟩, True.intro⟩, step97069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97070 : Forces 14 118 13 [1,3,0,7,0,10,11,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97071 : Forces 14 118 13 [1,3,12,7,0,10,11,9,0,5,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938f18a40a51852882942),(1,p 0x366ad454a4a04a4e3462902946)] ?_
  decide +kernel

theorem step138485 : Forces 14 118 14 [1,3,0,7,12,10,11,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138486 : Forces 14 118 14 [1,3,13,7,12,10,11,9,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step138487 : Forces 14 118 14 [1,3,0,7,12,10,11,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step138488 : Forces 14 118 14 [1,3,0,7,12,10,11,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97072 : Forces 14 118 13 [1,3,0,7,12,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138487⟩, True.intro⟩, step138488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97073 : Forces 14 118 13 [1,3,0,7,0,10,11,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step97074 : Forces 14 118 13 [1,3,0,7,0,10,11,9,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56547 : Forces 14 118 12 [1,3,0,7,0,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97071⟩, True.intro⟩, step97072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97073⟩, True.intro⟩, step97074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56548 : Forces 14 118 12 [1,3,0,7,0,10,0,9,11,5,0,6,2] [] Required := by
  refine priced 10001 [(185,p 0x366ad4356916b41528e622394834618830c2),(556,p 0x366ad4356916b41528e622394834518828c2),(370,p 0x1b356a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step56549 : Forces 14 118 12 [1,3,0,7,0,10,0,9,0,5,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step30563 : Forces 14 118 11 [1,3,0,7,0,10,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56545⟩, True.intro⟩, step56546⟩, True.intro⟩, step56547⟩, True.intro⟩, step56548⟩, True.intro⟩, step56549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56550 : Forces 14 118 12 [1,3,0,7,0,0,10,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step56551 : Forces 14 118 12 [1,3,11,7,0,0,10,9,0,5,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e44f18a40a51852882942),(1,p 0x366ad45ca4a0524e44d14a40a51852882942),(1,p 0x366ad454a4a0524e44d14a40a51852882942)] ?_
  decide +kernel

theorem step56552 : Forces 14 118 12 [1,3,0,7,11,0,10,9,0,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad46cb4a0524e44831439882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step97075 : Forces 14 118 13 [1,3,0,7,0,11,10,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97076 : Forces 14 118 13 [1,3,12,7,0,11,10,9,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step97077 : Forces 14 118 13 [1,3,0,7,12,11,10,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97078 : Forces 14 118 13 [1,3,0,7,0,11,10,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step97079 : Forces 14 118 13 [1,3,0,7,0,11,10,9,0,5,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step56553 : Forces 14 118 12 [1,3,0,7,0,11,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97076⟩, True.intro⟩, step97077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97078⟩, True.intro⟩, step97079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56554 : Forces 14 118 12 [1,3,0,7,0,0,10,9,11,5,0,6,2] [] Required := by
  refine priced 10000 [(769,p 0x1b356a1ab48b5a0aa2394834518828c2),(110,p 0xd9ab50b5a489e31482c518828c2),(220,p 0xd9ab50b5a489a294824418820c2)] ?_
  decide +kernel

theorem step56555 : Forces 14 118 12 [1,3,0,7,0,0,10,9,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30564 : Forces 14 118 11 [1,3,0,7,0,0,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56551⟩, True.intro⟩, step56552⟩, step56553⟩, True.intro⟩, True.intro⟩, step56554⟩, True.intro⟩, step56555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30565 : Forces 14 118 11 [1,3,0,7,0,0,0,9,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad22d682aa9e394834518828c2)] ?_
  decide +kernel

theorem step30566 : Forces 14 118 11 [1,3,0,7,0,0,0,9,0,5,10,6,2] [] Required := by
  refine priced 9997 [(270,p 0x1b35282a9a2414834518828c2),(811,p 0x1729282689e31482c418820c2),(270,p 0x1729282689e314824418820c2),(541,p 0x79a294a)] ?_
  decide +kernel

theorem step16574 : Forces 14 118 10 [1,3,0,7,0,0,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30561⟩, True.intro⟩, step30562⟩, step30563⟩, step30564⟩, True.intro⟩, step30565⟩, True.intro⟩, step30566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16575 : Forces 14 118 10 [1,3,0,7,0,0,0,0,9,5,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baaaa2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2)] ?_
  decide +kernel

theorem step16576 : Forces 14 118 10 [1,3,0,7,0,0,0,0,0,5,9,6,2] [] Required := by
  refine priced 10003 [(556,p 0x36aa689e314824418820c2),(1111,p 0x2eaa289e314824418820c2),(1111,p 0x44739c294a)] ?_
  decide +kernel

theorem step8079 : Forces 14 118 9 [1,3,0,7,0,0,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step16569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16570⟩, True.intro⟩, step16571⟩, step16572⟩, step16573⟩, step16574⟩, step16575⟩, True.intro⟩, step16576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3401 : Forces 14 118 8 [1,3,0,7,0,0,0,0,0,5,0,6,2] [] Required := by
  refine advance 11 13 ?_ step8079
  decide +kernel

theorem step16577 : Forces 14 118 10 [1,3,0,0,7,0,0,0,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step16578 : Forces 14 118 10 [1,3,9,0,7,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51755344731468a41852082902),(2,p 0x2d6b2689e318c),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step16579 : Forces 14 118 10 [1,3,0,9,7,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ab51b5d54c8314418834618830c2),(614,p 0xd9ab51b5d544831439882c518828c2),(88,p 0xd9ab51755344831439882c518828c2),(88,p 0xd9ab517551447314318824418820c2),(438,p 0x89e318c)] ?_
  decide +kernel

end Pure14L118
