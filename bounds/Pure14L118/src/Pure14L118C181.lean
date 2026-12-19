import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14106 : Forces 14 118 10 [1,3,0,5,0,0,0,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a2394834518828c2),(2,p 0x1b356a2aaa689e314824418820c2),(2,p 0xd5ac9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step14107 : Forces 14 118 10 [1,3,9,5,0,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x365ad455544f3452902946)] ?_
  decide +kernel

theorem step14108 : Forces 14 118 10 [1,3,0,5,9,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(333,p 0xd9ab51b5d54c8314418834518828c2),(334,p 0xd9ab51b5d54c8314398834518828c2),(333,p 0xd9ab51b553448314398834518828c2)] ?_
  decide +kernel

theorem step27097 : Forces 14 118 11 [1,3,0,5,0,9,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step27098 : Forces 14 118 11 [1,3,10,5,0,9,0,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a2aaa641cc3c62902946),(1,p 0xd9ab51555320e61e3148),(1,p 0xd96b5154d11ce61a3148),(1,p 0x1344739c294a)] ?_
  decide +kernel

theorem step27099 : Forces 14 118 11 [1,3,0,5,10,9,0,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8daea92730839441c834618830c2),(454,p 0x6cd5a8daea92730839439c834518828c2),(455,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step50074 : Forces 14 118 12 [1,3,0,5,0,9,10,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step50075 : Forces 14 118 12 [1,3,11,5,0,9,10,0,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step50076 : Forces 14 118 12 [1,3,0,5,11,9,10,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46d5290712830841442082c518828c2),(1,p 0xd9ab51754941c420c2c418820c2)] ?_
  decide +kernel

theorem step88480 : Forces 14 118 13 [1,3,0,5,0,9,10,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88481 : Forces 14 118 13 [1,3,12,5,0,9,10,11,0,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step88482 : Forces 14 118 13 [1,3,0,5,12,9,10,11,0,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step88483 : Forces 14 118 13 [1,3,0,5,0,9,10,11,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step88484 : Forces 14 118 13 [1,3,0,5,0,9,10,11,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step50077 : Forces 14 118 12 [1,3,0,5,0,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step88480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88481⟩, True.intro⟩, step88482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88483⟩, True.intro⟩, step88484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50078 : Forces 14 118 12 [1,3,0,5,0,9,10,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step50079 : Forces 14 118 12 [1,3,0,5,0,9,10,0,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27100 : Forces 14 118 11 [1,3,0,5,0,9,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step50074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50075⟩, True.intro⟩, step50076⟩, True.intro⟩, True.intro⟩, step50077⟩, step50078⟩, True.intro⟩, step50079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50080 : Forces 14 118 12 [1,3,0,5,0,9,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step50081 : Forces 14 118 12 [1,3,11,5,0,9,0,10,0,7,0,6,2] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step50082 : Forces 14 118 12 [1,3,0,5,11,9,0,10,0,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step88485 : Forces 14 118 13 [1,3,0,5,0,9,11,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88486 : Forces 14 118 13 [1,3,12,5,0,9,11,10,0,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step88487 : Forces 14 118 13 [1,3,0,5,12,9,11,10,0,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step133743 : Forces 14 118 14 [1,3,0,5,0,9,11,10,12,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133744 : Forces 14 118 14 [1,3,13,5,0,9,11,10,12,7,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step133745 : Forces 14 118 14 [1,3,0,5,13,9,11,10,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step133746 : Forces 14 118 14 [1,3,0,5,0,9,11,10,12,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step88488 : Forces 14 118 13 [1,3,0,5,0,9,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step133743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133744⟩, True.intro⟩, step133745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88489 : Forces 14 118 13 [1,3,0,5,0,9,11,10,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step50083 : Forces 14 118 12 [1,3,0,5,0,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step88485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88486⟩, True.intro⟩, step88487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88488⟩, True.intro⟩, step88489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88490 : Forces 14 118 13 [1,3,0,5,0,9,0,10,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88491 : Forces 14 118 13 [1,3,12,5,0,9,0,10,11,7,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step88492 : Forces 14 118 13 [1,3,0,5,12,9,0,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step88493 : Forces 14 118 13 [1,3,0,5,0,9,12,10,11,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88494 : Forces 14 118 13 [1,3,0,5,0,9,0,10,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step50084 : Forces 14 118 12 [1,3,0,5,0,9,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step88490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88491⟩, True.intro⟩, step88492⟩, True.intro⟩, step88493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50085 : Forces 14 118 12 [1,3,0,5,0,9,0,10,0,7,11,6,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941528e622414834618830c2),(555,p 0xb94941320e61e394824418820c2),(556,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step27101 : Forces 14 118 11 [1,3,0,5,0,9,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step50080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50081⟩, True.intro⟩, step50082⟩, True.intro⟩, step50083⟩, True.intro⟩, step50084⟩, True.intro⟩, step50085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27102 : Forces 14 118 11 [1,3,0,5,0,9,0,0,10,7,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d524e61e394834518828c2),(527,p 0x6cd5a86ad255524e61e39482c518828c2),(526,p 0x2239ce)] ?_
  decide +kernel

theorem step27103 : Forces 14 118 11 [1,3,0,5,0,9,0,0,0,7,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14109 : Forces 14 118 10 [1,3,0,5,0,9,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step27097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27098⟩, True.intro⟩, step27099⟩, True.intro⟩, step27100⟩, step27101⟩, step27102⟩, True.intro⟩, step27103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27104 : Forces 14 118 11 [1,3,0,5,0,0,9,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step27105 : Forces 14 118 11 [1,3,10,5,0,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8caa520e44f18a40a51852882942)] ?_
  decide +kernel

theorem step27106 : Forces 14 118 11 [1,3,0,5,10,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8dae520e4c831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step50086 : Forces 14 118 12 [1,3,0,5,0,10,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step50087 : Forces 14 118 12 [1,3,11,5,0,10,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step50088 : Forces 14 118 12 [1,3,0,5,11,10,9,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46d5290712830841442082c518828c2),(1,p 0xd9ab51754941c420c2c418820c2)] ?_
  decide +kernel

theorem step88495 : Forces 14 118 13 [1,3,0,5,0,10,9,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88496 : Forces 14 118 13 [1,3,12,5,0,10,9,11,0,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step88497 : Forces 14 118 13 [1,3,0,5,12,10,9,11,0,7,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step88498 : Forces 14 118 13 [1,3,0,5,0,10,9,11,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step88499 : Forces 14 118 13 [1,3,0,5,0,10,9,11,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step50089 : Forces 14 118 12 [1,3,0,5,0,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step88495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88496⟩, True.intro⟩, step88497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88498⟩, True.intro⟩, step88499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50090 : Forces 14 118 12 [1,3,0,5,0,10,9,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step50091 : Forces 14 118 12 [1,3,0,5,0,10,9,0,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27107 : Forces 14 118 11 [1,3,0,5,0,10,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step50086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50087⟩, True.intro⟩, step50088⟩, True.intro⟩, True.intro⟩, step50089⟩, step50090⟩, True.intro⟩, step50091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50092 : Forces 14 118 12 [1,3,0,5,0,0,9,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step50093 : Forces 14 118 12 [1,3,11,5,0,0,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step50094 : Forces 14 118 12 [1,3,0,5,11,0,9,10,0,7,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88500 : Forces 14 118 13 [1,3,0,5,0,11,9,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88501 : Forces 14 118 13 [1,3,12,5,0,11,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step88502 : Forces 14 118 13 [1,3,0,5,12,11,9,10,0,7,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step88503 : Forces 14 118 13 [1,3,0,5,0,11,9,10,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step88504 : Forces 14 118 13 [1,3,0,5,0,11,9,10,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step50095 : Forces 14 118 12 [1,3,0,5,0,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step88500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88501⟩, True.intro⟩, step88502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88503⟩, True.intro⟩, step88504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50096 : Forces 14 118 12 [1,3,0,5,0,0,9,10,11,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x1b356a1ab48b5a09a2394834518828c2),(541,p 0x1b356a1ab48b5a099e39482c518828c2),(270,p 0xd9ab50b5a489e31482c518828c2)] ?_
  decide +kernel

theorem step50097 : Forces 14 118 12 [1,3,0,5,0,0,9,10,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step27108 : Forces 14 118 11 [1,3,0,5,0,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step50092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50093⟩, True.intro⟩, step50094⟩, step50095⟩, True.intro⟩, True.intro⟩, step50096⟩, True.intro⟩, step50097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27109 : Forces 14 118 11 [1,3,0,5,0,0,9,0,10,7,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad25ca41c99e39482c518828c2),(555,p 0x6cd5a862d254a41c99e39482c518828c2),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step27110 : Forces 14 118 11 [1,3,0,5,0,0,9,0,0,7,10,6,2] [] Required := by
  refine priced 10002 [(357,p 0x1b5ca41c8a239482c518828c2),(357,p 0x1754941c89e39482c418820c2),(357,p 0x1754941c89e394824418820c2),(358,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step14110 : Forces 14 118 10 [1,3,0,5,0,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step27104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27105⟩, True.intro⟩, step27106⟩, step27107⟩, True.intro⟩, step27108⟩, step27109⟩, True.intro⟩, step27110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27111 : Forces 14 118 11 [1,3,0,5,0,0,0,9,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step27112 : Forces 14 118 11 [1,3,10,5,0,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8c94941544f18a40a51852882942)] ?_
  decide +kernel

theorem step27113 : Forces 14 118 11 [1,3,0,5,10,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 10003 [(171,p 0x6cd5a8d9a94154c8314418834618830c2),(256,p 0x6cd5a8d9694154c8314418834518828c2),(342,p 0x6cd5a8d96941544831439882c518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(171,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step50098 : Forces 14 118 12 [1,3,0,5,0,10,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step50099 : Forces 14 118 12 [1,3,11,5,0,10,0,9,0,7,0,6,2] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step50100 : Forces 14 118 12 [1,3,0,5,11,10,0,9,0,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step88505 : Forces 14 118 13 [1,3,0,5,0,10,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88506 : Forces 14 118 13 [1,3,12,5,0,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step133747 : Forces 14 118 14 [1,3,0,5,12,10,11,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133748 : Forces 14 118 14 [1,3,13,5,12,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step133749 : Forces 14 118 14 [1,3,0,5,12,10,11,9,13,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step133750 : Forces 14 118 14 [1,3,0,5,12,10,11,9,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step88507 : Forces 14 118 13 [1,3,0,5,12,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step133747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133749⟩, True.intro⟩, step133750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88508 : Forces 14 118 13 [1,3,0,5,0,10,11,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88509 : Forces 14 118 13 [1,3,0,5,0,10,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step50101 : Forces 14 118 12 [1,3,0,5,0,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step88505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88506⟩, True.intro⟩, step88507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88508⟩, True.intro⟩, step88509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88510 : Forces 14 118 13 [1,3,0,5,0,10,0,9,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88511 : Forces 14 118 13 [1,3,12,5,0,10,0,9,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step88512 : Forces 14 118 13 [1,3,0,5,12,10,0,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step133751 : Forces 14 118 14 [1,3,0,5,0,10,12,9,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133752 : Forces 14 118 14 [1,3,13,5,0,10,12,9,11,7,0,6,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step133753 : Forces 14 118 14 [1,3,0,5,13,10,12,9,11,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step133754 : Forces 14 118 14 [1,3,0,5,0,10,12,9,11,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step88513 : Forces 14 118 13 [1,3,0,5,0,10,12,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step133751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133752⟩, True.intro⟩, step133753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88514 : Forces 14 118 13 [1,3,0,5,0,10,0,9,11,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step50102 : Forces 14 118 12 [1,3,0,5,0,10,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step88510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88511⟩, True.intro⟩, step88512⟩, True.intro⟩, step88513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50103 : Forces 14 118 12 [1,3,0,5,0,10,0,9,0,7,11,6,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941528e622414834618830c2),(555,p 0xb94941320e61e394824418820c2),(556,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step27114 : Forces 14 118 11 [1,3,0,5,0,10,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step50098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50099⟩, True.intro⟩, step50100⟩, True.intro⟩, step50101⟩, True.intro⟩, step50102⟩, True.intro⟩, step50103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50104 : Forces 14 118 12 [1,3,0,5,0,0,10,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step50105 : Forces 14 118 12 [1,3,11,5,0,0,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step50106 : Forces 14 118 12 [1,3,0,5,11,0,10,9,0,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88515 : Forces 14 118 13 [1,3,0,5,0,11,10,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88516 : Forces 14 118 13 [1,3,12,5,0,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step133755 : Forces 14 118 14 [1,3,0,5,12,11,10,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133756 : Forces 14 118 14 [1,3,13,5,12,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step133757 : Forces 14 118 14 [1,3,0,5,12,11,10,9,13,7,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step133758 : Forces 14 118 14 [1,3,0,5,12,11,10,9,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step88517 : Forces 14 118 13 [1,3,0,5,12,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step133755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133757⟩, True.intro⟩, step133758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88518 : Forces 14 118 13 [1,3,0,5,0,11,10,9,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step88519 : Forces 14 118 13 [1,3,0,5,0,11,10,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step50107 : Forces 14 118 12 [1,3,0,5,0,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step88515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88516⟩, True.intro⟩, step88517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88518⟩, True.intro⟩, step88519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50108 : Forces 14 118 12 [1,3,0,5,0,0,10,9,11,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x1b356a1ab48b5a09a2394834518828c2),(541,p 0x1b356a1ab48b5a099e39482c518828c2),(270,p 0xd9ab50b5a489e31482c518828c2)] ?_
  decide +kernel

theorem step50109 : Forces 14 118 12 [1,3,0,5,0,0,10,9,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step27115 : Forces 14 118 11 [1,3,0,5,0,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step50104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50105⟩, True.intro⟩, step50106⟩, step50107⟩, True.intro⟩, True.intro⟩, step50108⟩, True.intro⟩, step50109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27116 : Forces 14 118 11 [1,3,0,5,0,0,0,9,10,7,0,6,2] [] Required := by
  refine priced 9997 [(357,p 0x6cd5a86ad22d682a9a2394834518828c2),(357,p 0x6cd5a86ad22d682a99e39482c518828c2),(357,p 0x366ad431692a99e31482c518828c2),(358,p 0x1e318c)] ?_
  decide +kernel

theorem step27117 : Forces 14 118 11 [1,3,0,5,0,0,0,9,0,7,10,6,2] [] Required := by
  refine priced 9997 [(333,p 0x1b31282a9a241482c518828c2),(1000,p 0x1729282689e31482c418820c2),(334,p 0x79a294a)] ?_
  decide +kernel

theorem step14111 : Forces 14 118 10 [1,3,0,5,0,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step27111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27112⟩, True.intro⟩, step27113⟩, step27114⟩, step27115⟩, True.intro⟩, step27116⟩, True.intro⟩, step27117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14112 : Forces 14 118 10 [1,3,0,5,0,0,0,0,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4baaa9e394834518828c2)] ?_
  decide +kernel

theorem step14113 : Forces 14 118 10 [1,3,0,5,0,0,0,0,0,7,9,6,2] [] Required := by
  refine priced 9998 [(370,p 0x36baa8a239482c518828c2),(741,p 0x32aa689e314824418820c2),(370,p 0x2a9a279a314824418820c2),(1112,p 0x2279a294a)] ?_
  decide +kernel

theorem step6708 : Forces 14 118 9 [1,3,0,5,0,0,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step14106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14107⟩, True.intro⟩, step14108⟩, step14109⟩, step14110⟩, step14111⟩, step14112⟩, True.intro⟩, step14113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3010 : Forces 14 118 8 [1,3,0,5,0,0,0,0,0,7,0,6,2] [] Required := by
  refine advance 11 13 ?_ step6708
  decide +kernel

theorem step14114 : Forces 14 118 10 [1,3,0,5,0,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa9a2394834518828c2),(2,p 0xdaaaa689e314824418820c2),(2,p 0x2a9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step14115 : Forces 14 118 10 [1,3,9,5,0,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step14116 : Forces 14 118 10 [1,3,0,5,9,0,0,0,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6d955344731439882c518828c2),(1,p 0xaa689e318c),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step27118 : Forces 14 118 11 [1,3,0,5,0,9,0,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step27119 : Forces 14 118 11 [1,3,10,5,0,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step27120 : Forces 14 118 11 [1,3,0,5,10,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step50110 : Forces 14 118 12 [1,3,0,5,0,9,10,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step50111 : Forces 14 118 12 [1,3,11,5,0,9,10,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step50112 : Forces 14 118 12 [1,3,0,5,11,9,10,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x6d74c941c420c2c518828c2),(3333,p 0xaa64210),(1112,p 0x264210)] ?_
  decide +kernel

theorem step88520 : Forces 14 118 13 [1,3,0,5,0,9,10,11,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88521 : Forces 14 118 13 [1,3,12,5,0,9,10,11,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88522 : Forces 14 118 13 [1,3,0,5,12,9,10,11,0,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step160896 : Forces 14 118 15 [1,3,0,5,0,9,10,11,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160897 : Forces 14 118 15 [1,3,14,5,0,9,10,11,12,0,7,6,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step160898 : Forces 14 118 15 [1,3,0,5,14,9,10,11,12,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step160899 : Forces 14 118 15 [1,3,0,5,0,9,10,11,12,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133759 : Forces 14 118 14 [1,3,0,5,0,9,10,11,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step160896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160897⟩, True.intro⟩, step160898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88523 : Forces 14 118 13 [1,3,0,5,0,9,10,11,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133759
  decide +kernel

theorem step88524 : Forces 14 118 13 [1,3,0,5,0,9,10,11,0,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step50113 : Forces 14 118 12 [1,3,0,5,0,9,10,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88521⟩, True.intro⟩, step88522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88523⟩, step88524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88525 : Forces 14 118 13 [1,3,0,5,0,9,10,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88526 : Forces 14 118 13 [1,3,12,5,0,9,10,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88527 : Forces 14 118 13 [1,3,0,5,12,9,10,0,11,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step160900 : Forces 14 118 15 [1,3,0,5,0,9,10,12,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160901 : Forces 14 118 15 [1,3,14,5,0,9,10,12,11,0,7,6,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step160902 : Forces 14 118 15 [1,3,0,5,14,9,10,12,11,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step160903 : Forces 14 118 15 [1,3,0,5,0,9,10,12,11,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step133760 : Forces 14 118 14 [1,3,0,5,0,9,10,12,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step160900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160901⟩, True.intro⟩, step160902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88528 : Forces 14 118 13 [1,3,0,5,0,9,10,12,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133760
  decide +kernel

theorem step88529 : Forces 14 118 13 [1,3,0,5,0,9,10,0,11,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step50114 : Forces 14 118 12 [1,3,0,5,0,9,10,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step88525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88526⟩, True.intro⟩, step88527⟩, True.intro⟩, True.intro⟩, step88528⟩, True.intro⟩, step88529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50115 : Forces 14 118 12 [1,3,0,5,0,9,10,0,0,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step27121 : Forces 14 118 11 [1,3,0,5,0,9,10,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step50110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50111⟩, True.intro⟩, step50112⟩, True.intro⟩, True.intro⟩, step50113⟩, step50114⟩, step50115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50116 : Forces 14 118 12 [1,3,0,5,0,9,0,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step50117 : Forces 14 118 12 [1,3,11,5,0,9,0,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step88530 : Forces 14 118 13 [1,3,0,5,11,9,0,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step88531 : Forces 14 118 13 [1,3,12,5,11,9,0,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88532 : Forces 14 118 13 [1,3,0,5,11,9,12,10,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5024418820c2),(1666,p 0x2a4a52),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step160904 : Forces 14 118 15 [1,3,0,5,11,9,0,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160905 : Forces 14 118 15 [1,3,14,5,11,9,0,10,12,0,7,6,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step184923 : Forces 14 118 18 [1,3,0,5,11,9,14,10,12,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184924 : Forces 14 118 18 [1,3,17,5,11,9,14,10,12,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step184925 : Forces 14 118 18 [1,3,0,5,11,9,14,10,12,17,7,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step180793 : Forces 14 118 17 [1,3,0,5,11,9,14,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step184923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173764 : Forces 14 118 16 [1,3,0,5,11,9,14,10,12,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180793
  decide +kernel

theorem step160906 : Forces 14 118 15 [1,3,0,5,11,9,14,10,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173764
  decide +kernel

theorem step160907 : Forces 14 118 15 [1,3,0,5,11,9,0,10,12,14,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step133761 : Forces 14 118 14 [1,3,0,5,11,9,0,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step160904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160906⟩, True.intro⟩, True.intro⟩, step160907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88533 : Forces 14 118 13 [1,3,0,5,11,9,0,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133761
  decide +kernel

theorem step88534 : Forces 14 118 13 [1,3,0,5,11,9,0,10,0,12,7,6,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step50118 : Forces 14 118 12 [1,3,0,5,11,9,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88532⟩, True.intro⟩, step88533⟩, step88534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88535 : Forces 14 118 13 [1,3,0,5,0,9,11,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88536 : Forces 14 118 13 [1,3,12,5,0,9,11,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88537 : Forces 14 118 13 [1,3,0,5,12,9,11,10,0,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step160908 : Forces 14 118 15 [1,3,0,5,0,9,11,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160909 : Forces 14 118 15 [1,3,14,5,0,9,11,10,12,0,7,6,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step180794 : Forces 14 118 17 [1,3,0,5,14,9,11,10,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180795 : Forces 14 118 17 [1,3,16,5,14,9,11,10,12,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step180796 : Forces 14 118 17 [1,3,0,5,14,9,11,10,12,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step173765 : Forces 14 118 16 [1,3,0,5,14,9,11,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step180794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160910 : Forces 14 118 15 [1,3,0,5,14,9,11,10,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173765
  decide +kernel

theorem step160911 : Forces 14 118 15 [1,3,0,5,0,9,11,10,12,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133762 : Forces 14 118 14 [1,3,0,5,0,9,11,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step160908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160909⟩, True.intro⟩, step160910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88538 : Forces 14 118 13 [1,3,0,5,0,9,11,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133762
  decide +kernel

theorem step88539 : Forces 14 118 13 [1,3,0,5,0,9,11,10,0,12,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step50119 : Forces 14 118 12 [1,3,0,5,0,9,11,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88536⟩, True.intro⟩, step88537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88538⟩, step88539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88540 : Forces 14 118 13 [1,3,0,5,0,9,0,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88541 : Forces 14 118 13 [1,3,12,5,0,9,0,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88542 : Forces 14 118 13 [1,3,0,5,12,9,0,10,11,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step88543 : Forces 14 118 13 [1,3,0,5,0,9,12,10,11,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88544 : Forces 14 118 13 [1,3,0,5,0,9,0,10,11,12,7,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step50120 : Forces 14 118 12 [1,3,0,5,0,9,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step88540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88541⟩, True.intro⟩, step88542⟩, True.intro⟩, step88543⟩, True.intro⟩, True.intro⟩, step88544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50121 : Forces 14 118 12 [1,3,0,5,0,9,0,10,0,11,7,6,2] [] Required := by
  refine priced 9997 [(256,p 0xd9a941524e622414834618830c2),(129,p 0xc94941320e61e394824418820c2),(512,p 0xb94941320e61e394824418820c2),(129,p 0xb94941320e61e314824418820c2),(384,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step27122 : Forces 14 118 11 [1,3,0,5,0,9,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step50116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50117⟩, True.intro⟩, step50118⟩, True.intro⟩, step50119⟩, True.intro⟩, step50120⟩, step50121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50122 : Forces 14 118 12 [1,3,0,5,0,9,0,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step50123 : Forces 14 118 12 [1,3,11,5,0,9,0,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step50124 : Forces 14 118 12 [1,3,0,5,11,9,0,0,10,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step88545 : Forces 14 118 13 [1,3,0,5,0,9,11,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88546 : Forces 14 118 13 [1,3,12,5,0,9,11,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88547 : Forces 14 118 13 [1,3,0,5,12,9,11,0,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step160912 : Forces 14 118 15 [1,3,0,5,0,9,11,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160913 : Forces 14 118 15 [1,3,14,5,0,9,11,12,10,0,7,6,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step160914 : Forces 14 118 15 [1,3,0,5,14,9,11,12,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step160915 : Forces 14 118 15 [1,3,0,5,0,9,11,12,10,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step133763 : Forces 14 118 14 [1,3,0,5,0,9,11,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step160912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160913⟩, True.intro⟩, step160914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88548 : Forces 14 118 13 [1,3,0,5,0,9,11,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133763
  decide +kernel

theorem step88549 : Forces 14 118 13 [1,3,0,5,0,9,11,0,10,12,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50125 : Forces 14 118 12 [1,3,0,5,0,9,11,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step88545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88546⟩, True.intro⟩, step88547⟩, True.intro⟩, True.intro⟩, step88548⟩, True.intro⟩, step88549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88550 : Forces 14 118 13 [1,3,0,5,0,9,0,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88551 : Forces 14 118 13 [1,3,12,5,0,9,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88552 : Forces 14 118 13 [1,3,0,5,12,9,0,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step88553 : Forces 14 118 13 [1,3,0,5,0,9,12,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88554 : Forces 14 118 13 [1,3,0,5,0,9,0,11,10,12,7,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step50126 : Forces 14 118 12 [1,3,0,5,0,9,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step88550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88551⟩, True.intro⟩, step88552⟩, True.intro⟩, step88553⟩, True.intro⟩, True.intro⟩, step88554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50127 : Forces 14 118 12 [1,3,0,5,0,9,0,0,10,11,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x5d524e622394834518828c2),(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step27123 : Forces 14 118 11 [1,3,0,5,0,9,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step50122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50123⟩, True.intro⟩, step50124⟩, True.intro⟩, step50125⟩, step50126⟩, True.intro⟩, step50127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27124 : Forces 14 118 11 [1,3,0,5,0,9,0,0,0,10,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14117 : Forces 14 118 10 [1,3,0,5,0,9,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step27118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27119⟩, True.intro⟩, step27120⟩, True.intro⟩, step27121⟩, step27122⟩, step27123⟩, step27124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
