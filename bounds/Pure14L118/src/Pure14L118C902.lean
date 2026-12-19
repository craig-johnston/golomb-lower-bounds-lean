import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39962 : Forces 14 118 11 [1,7,0,6,0,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step39963 : Forces 14 118 11 [1,7,10,6,0,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db54a4a0524e4d11ca40c51852882942),(45,p 0x6db54a4a04a4e44f18a40a51852882942),(266,p 0x1b6d529281293913c62902946),(45,p 0x1b6d529281293913c52902946),(178,p 0x1b65529281293913c52902946),(888,p 0x1b65529281293913452902946),(89,p 0xdb2a94940949c89a2948),(45,p 0xdb2a92940949c89a2948),(178,p 0xdaaa92940949c89a2948)] ?_
  decide +kernel

theorem step76546 : Forces 14 118 12 [1,7,0,6,10,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step76547 : Forces 14 118 12 [1,7,11,6,10,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step76548 : Forces 14 118 12 [1,7,0,6,10,11,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(317,p 0x1b6db35281493894984a4a34518828c2),(477,p 0xdb6a94940949c4a4c2c418820c2),(476,p 0x6db54a4a04a4e2c418820c2),(159,p 0x6d54c94a018c6)] ?_
  decide +kernel

theorem step124464 : Forces 14 118 13 [1,7,0,6,10,0,9,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step124465 : Forces 14 118 13 [1,7,12,6,10,0,9,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step124466 : Forces 14 118 13 [1,7,0,6,10,12,9,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step124467 : Forces 14 118 13 [1,7,0,6,10,0,9,4,11,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step124468 : Forces 14 118 13 [1,7,0,6,10,0,9,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step76549 : Forces 14 118 12 [1,7,0,6,10,0,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124465⟩, True.intro⟩, True.intro⟩, step124466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124467⟩, step124468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76550 : Forces 14 118 12 [1,7,0,6,10,0,9,4,0,11,0,3,2] [] Required := by
  refine priced 100 [(2,p 0x366ad46cd4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c831441882c518828c2),(3,p 0x366ad454a4a04a4e44831431882c418820c2),(3,p 0x366ad454a4a04a4e44631431882c418820c2)] ?_
  decide +kernel

theorem step76551 : Forces 14 118 12 [1,7,0,6,10,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step39964 : Forces 14 118 11 [1,7,0,6,10,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76547⟩, True.intro⟩, True.intro⟩, step76548⟩, True.intro⟩, True.intro⟩, step76549⟩, step76550⟩, step76551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76552 : Forces 14 118 12 [1,7,0,6,0,10,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step76553 : Forces 14 118 12 [1,7,11,6,0,10,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step76554 : Forces 14 118 12 [1,7,0,6,11,10,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(317,p 0x1b6db35281493894984a4a34518828c2),(477,p 0xdb6a94940949c4a4c2c418820c2),(476,p 0x6db54a4a04a4e2c418820c2),(159,p 0x6d54c94a018c6)] ?_
  decide +kernel

theorem step124469 : Forces 14 118 13 [1,7,0,6,0,10,9,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step124470 : Forces 14 118 13 [1,7,12,6,0,10,9,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step124471 : Forces 14 118 13 [1,7,0,6,12,10,9,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step124472 : Forces 14 118 13 [1,7,0,6,0,10,9,4,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step124473 : Forces 14 118 13 [1,7,0,6,0,10,9,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step76555 : Forces 14 118 12 [1,7,0,6,0,10,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124470⟩, True.intro⟩, step124471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124472⟩, step124473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76556 : Forces 14 118 12 [1,7,0,6,0,10,9,4,0,11,0,3,2] [] Required := by
  refine priced 9998 [(185,p 0x366ad46cd4a0524e292626414834518828c2),(371,p 0x366ad454a4a0524e25262239482c418820c2),(925,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step124474 : Forces 14 118 13 [1,7,0,6,0,10,9,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step124475 : Forces 14 118 13 [1,7,12,6,0,10,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step124476 : Forces 14 118 13 [1,7,0,6,12,10,9,4,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b54a4a04a4e2c418820c2),(1,p 0x154c94a018c6),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step124477 : Forces 14 118 13 [1,7,0,6,0,10,9,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step124478 : Forces 14 118 13 [1,7,0,6,0,10,9,4,0,12,11,3,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step76557 : Forces 14 118 12 [1,7,0,6,0,10,9,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step124474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124475⟩, True.intro⟩, step124476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124477⟩, step124478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39965 : Forces 14 118 11 [1,7,0,6,0,10,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76553⟩, True.intro⟩, step76554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76555⟩, step76556⟩, step76557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76558 : Forces 14 118 12 [1,7,0,6,0,0,9,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step76559 : Forces 14 118 12 [1,7,11,6,0,0,9,4,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36b94a48a52089a2948),(1,p 0x36a94a48a52089a2948),(1,p 0x36a94a48a5207962948)] ?_
  decide +kernel

theorem step124479 : Forces 14 118 13 [1,7,0,6,11,0,9,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step124480 : Forces 14 118 13 [1,7,12,6,11,0,9,4,10,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e318a)] ?_
  decide +kernel

theorem step124481 : Forces 14 118 13 [1,7,0,6,11,12,9,4,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step124482 : Forces 14 118 13 [1,7,0,6,11,0,9,4,10,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step124483 : Forces 14 118 13 [1,7,0,6,11,0,9,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step76560 : Forces 14 118 12 [1,7,0,6,11,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step124479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124480⟩, True.intro⟩, True.intro⟩, step124481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124482⟩, step124483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124484 : Forces 14 118 13 [1,7,0,6,0,11,9,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step124485 : Forces 14 118 13 [1,7,12,6,0,11,9,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step124486 : Forces 14 118 13 [1,7,0,6,12,11,9,4,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step124487 : Forces 14 118 13 [1,7,0,6,0,11,9,4,10,12,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step124488 : Forces 14 118 13 [1,7,0,6,0,11,9,4,10,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step76561 : Forces 14 118 12 [1,7,0,6,0,11,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step124484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124485⟩, True.intro⟩, step124486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124487⟩, step124488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76562 : Forces 14 118 12 [1,7,0,6,0,0,9,4,10,11,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76563 : Forces 14 118 12 [1,7,0,6,0,0,9,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39966 : Forces 14 118 11 [1,7,0,6,0,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76559⟩, True.intro⟩, step76560⟩, step76561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76562⟩, step76563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39967 : Forces 14 118 11 [1,7,0,6,0,0,9,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49caa2414834518828c2),(833,p 0x6cd5a8a94940949c89e31482c418820c2)] ?_
  decide +kernel

theorem step39968 : Forces 14 118 11 [1,7,0,6,0,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21422 : Forces 14 118 10 [1,7,0,6,0,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39963⟩, True.intro⟩, step39964⟩, step39965⟩, True.intro⟩, True.intro⟩, step39966⟩, step39967⟩, step39968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39969 : Forces 14 118 11 [1,7,0,6,0,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step39970 : Forces 14 118 11 [1,7,10,6,0,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x6db294914a41344d18a40a51852882942),(667,p 0x1b6ca52452904d13462902946),(333,p 0x1b5ca52452904d13462902946),(667,p 0x1b5ca52452904d13452902946)] ?_
  decide +kernel

theorem step39971 : Forces 14 118 11 [1,7,0,6,10,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(291,p 0x6db35491aa4154c9314418834618830c2),(407,p 0x6db35491aa4154c9314418834518828c2),(116,p 0x6d9294914a41344731431882c518828c2),(349,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step76564 : Forces 14 118 12 [1,7,0,6,0,10,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step76565 : Forces 14 118 12 [1,7,11,6,0,10,0,4,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6529229482641cc3462902946),(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step76566 : Forces 14 118 12 [1,7,0,6,11,10,0,4,9,0,0,3,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step124489 : Forces 14 118 13 [1,7,0,6,0,10,11,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step124490 : Forces 14 118 13 [1,7,12,6,0,10,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step124491 : Forces 14 118 13 [1,7,0,6,12,10,11,4,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step124492 : Forces 14 118 13 [1,7,0,6,0,10,11,4,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step124493 : Forces 14 118 13 [1,7,0,6,0,10,11,4,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76567 : Forces 14 118 12 [1,7,0,6,0,10,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124490⟩, True.intro⟩, step124491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124492⟩, step124493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76568 : Forces 14 118 12 [1,7,0,6,0,10,0,4,9,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step124494 : Forces 14 118 13 [1,7,0,6,0,10,0,4,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step124495 : Forces 14 118 13 [1,7,12,6,0,10,0,4,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step124496 : Forces 14 118 13 [1,7,0,6,12,10,0,4,9,0,11,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step124497 : Forces 14 118 13 [1,7,0,6,0,10,12,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step124498 : Forces 14 118 13 [1,7,0,6,0,10,0,4,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step76569 : Forces 14 118 12 [1,7,0,6,0,10,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step124494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124495⟩, True.intro⟩, step124496⟩, True.intro⟩, step124497⟩, True.intro⟩, True.intro⟩, step124498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39972 : Forces 14 118 11 [1,7,0,6,0,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76565⟩, True.intro⟩, step76566⟩, True.intro⟩, step76567⟩, True.intro⟩, True.intro⟩, step76568⟩, step76569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76570 : Forces 14 118 12 [1,7,0,6,0,0,10,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step76571 : Forces 14 118 12 [1,7,11,6,0,0,10,4,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36b94a48a52089a2948),(1,p 0x36a94a48a52089a2948),(1,p 0x36a94a48a5207962948)] ?_
  decide +kernel

theorem step76572 : Forces 14 118 12 [1,7,0,6,11,0,10,4,9,0,0,3,2] [] Required := by
  refine priced 9999 [(127,p 0x36d9aa48d520528e4c9314418834518828c2),(632,p 0x36d9aa48c520528e4c9314418834518828c2),(127,p 0xdaa5292294822318a2c418820c2),(380,p 0x6ca528318c24318818c2)] ?_
  decide +kernel

theorem step124499 : Forces 14 118 13 [1,7,0,6,0,11,10,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step124500 : Forces 14 118 13 [1,7,12,6,0,11,10,4,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step124501 : Forces 14 118 13 [1,7,0,6,12,11,10,4,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step124502 : Forces 14 118 13 [1,7,0,6,0,11,10,4,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step124503 : Forces 14 118 13 [1,7,0,6,0,11,10,4,9,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step76573 : Forces 14 118 12 [1,7,0,6,0,11,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124500⟩, True.intro⟩, step124501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124502⟩, step124503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76574 : Forces 14 118 12 [1,7,0,6,0,0,10,4,9,11,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76575 : Forces 14 118 12 [1,7,0,6,0,0,10,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39973 : Forces 14 118 11 [1,7,0,6,0,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76571⟩, True.intro⟩, step76572⟩, step76573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76574⟩, step76575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39974 : Forces 14 118 11 [1,7,0,6,0,0,0,4,9,10,0,3,2] [] Required := by
  refine priced 196 [(5,p 0x6cd5a86ad235682aaa6414834618830c2),(3,p 0x6cd5a86ad235682aaa6414834518828c2),(4,p 0x6cd5a86ad235682a9a2314834518828c2),(6,p 0x1b356a2a89a31482c418820c2),(4,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step39975 : Forces 14 118 11 [1,7,0,6,0,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21423 : Forces 14 118 10 [1,7,0,6,0,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39970⟩, True.intro⟩, step39971⟩, step39972⟩, step39973⟩, True.intro⟩, True.intro⟩, step39974⟩, step39975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21424 : Forces 14 118 10 [1,7,0,6,0,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step39976 : Forces 14 118 11 [1,7,0,6,0,0,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step39977 : Forces 14 118 11 [1,7,10,6,0,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 10002 [(714,p 0xdaa52504d13c62902946),(715,p 0x6d529282679a2948),(1428,p 0x5532528226962948)] ?_
  decide +kernel

theorem step76576 : Forces 14 118 12 [1,7,0,6,10,0,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step76577 : Forces 14 118 12 [1,7,11,6,10,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db2d282a99062873103186),(2,p 0x36a9494134473143188),(2,p 0x154c94a089e318a)] ?_
  decide +kernel

theorem step156536 : Forces 14 118 14 [1,7,0,6,10,11,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156537 : Forces 14 118 14 [1,7,13,6,10,11,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step156538 : Forces 14 118 14 [1,7,0,6,10,11,13,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step156539 : Forces 14 118 14 [1,7,0,6,10,11,0,4,13,0,9,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730839441c834618830c2),(715,p 0x14a50839c18c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step156540 : Forces 14 118 14 [1,7,0,6,10,11,0,4,0,13,9,3,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step124504 : Forces 14 118 13 [1,7,0,6,10,11,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156538⟩, True.intro⟩, step156539⟩, step156540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76578 : Forces 14 118 12 [1,7,0,6,10,11,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124504
  decide +kernel

theorem step76579 : Forces 14 118 12 [1,7,0,6,10,0,11,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step76580 : Forces 14 118 12 [1,7,0,6,10,0,0,4,11,0,9,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step76581 : Forces 14 118 12 [1,7,0,6,10,0,0,4,0,11,9,3,2] [] Required := by
  refine priced 10004 [(455,p 0xd9a94154c8314418834518828c2),(1363,p 0x5494a089e318a24318818c2),(909,p 0x1e318c)] ?_
  decide +kernel

theorem step39978 : Forces 14 118 11 [1,7,0,6,10,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76577⟩, True.intro⟩, True.intro⟩, step76578⟩, step76579⟩, True.intro⟩, step76580⟩, step76581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76582 : Forces 14 118 12 [1,7,0,6,0,10,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76583 : Forces 14 118 12 [1,7,11,6,0,10,0,4,0,0,9,3,2] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step156541 : Forces 14 118 14 [1,7,0,6,11,10,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156542 : Forces 14 118 14 [1,7,13,6,11,10,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step156543 : Forces 14 118 14 [1,7,0,6,11,10,13,4,0,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step156544 : Forces 14 118 14 [1,7,0,6,11,10,0,4,13,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step156545 : Forces 14 118 14 [1,7,0,6,11,10,0,4,0,13,9,3,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step124505 : Forces 14 118 13 [1,7,0,6,11,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156543⟩, True.intro⟩, step156544⟩, step156545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76584 : Forces 14 118 12 [1,7,0,6,11,10,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124505
  decide +kernel

theorem step156546 : Forces 14 118 14 [1,7,0,6,0,10,11,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step156547 : Forces 14 118 14 [1,7,13,6,0,10,11,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step184365 : Forces 14 118 17 [1,7,0,6,13,10,11,4,0,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step184366 : Forces 14 118 17 [1,7,16,6,13,10,11,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 23 ?_
  decide +kernel

theorem step186216 : Forces 14 118 18 [1,7,0,6,13,10,11,4,16,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186217 : Forces 14 118 18 [1,7,17,6,13,10,11,4,16,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step186218 : Forces 14 118 18 [1,7,0,6,13,10,11,4,16,17,9,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step184367 : Forces 14 118 17 [1,7,0,6,13,10,11,4,16,0,9,3,2] [] Required := by
  refine splitGap ?_ step186216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184368 : Forces 14 118 17 [1,7,0,6,13,10,11,4,0,16,9,3,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step179892 : Forces 14 118 16 [1,7,0,6,13,10,11,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step184365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184367⟩, step184368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171766 : Forces 14 118 15 [1,7,0,6,13,10,11,4,0,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step179892
  decide +kernel

theorem step156548 : Forces 14 118 14 [1,7,0,6,13,10,11,4,0,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171766
  decide +kernel

theorem step156549 : Forces 14 118 14 [1,7,0,6,0,10,11,4,13,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step156550 : Forces 14 118 14 [1,7,0,6,0,10,11,4,0,13,9,3,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step124506 : Forces 14 118 13 [1,7,0,6,0,10,11,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156547⟩, True.intro⟩, step156548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156549⟩, step156550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76585 : Forces 14 118 12 [1,7,0,6,0,10,11,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124506
  decide +kernel

theorem step156551 : Forces 14 118 14 [1,7,0,6,0,10,0,4,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step156552 : Forces 14 118 14 [1,7,13,6,0,10,0,4,11,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x16a5111ce61a2948)] ?_
  decide +kernel

theorem step156553 : Forces 14 118 14 [1,7,0,6,13,10,0,4,11,0,9,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730839441c834618830c2),(384,p 0xd9aa48d520a92730839441c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step156554 : Forces 14 118 14 [1,7,0,6,0,10,13,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step156555 : Forces 14 118 14 [1,7,0,6,0,10,0,4,11,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step124507 : Forces 14 118 13 [1,7,0,6,0,10,0,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step156551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156552⟩, True.intro⟩, step156553⟩, True.intro⟩, step156554⟩, True.intro⟩, True.intro⟩, step156555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76586 : Forces 14 118 12 [1,7,0,6,0,10,0,4,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124507
  decide +kernel

theorem step76587 : Forces 14 118 12 [1,7,0,6,0,10,0,4,0,11,9,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9a941524e622414834518828c2),(454,p 0xa94941320e61e314824418820c2),(455,p 0xa94941120e61a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step39979 : Forces 14 118 11 [1,7,0,6,0,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76583⟩, True.intro⟩, step76584⟩, True.intro⟩, step76585⟩, True.intro⟩, step76586⟩, step76587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39980 : Forces 14 118 11 [1,7,0,6,0,0,10,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step39981 : Forces 14 118 11 [1,7,0,6,0,0,0,4,10,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step39982 : Forces 14 118 11 [1,7,0,6,0,0,0,4,0,10,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1729282689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step21425 : Forces 14 118 10 [1,7,0,6,0,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step39976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39977⟩, True.intro⟩, step39978⟩, step39979⟩, step39980⟩, True.intro⟩, step39981⟩, step39982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4840 : Forces 14 118 8 [1,0,7,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(41,p 0x1b6db35282aaa6494820a31a3082),(248,p 0x1b6db2d282a9a2394818a3162882),(83,p 0x1b6d72928269a2394818a3162882),(83,p 0x1b6d729282699e314814a3122082),(165,p 0x1b6d729282689e314814a3122082),(248,p 0x1b6d729282689a314814a3122082),(330,p 0x1b6d529282689a314814a3122082),(83,p 0x1b55529282689a314814a3122082),(83,p 0xdaaa94941344d18a4122082),(165,p 0xdaa992941344d14a4122082)] ?_
  decide +kernel

theorem step4841 : Forces 14 118 8 [1,0,0,6,7,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(596,p 0x1b6db35282a99062883106962882),(92,p 0x1b6d729282699062883106962882),(138,p 0x1b6d529282689062883106962882),(91,p 0x1b6d529282689062883105962882),(230,p 0x36aa64a5044631848e1882),(137,p 0x2d6b0a1082)] ?_
  decide +kernel

end Pure14L118
