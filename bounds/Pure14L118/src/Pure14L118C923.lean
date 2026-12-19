import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40350 : Forces 14 118 11 [1,6,0,0,0,8,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step40351 : Forces 14 118 11 [1,6,10,0,0,8,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step77447 : Forces 14 118 12 [1,6,0,10,0,8,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77448 : Forces 14 118 12 [1,6,11,10,0,8,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step125475 : Forces 14 118 13 [1,6,0,10,11,8,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125476 : Forces 14 118 13 [1,6,12,10,11,8,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step125477 : Forces 14 118 13 [1,6,0,10,11,8,9,12,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step125478 : Forces 14 118 13 [1,6,0,10,11,8,9,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125479 : Forces 14 118 13 [1,6,0,10,11,8,9,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77449 : Forces 14 118 12 [1,6,0,10,11,8,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125477⟩, True.intro⟩, step125478⟩, step125479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125480 : Forces 14 118 13 [1,6,0,10,0,8,9,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125481 : Forces 14 118 13 [1,6,12,10,0,8,9,11,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step125482 : Forces 14 118 13 [1,6,0,10,12,8,9,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125483 : Forces 14 118 13 [1,6,0,10,0,8,9,11,4,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125484 : Forces 14 118 13 [1,6,0,10,0,8,9,11,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77450 : Forces 14 118 12 [1,6,0,10,0,8,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125481⟩, True.intro⟩, step125482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125483⟩, step125484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77451 : Forces 14 118 12 [1,6,0,10,0,8,9,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125485 : Forces 14 118 13 [1,6,0,10,0,8,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step157037 : Forces 14 118 14 [1,6,12,10,0,8,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step157038 : Forces 14 118 14 [1,6,12,10,13,8,9,0,4,0,11,3,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c),(1539,p 0x15294926420e)] ?_
  decide +kernel

theorem step157039 : Forces 14 118 14 [1,6,12,10,0,8,9,13,4,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step157040 : Forces 14 118 14 [1,6,12,10,0,8,9,0,4,13,11,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step125486 : Forces 14 118 13 [1,6,12,10,0,8,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157038⟩, True.intro⟩, True.intro⟩, step157039⟩, True.intro⟩, step157040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157041 : Forces 14 118 14 [1,6,0,10,12,8,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157042 : Forces 14 118 14 [1,6,13,10,12,8,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step157043 : Forces 14 118 14 [1,6,0,10,12,8,9,13,4,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step157044 : Forces 14 118 14 [1,6,0,10,12,8,9,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step125487 : Forces 14 118 13 [1,6,0,10,12,8,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157043⟩, True.intro⟩, step157044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125488 : Forces 14 118 13 [1,6,0,10,0,8,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125489 : Forces 14 118 13 [1,6,0,10,0,8,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77452 : Forces 14 118 12 [1,6,0,10,0,8,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125486⟩, True.intro⟩, step125487⟩, True.intro⟩, True.intro⟩, step125488⟩, True.intro⟩, step125489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40352 : Forces 14 118 11 [1,6,0,10,0,8,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77448⟩, True.intro⟩, step77449⟩, True.intro⟩, True.intro⟩, step77450⟩, True.intro⟩, step77451⟩, step77452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77453 : Forces 14 118 12 [1,6,0,0,10,8,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step77454 : Forces 14 118 12 [1,6,11,0,10,8,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step125490 : Forces 14 118 13 [1,6,0,11,10,8,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125491 : Forces 14 118 13 [1,6,12,11,10,8,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step125492 : Forces 14 118 13 [1,6,0,11,10,8,9,12,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step125493 : Forces 14 118 13 [1,6,0,11,10,8,9,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125494 : Forces 14 118 13 [1,6,0,11,10,8,9,0,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77455 : Forces 14 118 12 [1,6,0,11,10,8,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125492⟩, True.intro⟩, step125493⟩, step125494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125495 : Forces 14 118 13 [1,6,0,0,10,8,9,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step125496 : Forces 14 118 13 [1,6,12,0,10,8,9,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step125497 : Forces 14 118 13 [1,6,0,12,10,8,9,11,4,0,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step125498 : Forces 14 118 13 [1,6,0,0,10,8,9,11,4,12,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125499 : Forces 14 118 13 [1,6,0,0,10,8,9,11,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77456 : Forces 14 118 12 [1,6,0,0,10,8,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125496⟩, step125497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125498⟩, step125499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125500 : Forces 14 118 13 [1,6,0,0,10,8,9,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step125501 : Forces 14 118 13 [1,6,12,0,10,8,9,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step125502 : Forces 14 118 13 [1,6,0,12,10,8,9,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125503 : Forces 14 118 13 [1,6,0,0,10,8,9,12,4,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125504 : Forces 14 118 13 [1,6,0,0,10,8,9,0,4,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77457 : Forces 14 118 12 [1,6,0,0,10,8,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125501⟩, step125502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125503⟩, True.intro⟩, True.intro⟩, step125504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125505 : Forces 14 118 13 [1,6,0,0,10,8,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125506 : Forces 14 118 13 [1,6,12,0,10,8,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step157045 : Forces 14 118 14 [1,6,0,12,10,8,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157046 : Forces 14 118 14 [1,6,13,12,10,8,9,0,4,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a),(1,p 0xa5284a10)] ?_
  decide +kernel

theorem step157047 : Forces 14 118 14 [1,6,0,12,10,8,9,13,4,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step157048 : Forces 14 118 14 [1,6,0,12,10,8,9,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step125507 : Forces 14 118 13 [1,6,0,12,10,8,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157047⟩, True.intro⟩, step157048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125508 : Forces 14 118 13 [1,6,0,0,10,8,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125509 : Forces 14 118 13 [1,6,0,0,10,8,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77458 : Forces 14 118 12 [1,6,0,0,10,8,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125506⟩, step125507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125508⟩, True.intro⟩, step125509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40353 : Forces 14 118 11 [1,6,0,0,10,8,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77454⟩, step77455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77456⟩, True.intro⟩, step77457⟩, step77458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77459 : Forces 14 118 12 [1,6,0,0,0,8,9,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step77460 : Forces 14 118 12 [1,6,11,0,0,8,9,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step125510 : Forces 14 118 13 [1,6,0,11,0,8,9,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125511 : Forces 14 118 13 [1,6,12,11,0,8,9,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step125512 : Forces 14 118 13 [1,6,0,11,12,8,9,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step125513 : Forces 14 118 13 [1,6,0,11,0,8,9,10,4,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad2356822394834518828c2),(454,p 0x6cd5a86ad22d6822394834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step125514 : Forces 14 118 13 [1,6,0,11,0,8,9,10,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77461 : Forces 14 118 12 [1,6,0,11,0,8,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125511⟩, True.intro⟩, step125512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125513⟩, step125514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77462 : Forces 14 118 12 [1,6,0,0,11,8,9,10,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step77463 : Forces 14 118 12 [1,6,0,0,0,8,9,10,4,11,0,3,2] [] Required := by
  refine priced 10003 [(80,p 0xd9ab50d5a46ad04cf34618830c2),(16,p 0xd9ab50d5a45ad04cf34618830c2),(605,p 0xd9ab50d5a45ad044f34518828c2),(127,p 0x6cd5a862d23cd2c418820c2),(159,p 0x6cc5a85ad23cb24418820c2),(32,p 0x6ad634b24418820c2),(255,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step77464 : Forces 14 118 12 [1,6,0,0,0,8,9,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40354 : Forces 14 118 11 [1,6,0,0,0,8,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77460⟩, step77461⟩, step77462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77463⟩, step77464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77465 : Forces 14 118 12 [1,6,0,0,0,8,9,0,4,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step77466 : Forces 14 118 12 [1,6,11,0,0,8,9,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step77467 : Forces 14 118 12 [1,6,0,11,0,8,9,0,4,10,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step77468 : Forces 14 118 12 [1,6,0,0,11,8,9,0,4,10,0,3,2] [] Required := by
  refine priced 9997 [(241,p 0x366ad435692e520e290612828f34518828c2),(361,p 0x366ad435692a520e250610828f34518828c2),(482,p 0x1b356a1ab495290712830d2c418820c2)] ?_
  decide +kernel

theorem step77469 : Forces 14 118 12 [1,6,0,0,0,8,9,11,4,10,0,3,2] [] Required := by
  refine priced 10003 [(80,p 0xd9ab50d5a46ad04cf34618830c2),(16,p 0xd9ab50d5a45ad04cf34618830c2),(605,p 0xd9ab50d5a45ad044f34518828c2),(127,p 0x6cd5a862d23cd2c418820c2),(159,p 0x6cc5a85ad23cb24418820c2),(32,p 0x6ad634b24418820c2),(255,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step77470 : Forces 14 118 12 [1,6,0,0,0,8,9,0,4,10,11,3,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step40355 : Forces 14 118 11 [1,6,0,0,0,8,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step77465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77466⟩, step77467⟩, step77468⟩, True.intro⟩, True.intro⟩, step77469⟩, True.intro⟩, True.intro⟩, step77470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77471 : Forces 14 118 12 [1,6,0,0,0,8,9,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step77472 : Forces 14 118 12 [1,6,11,0,0,8,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step125515 : Forces 14 118 13 [1,6,0,11,0,8,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step172000 : Forces 14 118 15 [1,6,12,11,0,8,9,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step184431 : Forces 14 118 17 [1,6,12,11,14,8,9,0,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184432 : Forces 14 118 17 [1,6,12,11,14,8,9,16,4,0,10,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step184433 : Forces 14 118 17 [1,6,12,11,14,8,9,0,4,16,10,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step180005 : Forces 14 118 16 [1,6,12,11,14,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184432⟩, True.intro⟩, step184433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172001 : Forces 14 118 15 [1,6,12,11,14,8,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180005
  decide +kernel

theorem step172002 : Forces 14 118 15 [1,6,12,11,0,8,9,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step172003 : Forces 14 118 15 [1,6,12,11,0,8,9,0,4,14,10,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step157049 : Forces 14 118 14 [1,6,12,11,0,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172001⟩, True.intro⟩, True.intro⟩, step172002⟩, True.intro⟩, step172003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125516 : Forces 14 118 13 [1,6,12,11,0,8,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157049
  decide +kernel

theorem step172004 : Forces 14 118 15 [1,6,0,11,12,8,9,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172005 : Forces 14 118 15 [1,6,14,11,12,8,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step172006 : Forces 14 118 15 [1,6,0,11,12,8,9,14,4,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step172007 : Forces 14 118 15 [1,6,0,11,12,8,9,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step157050 : Forces 14 118 14 [1,6,0,11,12,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172006⟩, True.intro⟩, step172007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125517 : Forces 14 118 13 [1,6,0,11,12,8,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157050
  decide +kernel

theorem step125518 : Forces 14 118 13 [1,6,0,11,0,8,9,12,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9229481e314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step125519 : Forces 14 118 13 [1,6,0,11,0,8,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77473 : Forces 14 118 12 [1,6,0,11,0,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125516⟩, True.intro⟩, step125517⟩, True.intro⟩, True.intro⟩, step125518⟩, True.intro⟩, step125519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125520 : Forces 14 118 13 [1,6,0,0,11,8,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125521 : Forces 14 118 13 [1,6,12,0,11,8,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step172008 : Forces 14 118 15 [1,6,0,12,11,8,9,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step184434 : Forces 14 118 17 [1,6,14,12,11,8,9,0,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184435 : Forces 14 118 17 [1,6,14,12,11,8,9,16,4,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step184436 : Forces 14 118 17 [1,6,14,12,11,8,9,0,4,16,10,3,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step180006 : Forces 14 118 16 [1,6,14,12,11,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184435⟩, True.intro⟩, step184436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172009 : Forces 14 118 15 [1,6,14,12,11,8,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180006
  decide +kernel

theorem step172010 : Forces 14 118 15 [1,6,0,12,11,8,9,14,4,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step172011 : Forces 14 118 15 [1,6,0,12,11,8,9,0,4,14,10,3,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step157051 : Forces 14 118 14 [1,6,0,12,11,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172010⟩, True.intro⟩, step172011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125522 : Forces 14 118 13 [1,6,0,12,11,8,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157051
  decide +kernel

theorem step125523 : Forces 14 118 13 [1,6,0,0,11,8,9,12,4,0,10,3,2] [] Required := by
  refine priced 2 [(2,p 0x294a1218c6)] ?_
  decide +kernel

theorem step125524 : Forces 14 118 13 [1,6,0,0,11,8,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step77474 : Forces 14 118 12 [1,6,0,0,11,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125521⟩, step125522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125523⟩, True.intro⟩, step125524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77475 : Forces 14 118 12 [1,6,0,0,0,8,9,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77476 : Forces 14 118 12 [1,6,0,0,0,8,9,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40356 : Forces 14 118 11 [1,6,0,0,0,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77472⟩, step77473⟩, step77474⟩, True.intro⟩, True.intro⟩, step77475⟩, True.intro⟩, step77476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21631 : Forces 14 118 10 [1,6,0,0,0,8,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40351⟩, step40352⟩, step40353⟩, True.intro⟩, True.intro⟩, step40354⟩, True.intro⟩, step40355⟩, step40356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40357 : Forces 14 118 11 [1,6,0,0,0,8,0,9,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step77477 : Forces 14 118 12 [1,6,10,0,0,8,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step125525 : Forces 14 118 13 [1,6,10,11,0,8,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step172012 : Forces 14 118 15 [1,6,10,11,12,8,0,9,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172013 : Forces 14 118 15 [1,6,10,11,12,8,14,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step172014 : Forces 14 118 15 [1,6,10,11,12,8,0,9,4,14,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step172015 : Forces 14 118 15 [1,6,10,11,12,8,0,9,4,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step157052 : Forces 14 118 14 [1,6,10,11,12,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172013⟩, True.intro⟩, True.intro⟩, step172014⟩, step172015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125526 : Forces 14 118 13 [1,6,10,11,12,8,0,9,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step157052
  decide +kernel

theorem step125527 : Forces 14 118 13 [1,6,10,11,0,8,12,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step125528 : Forces 14 118 13 [1,6,10,11,0,8,0,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125529 : Forces 14 118 13 [1,6,10,11,0,8,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77478 : Forces 14 118 12 [1,6,10,11,0,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125526⟩, True.intro⟩, step125527⟩, True.intro⟩, True.intro⟩, step125528⟩, step125529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125530 : Forces 14 118 13 [1,6,10,0,11,8,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step125531 : Forces 14 118 13 [1,6,10,12,11,8,0,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48c520a92730939439c8),(715,p 0x6d529492239cc)] ?_
  decide +kernel

theorem step172016 : Forces 14 118 15 [1,6,10,0,11,8,12,9,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step172017 : Forces 14 118 15 [1,6,10,14,11,8,12,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step172018 : Forces 14 118 15 [1,6,10,0,11,8,12,9,4,14,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a078c41862083102),(370,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172019 : Forces 14 118 15 [1,6,10,0,11,8,12,9,4,0,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step157053 : Forces 14 118 14 [1,6,10,0,11,8,12,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172018⟩, step172019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125532 : Forces 14 118 13 [1,6,10,0,11,8,12,9,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step157053
  decide +kernel

theorem step125533 : Forces 14 118 13 [1,6,10,0,11,8,0,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125534 : Forces 14 118 13 [1,6,10,0,11,8,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77479 : Forces 14 118 12 [1,6,10,0,11,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125531⟩, True.intro⟩, True.intro⟩, step125532⟩, True.intro⟩, True.intro⟩, step125533⟩, step125534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125535 : Forces 14 118 13 [1,6,10,0,0,8,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9029472278c41852082902),(2,p 0xdb6529229481e68841842082102),(2,p 0x1b294a1a2108)] ?_
  decide +kernel

theorem step125536 : Forces 14 118 13 [1,6,10,12,0,8,11,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step125537 : Forces 14 118 13 [1,6,10,0,12,8,11,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125538 : Forces 14 118 13 [1,6,10,0,0,8,11,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125539 : Forces 14 118 13 [1,6,10,0,0,8,11,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77480 : Forces 14 118 12 [1,6,10,0,0,8,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125536⟩, step125537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125538⟩, step125539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77481 : Forces 14 118 12 [1,6,10,0,0,8,0,9,4,11,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad435691ab41528e62268c41852082902),(1667,p 0x1ce7162108)] ?_
  decide +kernel

theorem step77482 : Forces 14 118 12 [1,6,10,0,0,8,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40358 : Forces 14 118 11 [1,6,10,0,0,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77478⟩, step77479⟩, True.intro⟩, step77480⟩, True.intro⟩, True.intro⟩, step77481⟩, step77482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77483 : Forces 14 118 12 [1,6,0,10,0,8,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step125540 : Forces 14 118 13 [1,6,11,10,0,8,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step172020 : Forces 14 118 15 [1,6,11,10,12,8,0,9,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172021 : Forces 14 118 15 [1,6,11,10,12,8,14,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step172022 : Forces 14 118 15 [1,6,11,10,12,8,0,9,4,14,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step172023 : Forces 14 118 15 [1,6,11,10,12,8,0,9,4,0,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step157054 : Forces 14 118 14 [1,6,11,10,12,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172021⟩, True.intro⟩, True.intro⟩, step172022⟩, step172023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125541 : Forces 14 118 13 [1,6,11,10,12,8,0,9,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step157054
  decide +kernel

theorem step125542 : Forces 14 118 13 [1,6,11,10,0,8,12,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step125543 : Forces 14 118 13 [1,6,11,10,0,8,0,9,4,12,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(185,p 0x366ad435692a49cc3c62902946),(185,p 0x39ce)] ?_
  decide +kernel

theorem step125544 : Forces 14 118 13 [1,6,11,10,0,8,0,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step77484 : Forces 14 118 12 [1,6,11,10,0,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125541⟩, True.intro⟩, step125542⟩, True.intro⟩, True.intro⟩, step125543⟩, step125544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125545 : Forces 14 118 13 [1,6,0,10,11,8,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step125546 : Forces 14 118 13 [1,6,12,10,11,8,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step125547 : Forces 14 118 13 [1,6,0,10,11,8,12,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step125548 : Forces 14 118 13 [1,6,0,10,11,8,0,9,4,12,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(715,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step125549 : Forces 14 118 13 [1,6,0,10,11,8,0,9,4,0,12,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step77485 : Forces 14 118 12 [1,6,0,10,11,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125547⟩, True.intro⟩, True.intro⟩, step125548⟩, step125549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125550 : Forces 14 118 13 [1,6,0,10,0,8,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125551 : Forces 14 118 13 [1,6,12,10,0,8,11,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step125552 : Forces 14 118 13 [1,6,0,10,12,8,11,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step125553 : Forces 14 118 13 [1,6,0,10,0,8,11,9,4,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad2356822394834518828c2),(454,p 0x6cd5a86ad22d6822394834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step172024 : Forces 14 118 15 [1,6,0,10,0,8,11,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172025 : Forces 14 118 15 [1,6,14,10,0,8,11,9,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step172026 : Forces 14 118 15 [1,6,0,10,14,8,11,9,4,0,12,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step172027 : Forces 14 118 15 [1,6,0,10,0,8,11,9,4,14,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step157055 : Forces 14 118 14 [1,6,0,10,0,8,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172025⟩, True.intro⟩, step172026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125554 : Forces 14 118 13 [1,6,0,10,0,8,11,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step157055
  decide +kernel

theorem step77486 : Forces 14 118 12 [1,6,0,10,0,8,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125551⟩, True.intro⟩, step125552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125553⟩, step125554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77487 : Forces 14 118 12 [1,6,0,10,0,8,0,9,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step125555 : Forces 14 118 13 [1,6,0,10,0,8,0,9,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step125556 : Forces 14 118 13 [1,6,12,10,0,8,0,9,4,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step125557 : Forces 14 118 13 [1,6,0,10,12,8,0,9,4,0,11,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step180007 : Forces 14 118 16 [1,6,0,10,0,8,12,9,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step180008 : Forces 14 118 16 [1,6,15,10,0,8,12,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step180009 : Forces 14 118 16 [1,6,0,10,15,8,12,9,4,0,11,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step180010 : Forces 14 118 16 [1,6,0,10,0,8,12,9,4,15,11,3,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step172028 : Forces 14 118 15 [1,6,0,10,0,8,12,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step180007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180008⟩, True.intro⟩, step180009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157056 : Forces 14 118 14 [1,6,0,10,0,8,12,9,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step172028
  decide +kernel

theorem step125558 : Forces 14 118 13 [1,6,0,10,0,8,12,9,4,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step157056
  decide +kernel

theorem step125559 : Forces 14 118 13 [1,6,0,10,0,8,0,9,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77488 : Forces 14 118 12 [1,6,0,10,0,8,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125556⟩, True.intro⟩, step125557⟩, True.intro⟩, step125558⟩, True.intro⟩, True.intro⟩, step125559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40359 : Forces 14 118 11 [1,6,0,10,0,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77484⟩, True.intro⟩, step77485⟩, True.intro⟩, step77486⟩, True.intro⟩, True.intro⟩, step77487⟩, step77488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77489 : Forces 14 118 12 [1,6,0,0,10,8,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step77490 : Forces 14 118 12 [1,6,11,0,10,8,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step77491 : Forces 14 118 12 [1,6,0,11,10,8,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step77492 : Forces 14 118 12 [1,6,0,0,10,8,11,9,4,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step77493 : Forces 14 118 12 [1,6,0,0,10,8,0,9,4,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step77494 : Forces 14 118 12 [1,6,0,0,10,8,0,9,4,0,11,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a0e73891c318818c2),(1482,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step40360 : Forces 14 118 11 [1,6,0,0,10,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77490⟩, step77491⟩, True.intro⟩, True.intro⟩, step77492⟩, True.intro⟩, True.intro⟩, step77493⟩, step77494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77495 : Forces 14 118 12 [1,6,0,0,0,8,10,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step77496 : Forces 14 118 12 [1,6,11,0,0,8,10,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step125560 : Forces 14 118 13 [1,6,0,11,0,8,10,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125561 : Forces 14 118 13 [1,6,12,11,0,8,10,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step125562 : Forces 14 118 13 [1,6,0,11,12,8,10,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step125563 : Forces 14 118 13 [1,6,0,11,0,8,10,9,4,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad2356822394834518828c2),(454,p 0x6cd5a86ad22d6822394834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step172029 : Forces 14 118 15 [1,6,0,11,0,8,10,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172030 : Forces 14 118 15 [1,6,14,11,0,8,10,9,4,0,12,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step184437 : Forces 14 118 17 [1,6,0,11,14,8,10,9,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184438 : Forces 14 118 17 [1,6,16,11,14,8,10,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step184439 : Forces 14 118 17 [1,6,0,11,14,8,10,9,4,16,12,3,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180011 : Forces 14 118 16 [1,6,0,11,14,8,10,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172031 : Forces 14 118 15 [1,6,0,11,14,8,10,9,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step180011
  decide +kernel

theorem step172032 : Forces 14 118 15 [1,6,0,11,0,8,10,9,4,14,12,3,2] [] Required := by
  refine collision 5 9 9 13 31 ?_
  decide +kernel

theorem step157057 : Forces 14 118 14 [1,6,0,11,0,8,10,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172030⟩, True.intro⟩, step172031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125564 : Forces 14 118 13 [1,6,0,11,0,8,10,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step157057
  decide +kernel

theorem step77497 : Forces 14 118 12 [1,6,0,11,0,8,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125561⟩, True.intro⟩, step125562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125563⟩, step125564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77498 : Forces 14 118 12 [1,6,0,0,11,8,10,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step77499 : Forces 14 118 12 [1,6,0,0,0,8,10,9,4,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step77500 : Forces 14 118 12 [1,6,0,0,0,8,10,9,4,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step40361 : Forces 14 118 11 [1,6,0,0,0,8,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77496⟩, step77497⟩, step77498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77499⟩, step77500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40362 : Forces 14 118 11 [1,6,0,0,0,8,0,9,4,10,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40363 : Forces 14 118 11 [1,6,0,0,0,8,0,9,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21632 : Forces 14 118 10 [1,6,0,0,0,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40358⟩, step40359⟩, step40360⟩, True.intro⟩, step40361⟩, True.intro⟩, True.intro⟩, step40362⟩, step40363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40364 : Forces 14 118 11 [1,6,0,0,0,8,0,0,4,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step77501 : Forces 14 118 12 [1,6,10,0,0,8,0,0,4,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step77502 : Forces 14 118 12 [1,6,10,11,0,8,0,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x366ad435692aa92730f18a40c51852882942),(185,p 0xd9ab50d5a4aaa49cc3c62902946),(556,p 0x4c739c294a)] ?_
  decide +kernel

theorem step77503 : Forces 14 118 12 [1,6,10,0,11,8,0,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad4356936a94730939478c41862083102),(334,p 0x366ad435692aa92730739468c41852082902),(333,p 0x366ad435692aa92730739468a41842082102)] ?_
  decide +kernel

theorem step125565 : Forces 14 118 13 [1,6,10,0,0,8,11,0,4,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step125566 : Forces 14 118 13 [1,6,10,12,0,8,11,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x1b356a1ab495290712830f18a40c51852882942),(185,p 0x6cd5a86ad254a41c4a0c3c62902946),(556,p 0x9420294a)] ?_
  decide +kernel

theorem step172033 : Forces 14 118 15 [1,6,10,0,12,8,11,0,4,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step172034 : Forces 14 118 15 [1,6,10,14,12,8,11,0,4,9,0,3,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step172035 : Forces 14 118 15 [1,6,10,0,12,8,11,14,4,9,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x1b356a1ab48b5a078c41852082902),(172,p 0xd9ab50d5a468a41842082102)] ?_
  decide +kernel

theorem step172036 : Forces 14 118 15 [1,6,10,0,12,8,11,0,4,9,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step157058 : Forces 14 118 14 [1,6,10,0,12,8,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step172033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172035⟩, True.intro⟩, True.intro⟩, step172036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125567 : Forces 14 118 13 [1,6,10,0,12,8,11,0,4,9,0,3,2] [] Required := by
  refine advance 8 10 ?_ step157058
  decide +kernel

theorem step125568 : Forces 14 118 13 [1,6,10,0,0,8,11,12,4,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step125569 : Forces 14 118 13 [1,6,10,0,0,8,11,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77504 : Forces 14 118 12 [1,6,10,0,0,8,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step125565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125566⟩, step125567⟩, True.intro⟩, True.intro⟩, step125568⟩, True.intro⟩, True.intro⟩, step125569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77505 : Forces 14 118 12 [1,6,10,0,0,8,0,11,4,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad435691ab41528e62268c41852082902),(1667,p 0x1ce7162108)] ?_
  decide +kernel

theorem step77506 : Forces 14 118 12 [1,6,10,0,0,8,0,0,4,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40365 : Forces 14 118 11 [1,6,10,0,0,8,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step77501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77502⟩, step77503⟩, True.intro⟩, step77504⟩, step77505⟩, True.intro⟩, True.intro⟩, step77506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40366 : Forces 14 118 11 [1,6,0,10,0,8,0,0,4,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step40367 : Forces 14 118 11 [1,6,0,0,10,8,0,0,4,9,0,3,2] [] Required := by
  refine priced 10002 [(167,p 0x6cd5a86ad26d528e612728f34618830c2),(500,p 0x6cd5a86ad25d524e610728f34518828c2),(333,p 0x6cd5a86ad255524e60e728d2c418820c2),(333,p 0x739c18c6)] ?_
  decide +kernel

theorem step40368 : Forces 14 118 11 [1,6,0,0,0,8,10,0,4,9,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step40369 : Forces 14 118 11 [1,6,0,0,0,8,0,10,4,9,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40370 : Forces 14 118 11 [1,6,0,0,0,8,0,0,4,9,10,3,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step21633 : Forces 14 118 10 [1,6,0,0,0,8,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step40364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40365⟩, step40366⟩, step40367⟩, True.intro⟩, step40368⟩, step40369⟩, True.intro⟩, True.intro⟩, step40370⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
