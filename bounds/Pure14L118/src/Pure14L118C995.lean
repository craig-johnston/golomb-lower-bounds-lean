import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22399 : Forces 14 118 10 [3,1,0,0,6,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22400 : Forces 14 118 10 [3,1,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(118,p 0xdb6daa520e44831478a41852082902),(353,p 0xdb6baa4a0e44831478a41852082902),(117,p 0xdb6baa4a0e44831468a41852082902),(471,p 0xdb6aaa4a0e44831458a41852082902),(117,p 0x6db55321071e398a2c420c2104),(2118,p 0x5d54c8420318c)] ?_
  decide +kernel

theorem step22401 : Forces 14 118 10 [3,1,0,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(805,p 0xdb6daa520e4c831439882c518828c2),(115,p 0xdb6baa4a0e44831439882c518828c2),(229,p 0xdb6aa64a0e44831439882c418820c2),(115,p 0x1ab59344841c18c6),(230,p 0x2d6b264210)] ?_
  decide +kernel

theorem step42058 : Forces 14 118 11 [3,1,0,0,6,9,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step42059 : Forces 14 118 11 [3,1,10,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(317,p 0x6db6d5290712830941478c41862083102),(318,p 0x6db655250710830841478c41862083102),(317,p 0x1b55344841c2108),(1111,p 0x6d54c84202108),(318,p 0x5d54c84202108),(2540,p 0xaa64210)] ?_
  decide +kernel

theorem step42060 : Forces 14 118 11 [3,1,0,10,6,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0x6db6d72907128309414420834618830c2),(445,p 0x6db6d72907128309414420834618828c2),(222,p 0x6db6d52507128308414420834618828c2)] ?_
  decide +kernel

theorem step42061 : Forces 14 118 11 [3,1,0,0,6,9,8,10,0,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step42062 : Forces 14 118 11 [3,1,0,0,6,9,8,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x6db35492e520e250612828f34618828c2),(715,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step80414 : Forces 14 118 12 [3,1,0,0,6,9,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80415 : Forces 14 118 12 [3,1,11,0,6,9,8,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80416 : Forces 14 118 12 [3,1,0,11,6,9,8,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128488 : Forces 14 118 13 [3,1,0,0,6,9,8,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128489 : Forces 14 118 13 [3,1,12,0,6,9,8,11,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step128490 : Forces 14 118 13 [3,1,0,12,6,9,8,11,0,10,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step128491 : Forces 14 118 13 [3,1,0,0,6,9,8,11,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step128492 : Forces 14 118 13 [3,1,0,0,6,9,8,11,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80417 : Forces 14 118 12 [3,1,0,0,6,9,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step128488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128489⟩, step128490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128491⟩, True.intro⟩, step128492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80418 : Forces 14 118 12 [3,1,0,0,6,9,8,0,11,10,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad435692e520e250612828f34618828c2),(715,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step80419 : Forces 14 118 12 [3,1,0,0,6,9,8,0,0,10,11,5,2] [] Required := by
  refine priced 5001 [(139,p 0xdaa4a0e210610828f34618830c2),(972,p 0x553210710830d1c318818c2),(139,p 0x990840b1c318818c2)] ?_
  decide +kernel

theorem step42063 : Forces 14 118 11 [3,1,0,0,6,9,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step80414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80415⟩, step80416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80417⟩, step80418⟩, True.intro⟩, step80419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42064 : Forces 14 118 11 [3,1,0,0,6,9,8,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step22402 : Forces 14 118 10 [3,1,0,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42059⟩, step42060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42061⟩, step42062⟩, step42063⟩, step42064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42065 : Forces 14 118 11 [3,1,0,0,6,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step42066 : Forces 14 118 11 [3,1,10,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6db5ca4a0524e4c831468a41852082902),(527,p 0x6db54a4a04a4e44831468a41852082902),(526,p 0x36aa64a503c63142108),(526,p 0x175494a4318c),(1053,p 0xbaa4a52),(526,p 0x2a4a52)] ?_
  decide +kernel

theorem step42067 : Forces 14 118 11 [3,1,0,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6db6cb4a0524e4c831441882c518828c2),(370,p 0x6db5ca4a04a4e4c831439882c518828c2),(185,p 0x6db5ca4a04a4e44731431882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step80420 : Forces 14 118 12 [3,1,0,0,6,10,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step80421 : Forces 14 118 12 [3,1,11,0,6,10,8,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step80422 : Forces 14 118 12 [3,1,0,11,6,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step80423 : Forces 14 118 12 [3,1,0,0,6,10,8,9,11,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step128493 : Forces 14 118 13 [3,1,0,0,6,10,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128494 : Forces 14 118 13 [3,1,12,0,6,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128495 : Forces 14 118 13 [3,1,0,12,6,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step128496 : Forces 14 118 13 [3,1,0,0,6,10,8,9,12,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad2356816b3913c718830c2),(1,p 0xd96b50b1c318818c2),(1,p 0x1ab58b1c318818c2)] ?_
  decide +kernel

theorem step128497 : Forces 14 118 13 [3,1,0,0,6,10,8,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step80424 : Forces 14 118 12 [3,1,0,0,6,10,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step128493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128494⟩, step128495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128496⟩, True.intro⟩, step128497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80425 : Forces 14 118 12 [3,1,0,0,6,10,8,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step42068 : Forces 14 118 11 [3,1,0,0,6,10,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80421⟩, step80422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80423⟩, step80424⟩, step80425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80426 : Forces 14 118 12 [3,1,0,0,6,0,8,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step158505 : Forces 14 118 14 [3,1,11,0,6,0,8,9,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step158506 : Forces 14 118 14 [3,1,11,13,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158507 : Forces 14 118 14 [3,1,11,0,6,13,8,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step172573 : Forces 14 118 15 [3,1,11,0,6,0,8,9,10,13,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step172574 : Forces 14 118 15 [3,1,11,14,6,0,8,9,10,13,0,5,2] [] Required := by
  refine collision 1 5 7 10 32 ?_
  decide +kernel

theorem step184630 : Forces 14 118 17 [3,1,11,0,6,14,8,9,10,13,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184631 : Forces 14 118 17 [3,1,11,16,6,14,8,9,10,13,0,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step184632 : Forces 14 118 17 [3,1,11,0,6,14,8,9,10,13,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step180264 : Forces 14 118 16 [3,1,11,0,6,14,8,9,10,13,0,5,2] [] Required := by
  refine splitGap ?_ step184630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172575 : Forces 14 118 15 [3,1,11,0,6,14,8,9,10,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180264
  decide +kernel

theorem step172576 : Forces 14 118 15 [3,1,11,0,6,0,8,9,10,13,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step158508 : Forces 14 118 14 [3,1,11,0,6,0,8,9,10,13,0,5,2] [] Required := by
  refine splitGap ?_ step172573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172574⟩, True.intro⟩, step172575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158509 : Forces 14 118 14 [3,1,11,0,6,0,8,9,10,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step128498 : Forces 14 118 13 [3,1,11,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step158505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158506⟩, True.intro⟩, step158507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158508⟩, step158509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80427 : Forces 14 118 12 [3,1,11,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step128498
  decide +kernel

theorem step80428 : Forces 14 118 12 [3,1,0,11,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step80429 : Forces 14 118 12 [3,1,0,0,6,11,8,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step80430 : Forces 14 118 12 [3,1,0,0,6,0,8,9,10,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step128499 : Forces 14 118 13 [3,1,0,0,6,0,8,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128500 : Forces 14 118 13 [3,1,12,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128501 : Forces 14 118 13 [3,1,0,12,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step128502 : Forces 14 118 13 [3,1,0,0,6,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step128503 : Forces 14 118 13 [3,1,0,0,6,0,8,9,10,12,11,5,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step80431 : Forces 14 118 12 [3,1,0,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step128499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128500⟩, step128501⟩, True.intro⟩, step128502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42069 : Forces 14 118 11 [3,1,0,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80427⟩, step80428⟩, True.intro⟩, step80429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80430⟩, step80431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80432 : Forces 14 118 12 [3,1,0,0,6,0,8,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80433 : Forces 14 118 12 [3,1,11,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step80434 : Forces 14 118 12 [3,1,0,11,6,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step80435 : Forces 14 118 12 [3,1,0,0,6,11,8,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step80436 : Forces 14 118 12 [3,1,0,0,6,0,8,9,11,10,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step128504 : Forces 14 118 13 [3,1,0,0,6,0,8,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step128505 : Forces 14 118 13 [3,1,12,0,6,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128506 : Forces 14 118 13 [3,1,0,12,6,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step128507 : Forces 14 118 13 [3,1,0,0,6,12,8,9,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step128508 : Forces 14 118 13 [3,1,0,0,6,0,8,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80437 : Forces 14 118 12 [3,1,0,0,6,0,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step128504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128505⟩, step128506⟩, True.intro⟩, step128507⟩, True.intro⟩, True.intro⟩, step128508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42070 : Forces 14 118 11 [3,1,0,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step80432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80433⟩, step80434⟩, True.intro⟩, step80435⟩, True.intro⟩, True.intro⟩, step80436⟩, True.intro⟩, step80437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42071 : Forces 14 118 11 [3,1,0,0,6,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step22403 : Forces 14 118 10 [3,1,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42066⟩, step42067⟩, True.intro⟩, step42068⟩, True.intro⟩, True.intro⟩, step42069⟩, step42070⟩, step42071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42072 : Forces 14 118 11 [3,1,0,0,6,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42073 : Forces 14 118 11 [3,1,10,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6db2d492a4a0e44831468a41852082902),(2,p 0xb94a508420318c)] ?_
  decide +kernel

theorem step42074 : Forces 14 118 11 [3,1,0,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6db35492e520e4c8314398834518828c2),(527,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step42075 : Forces 14 118 11 [3,1,0,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x6db35492e520e250612828f34618828c2),(715,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step80438 : Forces 14 118 12 [3,1,0,0,6,0,8,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step158510 : Forces 14 118 14 [3,1,11,0,6,0,8,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step158511 : Forces 14 118 14 [3,1,11,13,6,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158512 : Forces 14 118 14 [3,1,11,0,6,13,8,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step172577 : Forces 14 118 15 [3,1,11,0,6,0,8,10,9,13,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step172578 : Forces 14 118 15 [3,1,11,14,6,0,8,10,9,13,0,5,2] [] Required := by
  refine collision 1 5 7 10 32 ?_
  decide +kernel

theorem step172579 : Forces 14 118 15 [3,1,11,0,6,14,8,10,9,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step172580 : Forces 14 118 15 [3,1,11,0,6,0,8,10,9,13,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step158513 : Forces 14 118 14 [3,1,11,0,6,0,8,10,9,13,0,5,2] [] Required := by
  refine splitGap ?_ step172577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172578⟩, True.intro⟩, step172579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158514 : Forces 14 118 14 [3,1,11,0,6,0,8,10,9,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step128509 : Forces 14 118 13 [3,1,11,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step158510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158511⟩, True.intro⟩, step158512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158513⟩, step158514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80439 : Forces 14 118 12 [3,1,11,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step128509
  decide +kernel

theorem step80440 : Forces 14 118 12 [3,1,0,11,6,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x36d9aa48a520528e4c831439882c518828c2),(370,p 0x1b6cb52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step80441 : Forces 14 118 12 [3,1,0,0,6,11,8,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step80442 : Forces 14 118 12 [3,1,0,0,6,0,8,10,9,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step80443 : Forces 14 118 12 [3,1,0,0,6,0,8,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42076 : Forces 14 118 11 [3,1,0,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80439⟩, step80440⟩, True.intro⟩, step80441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80442⟩, step80443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42077 : Forces 14 118 11 [3,1,0,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628f2c518828c2),(477,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step80444 : Forces 14 118 12 [3,1,0,0,6,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step80445 : Forces 14 118 12 [3,1,11,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step80446 : Forces 14 118 12 [3,1,0,11,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step80447 : Forces 14 118 12 [3,1,0,0,6,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step128510 : Forces 14 118 13 [3,1,0,0,6,0,8,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128511 : Forces 14 118 13 [3,1,12,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step128512 : Forces 14 118 13 [3,1,0,12,6,0,8,11,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step128513 : Forces 14 118 13 [3,1,0,0,6,12,8,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step128514 : Forces 14 118 13 [3,1,0,0,6,0,8,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step80448 : Forces 14 118 12 [3,1,0,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step128510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128511⟩, step128512⟩, True.intro⟩, step128513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80449 : Forces 14 118 12 [3,1,0,0,6,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 10001 [(248,p 0x64a41c992628f34618828c2),(249,p 0x5ca41c992628f2c518828c2),(404,p 0x54941c890628d2c518828c2),(31,p 0x54841c78e628b1c318818c2),(310,p 0x4c841c78e628b1c318818c2),(93,p 0x4c841c78c628b1c318818c2),(31,p 0x4c841c68c62891c318818c2),(32,p 0x4210)] ?_
  decide +kernel

theorem step42078 : Forces 14 118 11 [3,1,0,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step80444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80445⟩, step80446⟩, True.intro⟩, step80447⟩, True.intro⟩, step80448⟩, True.intro⟩, step80449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22404 : Forces 14 118 10 [3,1,0,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42073⟩, step42074⟩, True.intro⟩, step42075⟩, True.intro⟩, step42076⟩, True.intro⟩, step42077⟩, step42078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42079 : Forces 14 118 11 [3,1,0,0,6,0,8,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42080 : Forces 14 118 11 [3,1,10,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daa520e44831478a41852082902),(527,p 0x6cd5a8baa520e44831468a41852082902),(1579,p 0x5ad64c8420318c),(526,p 0x318c)] ?_
  decide +kernel

theorem step42081 : Forces 14 118 11 [3,1,0,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8dae520e4c8314398834518828c2),(257,p 0x6cd5a8baa4a0e44831439882c518828c2),(256,p 0x16b588420318c)] ?_
  decide +kernel

theorem step80450 : Forces 14 118 12 [3,1,0,0,6,10,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80451 : Forces 14 118 12 [3,1,11,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad46d7290712830841478c41862082902),(476,p 0x366ad45d5250710830841468a41852082902),(1905,p 0x2d6b264210)] ?_
  decide +kernel

theorem step80452 : Forces 14 118 12 [3,1,0,11,6,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x1b356a36b948389418420a34518828c2),(257,p 0x1b356a2ea928388418420a2c518828c2)] ?_
  decide +kernel

theorem step128515 : Forces 14 118 13 [3,1,0,0,6,10,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128516 : Forces 14 118 13 [3,1,12,0,6,10,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128517 : Forces 14 118 13 [3,1,0,12,6,10,8,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step158515 : Forces 14 118 14 [3,1,0,0,6,10,8,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step180265 : Forces 14 118 16 [3,1,13,0,6,10,8,11,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180266 : Forces 14 118 16 [3,1,13,15,6,10,8,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step180267 : Forces 14 118 16 [3,1,13,0,6,10,8,11,12,9,15,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step172581 : Forces 14 118 15 [3,1,13,0,6,10,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step180265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158516 : Forces 14 118 14 [3,1,13,0,6,10,8,11,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step172581
  decide +kernel

theorem step158517 : Forces 14 118 14 [3,1,0,13,6,10,8,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158518 : Forces 14 118 14 [3,1,0,0,6,10,8,11,12,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step128518 : Forces 14 118 13 [3,1,0,0,6,10,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step158515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158516⟩, step158517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128519 : Forces 14 118 13 [3,1,0,0,6,10,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80453 : Forces 14 118 12 [3,1,0,0,6,10,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128516⟩, step128517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128518⟩, True.intro⟩, step128519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128520 : Forces 14 118 13 [3,1,0,0,6,10,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128521 : Forces 14 118 13 [3,1,12,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128522 : Forces 14 118 13 [3,1,0,12,6,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step128523 : Forces 14 118 13 [3,1,0,0,6,10,8,12,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step128524 : Forces 14 118 13 [3,1,0,0,6,10,8,0,11,9,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2a520e250610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step80454 : Forces 14 118 12 [3,1,0,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step128520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128521⟩, step128522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128523⟩, True.intro⟩, True.intro⟩, step128524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80455 : Forces 14 118 12 [3,1,0,0,6,10,8,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step42082 : Forces 14 118 11 [3,1,0,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step80450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80451⟩, step80452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80453⟩, step80454⟩, True.intro⟩, step80455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80456 : Forces 14 118 12 [3,1,0,0,6,0,8,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80457 : Forces 14 118 12 [3,1,11,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step80458 : Forces 14 118 12 [3,1,0,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c8314398834518828c2),(555,p 0x366ad45ca4a0524e44831439882c518820c2)] ?_
  decide +kernel

theorem step128525 : Forces 14 118 13 [3,1,0,0,6,11,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172582 : Forces 14 118 15 [3,1,12,0,6,11,8,10,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172583 : Forces 14 118 15 [3,1,12,14,6,11,8,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step180268 : Forces 14 118 16 [3,1,12,0,6,11,8,10,14,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180269 : Forces 14 118 16 [3,1,12,15,6,11,8,10,14,9,0,5,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step180270 : Forces 14 118 16 [3,1,12,0,6,11,8,10,14,9,15,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step172584 : Forces 14 118 15 [3,1,12,0,6,11,8,10,14,9,0,5,2] [] Required := by
  refine splitGap ?_ step180268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172585 : Forces 14 118 15 [3,1,12,0,6,11,8,10,0,9,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step158519 : Forces 14 118 14 [3,1,12,0,6,11,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step172582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172584⟩, True.intro⟩, step172585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128526 : Forces 14 118 13 [3,1,12,0,6,11,8,10,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158519
  decide +kernel

theorem step128527 : Forces 14 118 13 [3,1,0,12,6,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step158520 : Forces 14 118 14 [3,1,0,0,6,11,8,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step158521 : Forces 14 118 14 [3,1,13,0,6,11,8,10,12,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step158522 : Forces 14 118 14 [3,1,0,13,6,11,8,10,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158523 : Forces 14 118 14 [3,1,0,0,6,11,8,10,12,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step128528 : Forces 14 118 13 [3,1,0,0,6,11,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step158520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158521⟩, step158522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128529 : Forces 14 118 13 [3,1,0,0,6,11,8,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step80459 : Forces 14 118 12 [3,1,0,0,6,11,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128526⟩, step128527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128528⟩, True.intro⟩, step128529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80460 : Forces 14 118 12 [3,1,0,0,6,0,8,10,11,9,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step80461 : Forces 14 118 12 [3,1,0,0,6,0,8,10,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42083 : Forces 14 118 11 [3,1,0,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step80456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80457⟩, step80458⟩, True.intro⟩, step80459⟩, True.intro⟩, True.intro⟩, step80460⟩, True.intro⟩, step80461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42084 : Forces 14 118 11 [3,1,0,0,6,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step42085 : Forces 14 118 11 [3,1,0,0,6,0,8,0,0,9,10,5,2] [] Required := by
  refine priced 10000 [(588,p 0x1b5ca41c890628f2c518828c2),(196,p 0x1754941c890628d2c518828c2),(981,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22405 : Forces 14 118 10 [3,1,0,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42080⟩, step42081⟩, True.intro⟩, step42082⟩, True.intro⟩, step42083⟩, step42084⟩, True.intro⟩, step42085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42086 : Forces 14 118 11 [3,1,0,0,6,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42087 : Forces 14 118 11 [3,1,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step42088 : Forces 14 118 11 [3,1,0,10,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step42089 : Forces 14 118 11 [3,1,0,0,6,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step80462 : Forces 14 118 12 [3,1,0,0,6,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step80463 : Forces 14 118 12 [3,1,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b5ca4a04a4e44831458a41852082902),(1,p 0xaa64a503c63142108),(1,p 0x2a99294063182108)] ?_
  decide +kernel

theorem step80464 : Forces 14 118 12 [3,1,0,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b6ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80465 : Forces 14 118 12 [3,1,0,0,6,11,8,10,0,0,9,5,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cb4a0524e25261292912c518828c2),(208,p 0x36a92940b1c318818c2),(1875,p 0x2e992940b1c318818c2),(625,p 0x5494a42908)] ?_
  decide +kernel

theorem step128530 : Forces 14 118 13 [3,1,0,0,6,0,8,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128531 : Forces 14 118 13 [3,1,12,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128532 : Forces 14 118 13 [3,1,0,12,6,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step128533 : Forces 14 118 13 [3,1,0,0,6,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step128534 : Forces 14 118 13 [3,1,0,0,6,0,8,10,11,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80466 : Forces 14 118 12 [3,1,0,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step128530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128531⟩, step128532⟩, True.intro⟩, step128533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80467 : Forces 14 118 12 [3,1,0,0,6,0,8,10,0,11,9,5,2] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c990628f2c518828c2),(370,p 0xb94940949c890628d2c518828c2),(555,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step42090 : Forces 14 118 11 [3,1,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step80462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80463⟩, step80464⟩, True.intro⟩, step80465⟩, True.intro⟩, True.intro⟩, step80466⟩, step80467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80468 : Forces 14 118 12 [3,1,0,0,6,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step80469 : Forces 14 118 12 [3,1,11,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(182,p 0x1b35492a4a0e44731478a41852082902),(545,p 0x1b2d49264a0e44731478a41852082902),(182,p 0x1b2d49264a0e44731458a41852082902),(1273,p 0xa52889083863182108),(2727,p 0x14a508420318c)] ?_
  decide +kernel

theorem step80470 : Forces 14 118 12 [3,1,0,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80471 : Forces 14 118 12 [3,1,0,0,6,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492a4a0e250610828f2c518828c2),(834,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step128535 : Forces 14 118 13 [3,1,0,0,6,0,8,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step128536 : Forces 14 118 13 [3,1,12,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128537 : Forces 14 118 13 [3,1,0,12,6,0,8,11,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step128538 : Forces 14 118 13 [3,1,0,0,6,12,8,11,10,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step128539 : Forces 14 118 13 [3,1,0,0,6,0,8,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80472 : Forces 14 118 12 [3,1,0,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128536⟩, step128537⟩, True.intro⟩, step128538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80473 : Forces 14 118 12 [3,1,0,0,6,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step42091 : Forces 14 118 11 [3,1,0,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step80468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80469⟩, step80470⟩, True.intro⟩, step80471⟩, True.intro⟩, step80472⟩, True.intro⟩, step80473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42092 : Forces 14 118 11 [3,1,0,0,6,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 10000 [(588,p 0x1b5ca41c890628f2c518828c2),(196,p 0x1754941c890628d2c518828c2),(981,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22406 : Forces 14 118 10 [3,1,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42087⟩, step42088⟩, True.intro⟩, step42089⟩, True.intro⟩, step42090⟩, step42091⟩, step42092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12126 : Forces 14 118 9 [3,1,0,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22400⟩, step22401⟩, True.intro⟩, step22402⟩, True.intro⟩, step22403⟩, step22404⟩, step22405⟩, step22406⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
