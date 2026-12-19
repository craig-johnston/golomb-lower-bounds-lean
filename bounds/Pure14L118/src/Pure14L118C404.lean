import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31588 : Forces 14 118 11 [1,3,0,6,0,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step31589 : Forces 14 118 11 [1,3,10,6,0,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(215,p 0x6db54a4a04a4e44f18a40a51852882942),(108,p 0x6d754a4a04a4e44f18a40a51852882942),(215,p 0x6d754a4a04a4e3cd14a40a51852882942),(1182,p 0xdaaa92940949c79a2948),(1291,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step58098 : Forces 14 118 12 [1,3,0,6,10,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step58099 : Forces 14 118 12 [1,3,11,6,10,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step99536 : Forces 14 118 13 [1,3,0,6,10,11,9,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step99537 : Forces 14 118 13 [1,3,12,6,10,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step99538 : Forces 14 118 13 [1,3,0,6,10,11,9,8,12,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step140436 : Forces 14 118 14 [1,3,0,6,10,11,9,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140437 : Forces 14 118 14 [1,3,13,6,10,11,9,8,0,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step140438 : Forces 14 118 14 [1,3,0,6,10,11,9,8,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140439 : Forces 14 118 14 [1,3,0,6,10,11,9,8,0,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99539 : Forces 14 118 13 [1,3,0,6,10,11,9,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step140436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140438⟩, True.intro⟩, step140439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99540 : Forces 14 118 13 [1,3,0,6,10,11,9,8,0,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58100 : Forces 14 118 12 [1,3,0,6,10,11,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99538⟩, step99539⟩, step99540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99541 : Forces 14 118 13 [1,3,0,6,10,0,9,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99542 : Forces 14 118 13 [1,3,12,6,10,0,9,8,11,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step99543 : Forces 14 118 13 [1,3,0,6,10,12,9,8,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step140440 : Forces 14 118 14 [1,3,0,6,10,0,9,8,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140441 : Forces 14 118 14 [1,3,13,6,10,0,9,8,11,12,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140442 : Forces 14 118 14 [1,3,0,6,10,13,9,8,11,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step140443 : Forces 14 118 14 [1,3,0,6,10,0,9,8,11,12,13,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99544 : Forces 14 118 13 [1,3,0,6,10,0,9,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step140440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140441⟩, True.intro⟩, True.intro⟩, step140442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99545 : Forces 14 118 13 [1,3,0,6,10,0,9,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58101 : Forces 14 118 12 [1,3,0,6,10,0,9,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step99541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99542⟩, True.intro⟩, True.intro⟩, step99543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99544⟩, step99545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99546 : Forces 14 118 13 [1,3,0,6,10,0,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99547 : Forces 14 118 13 [1,3,12,6,10,0,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step140444 : Forces 14 118 14 [1,3,0,6,10,12,9,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140445 : Forces 14 118 14 [1,3,13,6,10,12,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step140446 : Forces 14 118 14 [1,3,0,6,10,12,9,8,13,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140447 : Forces 14 118 14 [1,3,0,6,10,12,9,8,0,11,13,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step99548 : Forces 14 118 13 [1,3,0,6,10,12,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step140444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140446⟩, True.intro⟩, step140447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140448 : Forces 14 118 14 [1,3,0,6,10,0,9,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140449 : Forces 14 118 14 [1,3,13,6,10,0,9,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140450 : Forces 14 118 14 [1,3,0,6,10,13,9,8,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step140451 : Forces 14 118 14 [1,3,0,6,10,0,9,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step99549 : Forces 14 118 13 [1,3,0,6,10,0,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step140448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140449⟩, True.intro⟩, True.intro⟩, step140450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99550 : Forces 14 118 13 [1,3,0,6,10,0,9,8,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58102 : Forces 14 118 12 [1,3,0,6,10,0,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99547⟩, True.intro⟩, True.intro⟩, step99548⟩, True.intro⟩, True.intro⟩, step99549⟩, True.intro⟩, step99550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58103 : Forces 14 118 12 [1,3,0,6,10,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31590 : Forces 14 118 11 [1,3,0,6,10,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58099⟩, True.intro⟩, True.intro⟩, step58100⟩, True.intro⟩, True.intro⟩, step58101⟩, step58102⟩, step58103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58104 : Forces 14 118 12 [1,3,0,6,0,10,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step58105 : Forces 14 118 12 [1,3,11,6,0,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step58106 : Forces 14 118 12 [1,3,0,6,11,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step58107 : Forces 14 118 12 [1,3,0,6,0,10,9,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step99551 : Forces 14 118 13 [1,3,0,6,0,10,9,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99552 : Forces 14 118 13 [1,3,12,6,0,10,9,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a2a5250292712931118a40a51852882942),(937,p 0x1b356a2a525025271e3148),(625,p 0x1b2d6a2a525025271e2948)] ?_
  decide +kernel

theorem step140452 : Forces 14 118 14 [1,3,0,6,12,10,9,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140453 : Forces 14 118 14 [1,3,13,6,12,10,9,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step165237 : Forces 14 118 15 [1,3,0,6,12,10,9,8,13,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165238 : Forces 14 118 15 [1,3,14,6,12,10,9,8,13,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 24 ?_
  decide +kernel

theorem step165239 : Forces 14 118 15 [1,3,0,6,12,10,9,8,13,11,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step140454 : Forces 14 118 14 [1,3,0,6,12,10,9,8,13,11,0,5,2] [] Required := by
  refine splitGap ?_ step165237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140455 : Forces 14 118 14 [1,3,0,6,12,10,9,8,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step99553 : Forces 14 118 13 [1,3,0,6,12,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step140452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140454⟩, True.intro⟩, step140455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140456 : Forces 14 118 14 [1,3,0,6,0,10,9,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140457 : Forces 14 118 14 [1,3,13,6,0,10,9,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140458 : Forces 14 118 14 [1,3,0,6,13,10,9,8,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step140459 : Forces 14 118 14 [1,3,0,6,0,10,9,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step99554 : Forces 14 118 13 [1,3,0,6,0,10,9,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step140456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140457⟩, True.intro⟩, step140458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99555 : Forces 14 118 13 [1,3,0,6,0,10,9,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58108 : Forces 14 118 12 [1,3,0,6,0,10,9,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99552⟩, True.intro⟩, step99553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99554⟩, True.intro⟩, step99555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99556 : Forces 14 118 13 [1,3,0,6,0,10,9,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99557 : Forces 14 118 13 [1,3,12,6,0,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99558 : Forces 14 118 13 [1,3,0,6,12,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140460 : Forces 14 118 14 [1,3,0,6,0,10,9,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140461 : Forces 14 118 14 [1,3,13,6,0,10,9,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140462 : Forces 14 118 14 [1,3,0,6,13,10,9,8,12,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step140463 : Forces 14 118 14 [1,3,0,6,0,10,9,8,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step99559 : Forces 14 118 13 [1,3,0,6,0,10,9,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step140460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140461⟩, True.intro⟩, step140462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140464 : Forces 14 118 14 [1,3,0,6,0,10,9,8,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step140465 : Forces 14 118 14 [1,3,13,6,0,10,9,8,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140466 : Forces 14 118 14 [1,3,0,6,13,10,9,8,0,12,11,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step140467 : Forces 14 118 14 [1,3,0,6,0,10,9,8,13,12,11,5,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step99560 : Forces 14 118 13 [1,3,0,6,0,10,9,8,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step140464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140465⟩, True.intro⟩, step140466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58109 : Forces 14 118 12 [1,3,0,6,0,10,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step99556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99557⟩, True.intro⟩, step99558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99559⟩, step99560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31591 : Forces 14 118 11 [1,3,0,6,0,10,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58105⟩, True.intro⟩, step58106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58107⟩, step58108⟩, step58109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58110 : Forces 14 118 12 [1,3,0,6,0,0,9,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step58111 : Forces 14 118 12 [1,3,11,6,0,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step58112 : Forces 14 118 12 [1,3,0,6,11,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step99561 : Forces 14 118 13 [1,3,0,6,0,11,9,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99562 : Forces 14 118 13 [1,3,12,6,0,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99563 : Forces 14 118 13 [1,3,0,6,12,11,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140468 : Forces 14 118 14 [1,3,0,6,0,11,9,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140469 : Forces 14 118 14 [1,3,13,6,0,11,9,8,10,12,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step140470 : Forces 14 118 14 [1,3,0,6,13,11,9,8,10,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step140471 : Forces 14 118 14 [1,3,0,6,0,11,9,8,10,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99564 : Forces 14 118 13 [1,3,0,6,0,11,9,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step140468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140469⟩, True.intro⟩, step140470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99565 : Forces 14 118 13 [1,3,0,6,0,11,9,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58113 : Forces 14 118 12 [1,3,0,6,0,11,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step99561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99562⟩, True.intro⟩, step99563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99564⟩, step99565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99566 : Forces 14 118 13 [1,3,0,6,0,0,9,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99567 : Forces 14 118 13 [1,3,12,6,0,0,9,8,10,11,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step99568 : Forces 14 118 13 [1,3,0,6,12,0,9,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step99569 : Forces 14 118 13 [1,3,0,6,0,12,9,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99570 : Forces 14 118 13 [1,3,0,6,0,0,9,8,10,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58114 : Forces 14 118 12 [1,3,0,6,0,0,9,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step99566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99567⟩, True.intro⟩, step99568⟩, step99569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58115 : Forces 14 118 12 [1,3,0,6,0,0,9,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31592 : Forces 14 118 11 [1,3,0,6,0,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58111⟩, True.intro⟩, step58112⟩, step58113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58114⟩, step58115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58116 : Forces 14 118 12 [1,3,0,6,0,0,9,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58117 : Forces 14 118 12 [1,3,11,6,0,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step58118 : Forces 14 118 12 [1,3,0,6,11,0,9,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step99571 : Forces 14 118 13 [1,3,0,6,0,11,9,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99572 : Forces 14 118 13 [1,3,12,6,0,11,9,8,0,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938f18a40a51852882942),(1,p 0x366ad454a4a04a4e3462902946)] ?_
  decide +kernel

theorem step140472 : Forces 14 118 14 [1,3,0,6,12,11,9,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140473 : Forces 14 118 14 [1,3,13,6,12,11,9,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step140474 : Forces 14 118 14 [1,3,0,6,12,11,9,8,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step140475 : Forces 14 118 14 [1,3,0,6,12,11,9,8,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99573 : Forces 14 118 13 [1,3,0,6,12,11,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step140472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140474⟩, True.intro⟩, step140475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99574 : Forces 14 118 13 [1,3,0,6,0,11,9,8,12,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99575 : Forces 14 118 13 [1,3,0,6,0,11,9,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58119 : Forces 14 118 12 [1,3,0,6,0,11,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step99571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99572⟩, True.intro⟩, step99573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99574⟩, True.intro⟩, step99575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99576 : Forces 14 118 13 [1,3,0,6,0,0,9,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99577 : Forces 14 118 13 [1,3,12,6,0,0,9,8,11,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step140476 : Forces 14 118 14 [1,3,0,6,12,0,9,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140477 : Forces 14 118 14 [1,3,13,6,12,0,9,8,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step165240 : Forces 14 118 15 [1,3,0,6,12,13,9,8,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165241 : Forces 14 118 15 [1,3,14,6,12,13,9,8,11,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step165242 : Forces 14 118 15 [1,3,0,6,12,13,9,8,11,10,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step140478 : Forces 14 118 14 [1,3,0,6,12,13,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step165240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140479 : Forces 14 118 14 [1,3,0,6,12,0,9,8,11,10,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step99578 : Forces 14 118 13 [1,3,0,6,12,0,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step140476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140477⟩, True.intro⟩, True.intro⟩, step140478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99579 : Forces 14 118 13 [1,3,0,6,0,12,9,8,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99580 : Forces 14 118 13 [1,3,0,6,0,0,9,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58120 : Forces 14 118 12 [1,3,0,6,0,0,9,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step99576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99577⟩, True.intro⟩, step99578⟩, step99579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99581 : Forces 14 118 13 [1,3,0,6,0,0,9,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step99582 : Forces 14 118 13 [1,3,12,6,0,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99583 : Forces 14 118 13 [1,3,0,6,12,0,9,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step99584 : Forces 14 118 13 [1,3,0,6,0,12,9,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step99585 : Forces 14 118 13 [1,3,0,6,0,0,9,8,12,10,11,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step58121 : Forces 14 118 12 [1,3,0,6,0,0,9,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step99581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99582⟩, True.intro⟩, step99583⟩, step99584⟩, True.intro⟩, True.intro⟩, step99585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31593 : Forces 14 118 11 [1,3,0,6,0,0,9,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58117⟩, True.intro⟩, step58118⟩, step58119⟩, True.intro⟩, True.intro⟩, step58120⟩, True.intro⟩, step58121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31594 : Forces 14 118 11 [1,3,0,6,0,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17284 : Forces 14 118 10 [1,3,0,6,0,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31589⟩, True.intro⟩, step31590⟩, step31591⟩, True.intro⟩, True.intro⟩, step31592⟩, step31593⟩, step31594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31595 : Forces 14 118 11 [1,3,0,6,0,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step31596 : Forces 14 118 11 [1,3,10,6,0,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6db294914a41344d18a40a51852882942),(1,p 0xdaa52922948267962948)] ?_
  decide +kernel

theorem step58122 : Forces 14 118 12 [1,3,0,6,10,0,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step58123 : Forces 14 118 12 [1,3,11,6,10,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step99586 : Forces 14 118 13 [1,3,0,6,10,11,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step99587 : Forces 14 118 13 [1,3,12,6,10,11,0,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step140480 : Forces 14 118 14 [1,3,0,6,10,11,12,8,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step140481 : Forces 14 118 14 [1,3,13,6,10,11,12,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step140482 : Forces 14 118 14 [1,3,0,6,10,11,12,8,9,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step140483 : Forces 14 118 14 [1,3,0,6,10,11,12,8,9,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99588 : Forces 14 118 13 [1,3,0,6,10,11,12,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step140480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140482⟩, step140483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99589 : Forces 14 118 13 [1,3,0,6,10,11,0,8,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99590 : Forces 14 118 13 [1,3,0,6,10,11,0,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58124 : Forces 14 118 12 [1,3,0,6,10,11,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99588⟩, True.intro⟩, True.intro⟩, step99589⟩, step99590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99591 : Forces 14 118 13 [1,3,0,6,10,0,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99592 : Forces 14 118 13 [1,3,12,6,10,0,11,8,9,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step99593 : Forces 14 118 13 [1,3,0,6,10,12,11,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step140484 : Forces 14 118 14 [1,3,0,6,10,0,11,8,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140485 : Forces 14 118 14 [1,3,13,6,10,0,11,8,9,12,0,5,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step140486 : Forces 14 118 14 [1,3,0,6,10,13,11,8,9,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step140487 : Forces 14 118 14 [1,3,0,6,10,0,11,8,9,12,13,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99594 : Forces 14 118 13 [1,3,0,6,10,0,11,8,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step140484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140485⟩, True.intro⟩, True.intro⟩, step140486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99595 : Forces 14 118 13 [1,3,0,6,10,0,11,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58125 : Forces 14 118 12 [1,3,0,6,10,0,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99592⟩, True.intro⟩, True.intro⟩, step99593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99594⟩, step99595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58126 : Forces 14 118 12 [1,3,0,6,10,0,0,8,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58127 : Forces 14 118 12 [1,3,0,6,10,0,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31597 : Forces 14 118 11 [1,3,0,6,10,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58123⟩, True.intro⟩, True.intro⟩, step58124⟩, step58125⟩, True.intro⟩, True.intro⟩, step58126⟩, step58127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58128 : Forces 14 118 12 [1,3,0,6,0,10,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step58129 : Forces 14 118 12 [1,3,11,6,0,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step58130 : Forces 14 118 12 [1,3,0,6,11,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step99596 : Forces 14 118 13 [1,3,0,6,0,10,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99597 : Forces 14 118 13 [1,3,12,6,0,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step99598 : Forces 14 118 13 [1,3,0,6,12,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step99599 : Forces 14 118 13 [1,3,0,6,0,10,11,8,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99600 : Forces 14 118 13 [1,3,0,6,0,10,11,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58131 : Forces 14 118 12 [1,3,0,6,0,10,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99597⟩, True.intro⟩, step99598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99599⟩, step99600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99601 : Forces 14 118 13 [1,3,0,6,0,10,0,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99602 : Forces 14 118 13 [1,3,12,6,0,10,0,8,9,11,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5131ce61a3148)] ?_
  decide +kernel

theorem step99603 : Forces 14 118 13 [1,3,0,6,12,10,0,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step99604 : Forces 14 118 13 [1,3,0,6,0,10,12,8,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step99605 : Forces 14 118 13 [1,3,0,6,0,10,0,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58132 : Forces 14 118 12 [1,3,0,6,0,10,0,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step99601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99602⟩, True.intro⟩, step99603⟩, True.intro⟩, step99604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99606 : Forces 14 118 13 [1,3,0,6,0,10,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99607 : Forces 14 118 13 [1,3,12,6,0,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99608 : Forces 14 118 13 [1,3,0,6,12,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140488 : Forces 14 118 14 [1,3,0,6,0,10,12,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140489 : Forces 14 118 14 [1,3,13,6,0,10,12,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140490 : Forces 14 118 14 [1,3,0,6,13,10,12,8,9,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step140491 : Forces 14 118 14 [1,3,0,6,0,10,12,8,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step99609 : Forces 14 118 13 [1,3,0,6,0,10,12,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step140488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140489⟩, True.intro⟩, step140490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99610 : Forces 14 118 13 [1,3,0,6,0,10,0,8,9,12,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58133 : Forces 14 118 12 [1,3,0,6,0,10,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step99606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99607⟩, True.intro⟩, step99608⟩, True.intro⟩, step99609⟩, True.intro⟩, True.intro⟩, step99610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31598 : Forces 14 118 11 [1,3,0,6,0,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58129⟩, True.intro⟩, step58130⟩, True.intro⟩, step58131⟩, True.intro⟩, True.intro⟩, step58132⟩, step58133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58134 : Forces 14 118 12 [1,3,0,6,0,0,10,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step58135 : Forces 14 118 12 [1,3,11,6,0,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step58136 : Forces 14 118 12 [1,3,0,6,11,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step99611 : Forces 14 118 13 [1,3,0,6,0,11,10,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99612 : Forces 14 118 13 [1,3,12,6,0,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99613 : Forces 14 118 13 [1,3,0,6,12,11,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step99614 : Forces 14 118 13 [1,3,0,6,0,11,10,8,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99615 : Forces 14 118 13 [1,3,0,6,0,11,10,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58137 : Forces 14 118 12 [1,3,0,6,0,11,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99612⟩, True.intro⟩, step99613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99614⟩, step99615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99616 : Forces 14 118 13 [1,3,0,6,0,0,10,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99617 : Forces 14 118 13 [1,3,12,6,0,0,10,8,9,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99618 : Forces 14 118 13 [1,3,0,6,12,0,10,8,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140492 : Forces 14 118 14 [1,3,0,6,0,12,10,8,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140493 : Forces 14 118 14 [1,3,13,6,0,12,10,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step165243 : Forces 14 118 15 [1,3,0,6,13,12,10,8,9,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165244 : Forces 14 118 15 [1,3,14,6,13,12,10,8,9,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step165245 : Forces 14 118 15 [1,3,0,6,13,12,10,8,9,11,14,5,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step140494 : Forces 14 118 14 [1,3,0,6,13,12,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step165243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140495 : Forces 14 118 14 [1,3,0,6,0,12,10,8,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step99619 : Forces 14 118 13 [1,3,0,6,0,12,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step140492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140493⟩, True.intro⟩, step140494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99620 : Forces 14 118 13 [1,3,0,6,0,0,10,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58138 : Forces 14 118 12 [1,3,0,6,0,0,10,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step99616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99617⟩, True.intro⟩, step99618⟩, step99619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58139 : Forces 14 118 12 [1,3,0,6,0,0,10,8,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31599 : Forces 14 118 11 [1,3,0,6,0,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58135⟩, True.intro⟩, step58136⟩, step58137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58138⟩, step58139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58140 : Forces 14 118 12 [1,3,0,6,0,0,0,8,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step58141 : Forces 14 118 12 [1,3,11,6,0,0,0,8,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step58142 : Forces 14 118 12 [1,3,0,6,11,0,0,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step99621 : Forces 14 118 13 [1,3,0,6,0,11,0,8,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99622 : Forces 14 118 13 [1,3,12,6,0,11,0,8,9,10,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5131ce61a3148)] ?_
  decide +kernel

theorem step99623 : Forces 14 118 13 [1,3,0,6,12,11,0,8,9,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step140496 : Forces 14 118 14 [1,3,0,6,0,11,12,8,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140497 : Forces 14 118 14 [1,3,13,6,0,11,12,8,9,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step140498 : Forces 14 118 14 [1,3,0,6,13,11,12,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step140499 : Forces 14 118 14 [1,3,0,6,0,11,12,8,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99624 : Forces 14 118 13 [1,3,0,6,0,11,12,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step140496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140497⟩, True.intro⟩, step140498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99625 : Forces 14 118 13 [1,3,0,6,0,11,0,8,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58143 : Forces 14 118 12 [1,3,0,6,0,11,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step99621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99622⟩, True.intro⟩, step99623⟩, True.intro⟩, step99624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58144 : Forces 14 118 12 [1,3,0,6,0,0,11,8,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58145 : Forces 14 118 12 [1,3,0,6,0,0,0,8,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step31600 : Forces 14 118 11 [1,3,0,6,0,0,0,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step58140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58141⟩, True.intro⟩, step58142⟩, step58143⟩, step58144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31601 : Forces 14 118 11 [1,3,0,6,0,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17285 : Forces 14 118 10 [1,3,0,6,0,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31596⟩, True.intro⟩, step31597⟩, step31598⟩, step31599⟩, True.intro⟩, True.intro⟩, step31600⟩, step31601⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
