import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29455 : Forces 14 118 11 [1,3,0,7,0,0,9,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step29456 : Forces 14 118 11 [1,3,10,7,0,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step54226 : Forces 14 118 12 [1,3,0,7,10,0,9,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step54227 : Forces 14 118 12 [1,3,11,7,10,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step54228 : Forces 14 118 12 [1,3,0,7,10,11,9,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xdb6d96940a49c4a4c34518828c2),(527,p 0xdb6b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step94053 : Forces 14 118 13 [1,3,0,7,10,0,9,5,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step94054 : Forces 14 118 13 [1,3,12,7,10,0,9,5,11,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step94055 : Forces 14 118 13 [1,3,0,7,10,12,9,5,11,0,0,6,2] [] Required := by
  refine priced 9999 [(222,p 0x36d9aa48c5205a8e2c518828c2),(889,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step94056 : Forces 14 118 13 [1,3,0,7,10,0,9,5,11,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step136648 : Forces 14 118 14 [1,3,0,7,10,0,9,5,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136649 : Forces 14 118 14 [1,3,13,7,10,0,9,5,11,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step174617 : Forces 14 118 16 [1,3,0,7,10,13,9,5,11,0,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174618 : Forces 14 118 16 [1,3,15,7,10,13,9,5,11,0,12,6,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step174619 : Forces 14 118 16 [1,3,0,7,10,13,9,5,11,15,12,6,2] [] Required := by
  refine collision 5 8 9 11 27 ?_
  decide +kernel

theorem step163090 : Forces 14 118 15 [1,3,0,7,10,13,9,5,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step174617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136650 : Forces 14 118 14 [1,3,0,7,10,13,9,5,11,0,12,6,2] [] Required := by
  refine advance 6 8 ?_ step163090
  decide +kernel

theorem step136651 : Forces 14 118 14 [1,3,0,7,10,0,9,5,11,13,12,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step94057 : Forces 14 118 13 [1,3,0,7,10,0,9,5,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step136648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136649⟩, True.intro⟩, True.intro⟩, step136650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54229 : Forces 14 118 12 [1,3,0,7,10,0,9,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step94053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94054⟩, True.intro⟩, True.intro⟩, step94055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94056⟩, step94057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94058 : Forces 14 118 13 [1,3,0,7,10,0,9,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94059 : Forces 14 118 13 [1,3,12,7,10,0,9,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step94060 : Forces 14 118 13 [1,3,0,7,10,12,9,5,0,11,0,6,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step94061 : Forces 14 118 13 [1,3,0,7,10,0,9,5,12,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step136652 : Forces 14 118 14 [1,3,0,7,10,0,9,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136653 : Forces 14 118 14 [1,3,13,7,10,0,9,5,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136654 : Forces 14 118 14 [1,3,0,7,10,13,9,5,0,11,12,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step136655 : Forces 14 118 14 [1,3,0,7,10,0,9,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94062 : Forces 14 118 13 [1,3,0,7,10,0,9,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136653⟩, True.intro⟩, True.intro⟩, step136654⟩, True.intro⟩, True.intro⟩, step136655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54230 : Forces 14 118 12 [1,3,0,7,10,0,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94059⟩, True.intro⟩, True.intro⟩, step94060⟩, True.intro⟩, True.intro⟩, step94061⟩, True.intro⟩, step94062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54231 : Forces 14 118 12 [1,3,0,7,10,0,9,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29457 : Forces 14 118 11 [1,3,0,7,10,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54227⟩, True.intro⟩, True.intro⟩, step54228⟩, True.intro⟩, True.intro⟩, step54229⟩, step54230⟩, step54231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54232 : Forces 14 118 12 [1,3,0,7,0,10,9,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step54233 : Forces 14 118 12 [1,3,11,7,0,10,9,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step54234 : Forces 14 118 12 [1,3,0,7,11,10,9,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xdb6c96940a49c4a4c2c518828c2),(555,p 0xdb6b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step94063 : Forces 14 118 13 [1,3,0,7,0,10,9,5,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step94064 : Forces 14 118 13 [1,3,12,7,0,10,9,5,11,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step94065 : Forces 14 118 13 [1,3,0,7,12,10,9,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step94066 : Forces 14 118 13 [1,3,0,7,0,10,9,5,11,12,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step136656 : Forces 14 118 14 [1,3,0,7,0,10,9,5,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136657 : Forces 14 118 14 [1,3,13,7,0,10,9,5,11,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136658 : Forces 14 118 14 [1,3,0,7,13,10,9,5,11,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step136659 : Forces 14 118 14 [1,3,0,7,0,10,9,5,11,13,12,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step94067 : Forces 14 118 13 [1,3,0,7,0,10,9,5,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step136656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136657⟩, True.intro⟩, step136658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54235 : Forces 14 118 12 [1,3,0,7,0,10,9,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step94063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94064⟩, True.intro⟩, step94065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94066⟩, step94067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94068 : Forces 14 118 13 [1,3,0,7,0,10,9,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94069 : Forces 14 118 13 [1,3,12,7,0,10,9,5,0,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step94070 : Forces 14 118 13 [1,3,0,7,12,10,9,5,0,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step136660 : Forces 14 118 14 [1,3,0,7,0,10,9,5,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step136661 : Forces 14 118 14 [1,3,13,7,0,10,9,5,12,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step136662 : Forces 14 118 14 [1,3,0,7,13,10,9,5,12,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step136663 : Forces 14 118 14 [1,3,0,7,0,10,9,5,12,11,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step94071 : Forces 14 118 13 [1,3,0,7,0,10,9,5,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step136660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136661⟩, True.intro⟩, step136662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136664 : Forces 14 118 14 [1,3,0,7,0,10,9,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136665 : Forces 14 118 14 [1,3,13,7,0,10,9,5,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136666 : Forces 14 118 14 [1,3,0,7,13,10,9,5,0,11,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step136667 : Forces 14 118 14 [1,3,0,7,0,10,9,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94072 : Forces 14 118 13 [1,3,0,7,0,10,9,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136665⟩, True.intro⟩, step136666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54236 : Forces 14 118 12 [1,3,0,7,0,10,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94069⟩, True.intro⟩, step94070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94071⟩, True.intro⟩, step94072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54237 : Forces 14 118 12 [1,3,0,7,0,10,9,5,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step29458 : Forces 14 118 11 [1,3,0,7,0,10,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54233⟩, True.intro⟩, step54234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54235⟩, step54236⟩, step54237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54238 : Forces 14 118 12 [1,3,0,7,0,0,9,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step54239 : Forces 14 118 12 [1,3,11,7,0,0,9,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step94073 : Forces 14 118 13 [1,3,0,7,11,0,9,5,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step94074 : Forces 14 118 13 [1,3,12,7,11,0,9,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94075 : Forces 14 118 13 [1,3,0,7,11,12,9,5,10,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step94076 : Forces 14 118 13 [1,3,0,7,11,0,9,5,10,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step94077 : Forces 14 118 13 [1,3,0,7,11,0,9,5,10,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54240 : Forces 14 118 12 [1,3,0,7,11,0,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step94073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94074⟩, True.intro⟩, True.intro⟩, step94075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94076⟩, step94077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94078 : Forces 14 118 13 [1,3,0,7,0,11,9,5,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step94079 : Forces 14 118 13 [1,3,12,7,0,11,9,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step136668 : Forces 14 118 14 [1,3,0,7,12,11,9,5,10,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step136669 : Forces 14 118 14 [1,3,13,7,12,11,9,5,10,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step136670 : Forces 14 118 14 [1,3,0,7,12,11,9,5,10,13,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step136671 : Forces 14 118 14 [1,3,0,7,12,11,9,5,10,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94080 : Forces 14 118 13 [1,3,0,7,12,11,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step136668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136670⟩, step136671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94081 : Forces 14 118 13 [1,3,0,7,0,11,9,5,10,12,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94082 : Forces 14 118 13 [1,3,0,7,0,11,9,5,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54241 : Forces 14 118 12 [1,3,0,7,0,11,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step94078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94079⟩, True.intro⟩, step94080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94081⟩, step94082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54242 : Forces 14 118 12 [1,3,0,7,0,0,9,5,10,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step94083 : Forces 14 118 13 [1,3,0,7,0,0,9,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step94084 : Forces 14 118 13 [1,3,12,7,0,0,9,5,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94085 : Forces 14 118 13 [1,3,0,7,12,0,9,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step136672 : Forces 14 118 14 [1,3,0,7,0,12,9,5,10,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136673 : Forces 14 118 14 [1,3,13,7,0,12,9,5,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step181314 : Forces 14 118 17 [1,3,0,7,13,12,9,5,10,0,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181315 : Forces 14 118 17 [1,3,16,7,13,12,9,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step181316 : Forces 14 118 17 [1,3,0,7,13,12,9,5,10,16,11,6,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step174620 : Forces 14 118 16 [1,3,0,7,13,12,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step181314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163091 : Forces 14 118 15 [1,3,0,7,13,12,9,5,10,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step174620
  decide +kernel

theorem step136674 : Forces 14 118 14 [1,3,0,7,13,12,9,5,10,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step163091
  decide +kernel

theorem step136675 : Forces 14 118 14 [1,3,0,7,0,12,9,5,10,13,11,6,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step94086 : Forces 14 118 13 [1,3,0,7,0,12,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step136672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136673⟩, True.intro⟩, step136674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94087 : Forces 14 118 13 [1,3,0,7,0,0,9,5,10,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step54243 : Forces 14 118 12 [1,3,0,7,0,0,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step94083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94084⟩, True.intro⟩, step94085⟩, step94086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29459 : Forces 14 118 11 [1,3,0,7,0,0,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54239⟩, True.intro⟩, step54240⟩, step54241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54242⟩, step54243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54244 : Forces 14 118 12 [1,3,0,7,0,0,9,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54245 : Forces 14 118 12 [1,3,11,7,0,0,9,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step94088 : Forces 14 118 13 [1,3,0,7,11,0,9,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94089 : Forces 14 118 13 [1,3,12,7,11,0,9,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step136676 : Forces 14 118 14 [1,3,0,7,11,12,9,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136677 : Forces 14 118 14 [1,3,13,7,11,12,9,5,0,10,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step136678 : Forces 14 118 14 [1,3,0,7,11,12,9,5,13,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step136679 : Forces 14 118 14 [1,3,0,7,11,12,9,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94090 : Forces 14 118 13 [1,3,0,7,11,12,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136678⟩, True.intro⟩, step136679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94091 : Forces 14 118 13 [1,3,0,7,11,0,9,5,12,10,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step94092 : Forces 14 118 13 [1,3,0,7,11,0,9,5,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54246 : Forces 14 118 12 [1,3,0,7,11,0,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94089⟩, True.intro⟩, True.intro⟩, step94090⟩, True.intro⟩, True.intro⟩, step94091⟩, True.intro⟩, step94092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94093 : Forces 14 118 13 [1,3,0,7,0,11,9,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94094 : Forces 14 118 13 [1,3,12,7,0,11,9,5,0,10,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x1b356a2e525029271293111ca40a51852882942),(588,p 0x1b356a2a525025271e3148),(589,p 0x1b2d6a2a4a502527162948)] ?_
  decide +kernel

theorem step136680 : Forces 14 118 14 [1,3,0,7,12,11,9,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136681 : Forces 14 118 14 [1,3,13,7,12,11,9,5,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step136682 : Forces 14 118 14 [1,3,0,7,12,11,9,5,13,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step136683 : Forces 14 118 14 [1,3,0,7,12,11,9,5,0,10,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94095 : Forces 14 118 13 [1,3,0,7,12,11,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136682⟩, True.intro⟩, step136683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136684 : Forces 14 118 14 [1,3,0,7,0,11,9,5,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step136685 : Forces 14 118 14 [1,3,13,7,0,11,9,5,12,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step136686 : Forces 14 118 14 [1,3,0,7,13,11,9,5,12,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step136687 : Forces 14 118 14 [1,3,0,7,0,11,9,5,12,10,13,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step94096 : Forces 14 118 13 [1,3,0,7,0,11,9,5,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step136684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136685⟩, True.intro⟩, step136686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94097 : Forces 14 118 13 [1,3,0,7,0,11,9,5,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54247 : Forces 14 118 12 [1,3,0,7,0,11,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94094⟩, True.intro⟩, step94095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94096⟩, True.intro⟩, step94097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94098 : Forces 14 118 13 [1,3,0,7,0,0,9,5,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step94099 : Forces 14 118 13 [1,3,12,7,0,0,9,5,11,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step94100 : Forces 14 118 13 [1,3,0,7,12,0,9,5,11,10,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step94101 : Forces 14 118 13 [1,3,0,7,0,12,9,5,11,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step94102 : Forces 14 118 13 [1,3,0,7,0,0,9,5,11,10,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step54248 : Forces 14 118 12 [1,3,0,7,0,0,9,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step94098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94099⟩, True.intro⟩, step94100⟩, step94101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94103 : Forces 14 118 13 [1,3,0,7,0,0,9,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step94104 : Forces 14 118 13 [1,3,12,7,0,0,9,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94105 : Forces 14 118 13 [1,3,0,7,12,0,9,5,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94106 : Forces 14 118 13 [1,3,0,7,0,12,9,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step94107 : Forces 14 118 13 [1,3,0,7,0,0,9,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54249 : Forces 14 118 12 [1,3,0,7,0,0,9,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step94103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94104⟩, True.intro⟩, step94105⟩, step94106⟩, True.intro⟩, True.intro⟩, step94107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29460 : Forces 14 118 11 [1,3,0,7,0,0,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54245⟩, True.intro⟩, step54246⟩, step54247⟩, True.intro⟩, True.intro⟩, step54248⟩, True.intro⟩, step54249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54250 : Forces 14 118 12 [1,3,0,7,0,0,9,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54251 : Forces 14 118 12 [1,3,11,7,0,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step54252 : Forces 14 118 12 [1,3,0,7,11,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step94108 : Forces 14 118 13 [1,3,0,7,0,11,9,5,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94109 : Forces 14 118 13 [1,3,12,7,0,11,9,5,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136688 : Forces 14 118 14 [1,3,0,7,12,11,9,5,0,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step136689 : Forces 14 118 14 [1,3,13,7,12,11,9,5,0,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136690 : Forces 14 118 14 [1,3,0,7,12,11,9,5,13,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step136691 : Forces 14 118 14 [1,3,0,7,12,11,9,5,0,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step94110 : Forces 14 118 13 [1,3,0,7,12,11,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step136688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136690⟩, step136691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136692 : Forces 14 118 14 [1,3,0,7,0,11,9,5,12,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136693 : Forces 14 118 14 [1,3,13,7,0,11,9,5,12,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136694 : Forces 14 118 14 [1,3,0,7,13,11,9,5,12,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step136695 : Forces 14 118 14 [1,3,0,7,0,11,9,5,12,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step94111 : Forces 14 118 13 [1,3,0,7,0,11,9,5,12,0,10,6,2] [] Required := by
  refine splitGap ?_ step136692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136693⟩, True.intro⟩, step136694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136696 : Forces 14 118 14 [1,3,0,7,0,11,9,5,0,12,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136697 : Forces 14 118 14 [1,3,13,7,0,11,9,5,0,12,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136698 : Forces 14 118 14 [1,3,0,7,13,11,9,5,0,12,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step136699 : Forces 14 118 14 [1,3,0,7,0,11,9,5,13,12,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step94112 : Forces 14 118 13 [1,3,0,7,0,11,9,5,0,12,10,6,2] [] Required := by
  refine splitGap ?_ step136696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136697⟩, True.intro⟩, step136698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54253 : Forces 14 118 12 [1,3,0,7,0,11,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step94108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94109⟩, True.intro⟩, step94110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94111⟩, step94112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54254 : Forces 14 118 12 [1,3,0,7,0,0,9,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step94113 : Forces 14 118 13 [1,3,0,7,0,0,9,5,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step94114 : Forces 14 118 13 [1,3,12,7,0,0,9,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136700 : Forces 14 118 14 [1,3,0,7,12,0,9,5,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136701 : Forces 14 118 14 [1,3,13,7,12,0,9,5,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136702 : Forces 14 118 14 [1,3,0,7,12,13,9,5,0,11,10,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step136703 : Forces 14 118 14 [1,3,0,7,12,0,9,5,13,11,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step94115 : Forces 14 118 13 [1,3,0,7,12,0,9,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step136700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136701⟩, True.intro⟩, True.intro⟩, step136702⟩, True.intro⟩, True.intro⟩, step136703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94116 : Forces 14 118 13 [1,3,0,7,0,12,9,5,0,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step94117 : Forces 14 118 13 [1,3,0,7,0,0,9,5,12,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step54255 : Forces 14 118 12 [1,3,0,7,0,0,9,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step94113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94114⟩, True.intro⟩, step94115⟩, step94116⟩, True.intro⟩, True.intro⟩, step94117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29461 : Forces 14 118 11 [1,3,0,7,0,0,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step54250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54251⟩, True.intro⟩, step54252⟩, step54253⟩, True.intro⟩, True.intro⟩, step54254⟩, step54255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15898 : Forces 14 118 10 [1,3,0,7,0,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29456⟩, True.intro⟩, step29457⟩, step29458⟩, True.intro⟩, True.intro⟩, step29459⟩, step29460⟩, step29461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29462 : Forces 14 118 11 [1,3,0,7,0,0,0,5,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step29463 : Forces 14 118 11 [1,3,10,7,0,0,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step54256 : Forces 14 118 12 [1,3,0,7,10,0,0,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step54257 : Forces 14 118 12 [1,3,11,7,10,0,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54258 : Forces 14 118 12 [1,3,0,7,10,11,0,5,9,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94118 : Forces 14 118 13 [1,3,0,7,10,0,11,5,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step94119 : Forces 14 118 13 [1,3,12,7,10,0,11,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step94120 : Forces 14 118 13 [1,3,0,7,10,12,11,5,9,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520528e34618830c2),(454,p 0x36d9aa48b520528e34518828c2)] ?_
  decide +kernel

theorem step94121 : Forces 14 118 13 [1,3,0,7,10,0,11,5,9,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step136704 : Forces 14 118 14 [1,3,0,7,10,0,11,5,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136705 : Forces 14 118 14 [1,3,13,7,10,0,11,5,9,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step174621 : Forces 14 118 16 [1,3,0,7,10,13,11,5,9,0,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174622 : Forces 14 118 16 [1,3,15,7,10,13,11,5,9,0,12,6,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step174623 : Forces 14 118 16 [1,3,0,7,10,13,11,5,9,15,12,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step163092 : Forces 14 118 15 [1,3,0,7,10,13,11,5,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step174621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136706 : Forces 14 118 14 [1,3,0,7,10,13,11,5,9,0,12,6,2] [] Required := by
  refine advance 7 9 ?_ step163092
  decide +kernel

theorem step136707 : Forces 14 118 14 [1,3,0,7,10,0,11,5,9,13,12,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step94122 : Forces 14 118 13 [1,3,0,7,10,0,11,5,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step136704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136705⟩, True.intro⟩, True.intro⟩, step136706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54259 : Forces 14 118 12 [1,3,0,7,10,0,11,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step94118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94119⟩, True.intro⟩, True.intro⟩, step94120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94121⟩, step94122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54260 : Forces 14 118 12 [1,3,0,7,10,0,0,5,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54261 : Forces 14 118 12 [1,3,0,7,10,0,0,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29464 : Forces 14 118 11 [1,3,0,7,10,0,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54257⟩, True.intro⟩, True.intro⟩, step54258⟩, step54259⟩, True.intro⟩, True.intro⟩, step54260⟩, step54261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54262 : Forces 14 118 12 [1,3,0,7,0,10,0,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step54263 : Forces 14 118 12 [1,3,11,7,0,10,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54264 : Forces 14 118 12 [1,3,0,7,11,10,0,5,9,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94123 : Forces 14 118 13 [1,3,0,7,0,10,11,5,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step94124 : Forces 14 118 13 [1,3,12,7,0,10,11,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step94125 : Forces 14 118 13 [1,3,0,7,12,10,11,5,9,0,0,6,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step94126 : Forces 14 118 13 [1,3,0,7,0,10,11,5,9,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step136708 : Forces 14 118 14 [1,3,0,7,0,10,11,5,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136709 : Forces 14 118 14 [1,3,13,7,0,10,11,5,9,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136710 : Forces 14 118 14 [1,3,0,7,13,10,11,5,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step136711 : Forces 14 118 14 [1,3,0,7,0,10,11,5,9,13,12,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step94127 : Forces 14 118 13 [1,3,0,7,0,10,11,5,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step136708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136709⟩, True.intro⟩, step136710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54265 : Forces 14 118 12 [1,3,0,7,0,10,11,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step94123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94124⟩, True.intro⟩, step94125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94126⟩, step94127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54266 : Forces 14 118 12 [1,3,0,7,0,10,0,5,9,11,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41728e626414834618830c2),(1,p 0x366ad435691ab41528e626414834618830c2),(2,p 0xd9ab51320e61a314824418820c2),(1,p 0xd98b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step94128 : Forces 14 118 13 [1,3,0,7,0,10,0,5,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94129 : Forces 14 118 13 [1,3,12,7,0,10,0,5,9,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94130 : Forces 14 118 13 [1,3,0,7,12,10,0,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94131 : Forces 14 118 13 [1,3,0,7,0,10,12,5,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94132 : Forces 14 118 13 [1,3,0,7,0,10,0,5,9,12,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x1324e62231482c518820c2)] ?_
  decide +kernel

theorem step54267 : Forces 14 118 12 [1,3,0,7,0,10,0,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step94128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94129⟩, True.intro⟩, step94130⟩, True.intro⟩, step94131⟩, True.intro⟩, True.intro⟩, step94132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29465 : Forces 14 118 11 [1,3,0,7,0,10,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54263⟩, True.intro⟩, step54264⟩, True.intro⟩, step54265⟩, True.intro⟩, True.intro⟩, step54266⟩, step54267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54268 : Forces 14 118 12 [1,3,0,7,0,0,10,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step54269 : Forces 14 118 12 [1,3,11,7,0,0,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step94133 : Forces 14 118 13 [1,3,0,7,11,0,10,5,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step94134 : Forces 14 118 13 [1,3,12,7,11,0,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step136712 : Forces 14 118 14 [1,3,0,7,11,12,10,5,9,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step136713 : Forces 14 118 14 [1,3,13,7,11,12,10,5,9,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step136714 : Forces 14 118 14 [1,3,0,7,11,12,10,5,9,13,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step181317 : Forces 14 118 17 [1,3,0,7,11,12,10,5,9,0,13,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181318 : Forces 14 118 17 [1,3,16,7,11,12,10,5,9,0,13,6,2] [] Required := by
  refine collision 1 3 10 12 19 ?_
  decide +kernel

theorem step181319 : Forces 14 118 17 [1,3,0,7,11,12,10,5,9,16,13,6,2] [] Required := by
  refine collision 4 8 8 11 38 ?_
  decide +kernel

theorem step174624 : Forces 14 118 16 [1,3,0,7,11,12,10,5,9,0,13,6,2] [] Required := by
  refine splitGap ?_ step181317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163093 : Forces 14 118 15 [1,3,0,7,11,12,10,5,9,0,13,6,2] [] Required := by
  refine advance 6 8 ?_ step174624
  decide +kernel

theorem step136715 : Forces 14 118 14 [1,3,0,7,11,12,10,5,9,0,13,6,2] [] Required := by
  refine advance 7 9 ?_ step163093
  decide +kernel

theorem step94135 : Forces 14 118 13 [1,3,0,7,11,12,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step136712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136714⟩, step136715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94136 : Forces 14 118 13 [1,3,0,7,11,0,10,5,9,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step94137 : Forces 14 118 13 [1,3,0,7,11,0,10,5,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54270 : Forces 14 118 12 [1,3,0,7,11,0,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step94133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94134⟩, True.intro⟩, True.intro⟩, step94135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94136⟩, step94137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94138 : Forces 14 118 13 [1,3,0,7,0,11,10,5,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step94139 : Forces 14 118 13 [1,3,12,7,0,11,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step136716 : Forces 14 118 14 [1,3,0,7,12,11,10,5,9,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step136717 : Forces 14 118 14 [1,3,13,7,12,11,10,5,9,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step136718 : Forces 14 118 14 [1,3,0,7,12,11,10,5,9,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad02c518828c2),(278,p 0x366ad42c518828c2)] ?_
  decide +kernel

theorem step136719 : Forces 14 118 14 [1,3,0,7,12,11,10,5,9,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94140 : Forces 14 118 13 [1,3,0,7,12,11,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step136716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136718⟩, step136719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94141 : Forces 14 118 13 [1,3,0,7,0,11,10,5,9,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step136720 : Forces 14 118 14 [1,3,0,7,0,11,10,5,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136721 : Forces 14 118 14 [1,3,13,7,0,11,10,5,9,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136722 : Forces 14 118 14 [1,3,0,7,13,11,10,5,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step136723 : Forces 14 118 14 [1,3,0,7,0,11,10,5,9,13,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step94142 : Forces 14 118 13 [1,3,0,7,0,11,10,5,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step136720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136721⟩, True.intro⟩, step136722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54271 : Forces 14 118 12 [1,3,0,7,0,11,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step94138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94139⟩, True.intro⟩, step94140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94141⟩, step94142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54272 : Forces 14 118 12 [1,3,0,7,0,0,10,5,9,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step94143 : Forces 14 118 13 [1,3,0,7,0,0,10,5,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step94144 : Forces 14 118 13 [1,3,12,7,0,0,10,5,9,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94145 : Forces 14 118 13 [1,3,0,7,12,0,10,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step136724 : Forces 14 118 14 [1,3,0,7,0,12,10,5,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136725 : Forces 14 118 14 [1,3,13,7,0,12,10,5,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step181320 : Forces 14 118 17 [1,3,0,7,13,12,10,5,9,0,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181321 : Forces 14 118 17 [1,3,16,7,13,12,10,5,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step181322 : Forces 14 118 17 [1,3,0,7,13,12,10,5,9,16,11,6,2] [] Required := by
  refine collision 4 7 9 13 35 ?_
  decide +kernel

theorem step174625 : Forces 14 118 16 [1,3,0,7,13,12,10,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step181320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163094 : Forces 14 118 15 [1,3,0,7,13,12,10,5,9,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step174625
  decide +kernel

theorem step136726 : Forces 14 118 14 [1,3,0,7,13,12,10,5,9,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step163094
  decide +kernel

theorem step136727 : Forces 14 118 14 [1,3,0,7,0,12,10,5,9,13,11,6,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step94146 : Forces 14 118 13 [1,3,0,7,0,12,10,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step136724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136725⟩, True.intro⟩, step136726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94147 : Forces 14 118 13 [1,3,0,7,0,0,10,5,9,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step54273 : Forces 14 118 12 [1,3,0,7,0,0,10,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step94143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94144⟩, True.intro⟩, step94145⟩, step94146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29466 : Forces 14 118 11 [1,3,0,7,0,0,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54269⟩, True.intro⟩, step54270⟩, step54271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54272⟩, step54273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29467 : Forces 14 118 11 [1,3,0,7,0,0,0,5,9,10,0,6,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad235682eaa6414834618830c2),(179,p 0x6cd5a86ad235682aaa6414834618830c2),(357,p 0x6cd5a86ad22d682a99e31482c518828c2),(297,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step54274 : Forces 14 118 12 [1,3,0,7,0,0,0,5,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step54275 : Forces 14 118 12 [1,3,11,7,0,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step54276 : Forces 14 118 12 [1,3,0,7,11,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step94148 : Forces 14 118 13 [1,3,0,7,0,11,0,5,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94149 : Forces 14 118 13 [1,3,12,7,0,11,0,5,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136728 : Forces 14 118 14 [1,3,0,7,12,11,0,5,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step136729 : Forces 14 118 14 [1,3,13,7,12,11,0,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136730 : Forces 14 118 14 [1,3,0,7,12,11,13,5,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step136731 : Forces 14 118 14 [1,3,0,7,12,11,0,5,9,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step94150 : Forces 14 118 13 [1,3,0,7,12,11,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step136728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136730⟩, True.intro⟩, True.intro⟩, step136731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136732 : Forces 14 118 14 [1,3,0,7,0,11,12,5,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136733 : Forces 14 118 14 [1,3,13,7,0,11,12,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step174626 : Forces 14 118 16 [1,3,0,7,13,11,12,5,9,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174627 : Forces 14 118 16 [1,3,15,7,13,11,12,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174628 : Forces 14 118 16 [1,3,0,7,13,11,12,5,9,15,10,6,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step163095 : Forces 14 118 15 [1,3,0,7,13,11,12,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step174626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136734 : Forces 14 118 14 [1,3,0,7,13,11,12,5,9,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step163095
  decide +kernel

theorem step136735 : Forces 14 118 14 [1,3,0,7,0,11,12,5,9,13,10,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step94151 : Forces 14 118 13 [1,3,0,7,0,11,12,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step136732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136733⟩, True.intro⟩, step136734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94152 : Forces 14 118 13 [1,3,0,7,0,11,0,5,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step54277 : Forces 14 118 12 [1,3,0,7,0,11,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step94148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94149⟩, True.intro⟩, step94150⟩, True.intro⟩, step94151⟩, True.intro⟩, True.intro⟩, step94152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54278 : Forces 14 118 12 [1,3,0,7,0,0,11,5,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54279 : Forces 14 118 12 [1,3,0,7,0,0,0,5,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step29468 : Forces 14 118 11 [1,3,0,7,0,0,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step54274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54275⟩, True.intro⟩, step54276⟩, step54277⟩, step54278⟩, True.intro⟩, True.intro⟩, step54279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15899 : Forces 14 118 10 [1,3,0,7,0,0,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step29462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29463⟩, True.intro⟩, step29464⟩, step29465⟩, step29466⟩, True.intro⟩, True.intro⟩, step29467⟩, step29468⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
