import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26775 : Forces 14 118 11 [1,3,0,5,0,0,8,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step26776 : Forces 14 118 11 [1,3,10,5,0,0,8,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step26777 : Forces 14 118 11 [1,3,0,5,10,0,8,6,0,0,0,7,2] [] Required := by
  refine priced 10000 [(417,p 0x6db6cb4a0524e4c831441882c518828c2),(555,p 0x6db5ca4a0524e4c831439882c518828c2),(139,p 0x6db5ca4a04a4e44731431882c518828c2),(139,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step49392 : Forces 14 118 12 [1,3,0,5,0,10,8,6,0,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49393 : Forces 14 118 12 [1,3,11,5,0,10,8,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step49394 : Forces 14 118 12 [1,3,0,5,11,10,8,6,0,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xdb6b96940949c4a4c2c518820c2)] ?_
  decide +kernel

theorem step87415 : Forces 14 118 13 [1,3,0,5,0,10,8,6,11,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87416 : Forces 14 118 13 [1,3,12,5,0,10,8,6,11,0,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step87417 : Forces 14 118 13 [1,3,0,5,12,10,8,6,11,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step87418 : Forces 14 118 13 [1,3,0,5,0,10,8,6,11,12,0,7,2] [] Required := by
  refine priced 10002 [(357,p 0xd9ab50d5a46ad02d6726414834618830c2),(833,p 0x1b356a1e314824418820c2),(120,p 0x356b1a314824418820c2)] ?_
  decide +kernel

theorem step133154 : Forces 14 118 14 [1,3,0,5,0,10,8,6,11,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133155 : Forces 14 118 14 [1,3,13,5,0,10,8,6,11,0,12,7,2] [] Required := by
  refine collision 1 4 10 13 21 ?_
  decide +kernel

theorem step133156 : Forces 14 118 14 [1,3,0,5,13,10,8,6,11,0,12,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133157 : Forces 14 118 14 [1,3,0,5,0,10,8,6,11,13,12,7,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step87419 : Forces 14 118 13 [1,3,0,5,0,10,8,6,11,0,12,7,2] [] Required := by
  refine splitGap ?_ step133154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133155⟩, True.intro⟩, step133156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49395 : Forces 14 118 12 [1,3,0,5,0,10,8,6,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step87415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87416⟩, True.intro⟩, step87417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87418⟩, step87419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49396 : Forces 14 118 12 [1,3,0,5,0,10,8,6,0,11,0,7,2] [] Required := by
  refine priced 10003 [(351,p 0x366ad46cb4a0524e29262241482c518828c2),(175,p 0x366ad45ca4a0524e25262239482c518828c2),(878,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step49397 : Forces 14 118 12 [1,3,0,5,0,10,8,6,0,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step26778 : Forces 14 118 11 [1,3,0,5,0,10,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step49392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49393⟩, True.intro⟩, step49394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49395⟩, step49396⟩, step49397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49398 : Forces 14 118 12 [1,3,0,5,0,0,8,6,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49399 : Forces 14 118 12 [1,3,11,5,0,0,8,6,10,0,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step49400 : Forces 14 118 12 [1,3,0,5,11,0,8,6,10,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step87420 : Forces 14 118 13 [1,3,0,5,0,11,8,6,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87421 : Forces 14 118 13 [1,3,12,5,0,11,8,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step87422 : Forces 14 118 13 [1,3,0,5,12,11,8,6,10,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step87423 : Forces 14 118 13 [1,3,0,5,0,11,8,6,10,12,0,7,2] [] Required := by
  refine priced 10002 [(357,p 0xd9ab50d5a46ad02d6726414834618830c2),(833,p 0x1b356a1e314824418820c2),(120,p 0x356b1a314824418820c2)] ?_
  decide +kernel

theorem step87424 : Forces 14 118 13 [1,3,0,5,0,11,8,6,10,0,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step49401 : Forces 14 118 12 [1,3,0,5,0,11,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step87420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87421⟩, True.intro⟩, step87422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87423⟩, step87424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49402 : Forces 14 118 12 [1,3,0,5,0,0,8,6,10,11,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step87425 : Forces 14 118 13 [1,3,0,5,0,0,8,6,10,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87426 : Forces 14 118 13 [1,3,12,5,0,0,8,6,10,0,11,7,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step133158 : Forces 14 118 14 [1,3,0,5,12,0,8,6,10,0,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133159 : Forces 14 118 14 [1,3,13,5,12,0,8,6,10,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133160 : Forces 14 118 14 [1,3,0,5,12,13,8,6,10,0,11,7,2] [] Required := by
  refine priced 9 [(1,p 0xd96a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step133161 : Forces 14 118 14 [1,3,0,5,12,0,8,6,10,13,11,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step87427 : Forces 14 118 13 [1,3,0,5,12,0,8,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step133158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133159⟩, True.intro⟩, True.intro⟩, step133160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87428 : Forces 14 118 13 [1,3,0,5,0,12,8,6,10,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step87429 : Forces 14 118 13 [1,3,0,5,0,0,8,6,10,12,11,7,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step49403 : Forces 14 118 12 [1,3,0,5,0,0,8,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step87425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87426⟩, True.intro⟩, step87427⟩, step87428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26779 : Forces 14 118 11 [1,3,0,5,0,0,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step49398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49399⟩, True.intro⟩, step49400⟩, step49401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49402⟩, step49403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49404 : Forces 14 118 12 [1,3,0,5,0,0,8,6,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49405 : Forces 14 118 12 [1,3,11,5,0,0,8,6,0,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step49406 : Forces 14 118 12 [1,3,0,5,11,0,8,6,0,10,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49407 : Forces 14 118 12 [1,3,0,5,0,11,8,6,0,10,0,7,2] [] Required := by
  refine priced 10003 [(351,p 0x366ad46cb4a0524e29262241482c518828c2),(175,p 0x366ad45ca4a0524e25262239482c518828c2),(878,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step49408 : Forces 14 118 12 [1,3,0,5,0,0,8,6,11,10,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step49409 : Forces 14 118 12 [1,3,0,5,0,0,8,6,0,10,11,7,2] [] Required := by
  refine priced 10001 [(541,p 0xd96940a49c9a241482c518828c2),(270,p 0xa94940949c89e31482c418820c2),(270,p 0xa94940949c89e314824418820c2),(270,p 0xa94940949c89a314824418820c2)] ?_
  decide +kernel

theorem step26780 : Forces 14 118 11 [1,3,0,5,0,0,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step49404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49405⟩, True.intro⟩, step49406⟩, step49407⟩, True.intro⟩, True.intro⟩, step49408⟩, True.intro⟩, step49409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49410 : Forces 14 118 12 [1,3,0,5,0,0,8,6,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49411 : Forces 14 118 12 [1,3,11,5,0,0,8,6,0,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step87430 : Forces 14 118 13 [1,3,0,5,11,0,8,6,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step87431 : Forces 14 118 13 [1,3,12,5,11,0,8,6,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87432 : Forces 14 118 13 [1,3,0,5,11,12,8,6,0,0,10,7,2] [] Required := by
  refine priced 10003 [(769,p 0x36d96940a49c4a4c34518828c2),(257,p 0x36a94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step133162 : Forces 14 118 14 [1,3,0,5,11,0,8,6,12,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133163 : Forces 14 118 14 [1,3,13,5,11,0,8,6,12,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133164 : Forces 14 118 14 [1,3,0,5,11,13,8,6,12,0,10,7,2] [] Required := by
  refine priced 9 [(1,p 0xd96a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step133165 : Forces 14 118 14 [1,3,0,5,11,0,8,6,12,13,10,7,2] [] Required := by
  refine priced 10000 [(513,p 0x4c831441882c518828c2),(256,p 0x44831431882c418820c2),(513,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step87433 : Forces 14 118 13 [1,3,0,5,11,0,8,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step133162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133163⟩, True.intro⟩, True.intro⟩, step133164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87434 : Forces 14 118 13 [1,3,0,5,11,0,8,6,0,12,10,7,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49412 : Forces 14 118 12 [1,3,0,5,11,0,8,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step87430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87431⟩, True.intro⟩, True.intro⟩, step87432⟩, True.intro⟩, True.intro⟩, step87433⟩, step87434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49413 : Forces 14 118 12 [1,3,0,5,0,11,8,6,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step49414 : Forces 14 118 12 [1,3,0,5,0,0,8,6,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step87435 : Forces 14 118 13 [1,3,0,5,0,0,8,6,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step87436 : Forces 14 118 13 [1,3,12,5,0,0,8,6,0,11,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87437 : Forces 14 118 13 [1,3,0,5,12,0,8,6,0,11,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step87438 : Forces 14 118 13 [1,3,0,5,0,12,8,6,0,11,10,7,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e25262241482c518828c2),(953,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step87439 : Forces 14 118 13 [1,3,0,5,0,0,8,6,12,11,10,7,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step49415 : Forces 14 118 12 [1,3,0,5,0,0,8,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step87435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87436⟩, True.intro⟩, step87437⟩, step87438⟩, True.intro⟩, True.intro⟩, step87439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26781 : Forces 14 118 11 [1,3,0,5,0,0,8,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step49410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49411⟩, True.intro⟩, step49412⟩, step49413⟩, True.intro⟩, True.intro⟩, step49414⟩, step49415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13901 : Forces 14 118 10 [1,3,0,5,0,0,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step26775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26776⟩, True.intro⟩, step26777⟩, step26778⟩, True.intro⟩, True.intro⟩, step26779⟩, step26780⟩, step26781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6612 : Forces 14 118 9 [1,3,0,5,0,0,8,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13901
  decide +kernel

theorem step26782 : Forces 14 118 11 [1,3,0,5,0,0,0,6,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step26783 : Forces 14 118 11 [1,3,10,5,0,0,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step49416 : Forces 14 118 12 [1,3,0,5,10,0,0,6,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step49417 : Forces 14 118 12 [1,3,11,5,10,0,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step49418 : Forces 14 118 12 [1,3,0,5,10,11,0,6,8,0,0,7,2] [] Required := by
  refine priced 98 [(3,p 0x36d9aa48c520a92730939449c834618830c2),(1,p 0x36d9aa48b520a92730839439c834618830c2),(4,p 0x36d9aa48b520a92730839439c834518828c2),(1,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step87440 : Forces 14 118 13 [1,3,0,5,10,0,11,6,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step87441 : Forces 14 118 13 [1,3,12,5,10,0,11,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step87442 : Forces 14 118 13 [1,3,0,5,10,12,11,6,8,0,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step87443 : Forces 14 118 13 [1,3,0,5,10,0,11,6,8,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step133166 : Forces 14 118 14 [1,3,0,5,10,0,11,6,8,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133167 : Forces 14 118 14 [1,3,13,5,10,0,11,6,8,0,12,7,2] [] Required := by
  refine collision 1 4 10 13 21 ?_
  decide +kernel

theorem step133168 : Forces 14 118 14 [1,3,0,5,10,13,11,6,8,0,12,7,2] [] Required := by
  refine priced 9998 [(833,p 0xd9aa48b520528e34518828c2),(417,p 0x2a529224318818c2)] ?_
  decide +kernel

theorem step133169 : Forces 14 118 14 [1,3,0,5,10,0,11,6,8,13,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step87444 : Forces 14 118 13 [1,3,0,5,10,0,11,6,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step133166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133167⟩, True.intro⟩, True.intro⟩, step133168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49419 : Forces 14 118 12 [1,3,0,5,10,0,11,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step87440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87441⟩, True.intro⟩, True.intro⟩, step87442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87443⟩, step87444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49420 : Forces 14 118 12 [1,3,0,5,10,0,0,6,8,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step49421 : Forces 14 118 12 [1,3,0,5,10,0,0,6,8,0,11,7,2] [] Required := by
  refine priced 10005 [(469,p 0x1b35491aa4154c9314418834618830c2),(156,p 0x1b354916a4154c8314398834518828c2),(313,p 0x1b2d4914a41344731431882c518828c2)] ?_
  decide +kernel

theorem step26784 : Forces 14 118 11 [1,3,0,5,10,0,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step49416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49417⟩, True.intro⟩, True.intro⟩, step49418⟩, step49419⟩, True.intro⟩, True.intro⟩, step49420⟩, step49421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49422 : Forces 14 118 12 [1,3,0,5,0,10,0,6,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49423 : Forces 14 118 12 [1,3,11,5,0,10,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step49424 : Forces 14 118 12 [1,3,0,5,11,10,0,6,8,0,0,7,2] [] Required := by
  refine priced 98 [(3,p 0x36d9aa48c520a92730939449c834618830c2),(1,p 0x36d9aa48b520a92730839439c834618830c2),(4,p 0x36d9aa48b520a92730839439c834518828c2),(1,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step49425 : Forces 14 118 12 [1,3,0,5,0,10,11,6,8,0,0,7,2] [] Required := by
  refine priced 42 [(2,p 0x36d9aa48d5205a8e294626414834618830c2),(3,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step49426 : Forces 14 118 12 [1,3,0,5,0,10,0,6,8,11,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0x1b356a16b49324e61e314824418820c2),(111,p 0x1b356a16b49320e61a314824418820c2),(223,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step87445 : Forces 14 118 13 [1,3,0,5,0,10,0,6,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87446 : Forces 14 118 13 [1,3,12,5,0,10,0,6,8,0,11,7,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step87447 : Forces 14 118 13 [1,3,0,5,12,10,0,6,8,0,11,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step87448 : Forces 14 118 13 [1,3,0,5,0,10,12,6,8,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step87449 : Forces 14 118 13 [1,3,0,5,0,10,0,6,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49427 : Forces 14 118 12 [1,3,0,5,0,10,0,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step87445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87446⟩, True.intro⟩, step87447⟩, True.intro⟩, step87448⟩, True.intro⟩, True.intro⟩, step87449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26785 : Forces 14 118 11 [1,3,0,5,0,10,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step49422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49423⟩, True.intro⟩, step49424⟩, True.intro⟩, step49425⟩, True.intro⟩, True.intro⟩, step49426⟩, step49427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49428 : Forces 14 118 12 [1,3,0,5,0,0,10,6,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49429 : Forces 14 118 12 [1,3,11,5,0,0,10,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step49430 : Forces 14 118 12 [1,3,0,5,11,0,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step87450 : Forces 14 118 13 [1,3,0,5,0,11,10,6,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87451 : Forces 14 118 13 [1,3,12,5,0,11,10,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step87452 : Forces 14 118 13 [1,3,0,5,12,11,10,6,8,0,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step87453 : Forces 14 118 13 [1,3,0,5,0,11,10,6,8,12,0,7,2] [] Required := by
  refine priced 10002 [(357,p 0xd9ab50d5a46ad02d6726414834618830c2),(833,p 0x1b356a1e314824418820c2),(120,p 0x356b1a314824418820c2)] ?_
  decide +kernel

theorem step87454 : Forces 14 118 13 [1,3,0,5,0,11,10,6,8,0,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step49431 : Forces 14 118 12 [1,3,0,5,0,11,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step87450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87451⟩, True.intro⟩, step87452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87453⟩, step87454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49432 : Forces 14 118 12 [1,3,0,5,0,0,10,6,8,11,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step87455 : Forces 14 118 13 [1,3,0,5,0,0,10,6,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87456 : Forces 14 118 13 [1,3,12,5,0,0,10,6,8,0,11,7,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step133170 : Forces 14 118 14 [1,3,0,5,12,0,10,6,8,0,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133171 : Forces 14 118 14 [1,3,13,5,12,0,10,6,8,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133172 : Forces 14 118 14 [1,3,0,5,12,13,10,6,8,0,11,7,2] [] Required := by
  refine priced 10002 [(625,p 0xd9aa48d5205a8e34618830c2),(417,p 0x2e529224418820c2)] ?_
  decide +kernel

theorem step133173 : Forces 14 118 14 [1,3,0,5,12,0,10,6,8,13,11,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step87457 : Forces 14 118 13 [1,3,0,5,12,0,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step133170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133171⟩, True.intro⟩, True.intro⟩, step133172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133174 : Forces 14 118 14 [1,3,0,5,0,12,10,6,8,0,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133175 : Forces 14 118 14 [1,3,13,5,0,12,10,6,8,0,11,7,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133176 : Forces 14 118 14 [1,3,0,5,13,12,10,6,8,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133177 : Forces 14 118 14 [1,3,0,5,0,12,10,6,8,13,11,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step87458 : Forces 14 118 13 [1,3,0,5,0,12,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step133174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133175⟩, True.intro⟩, step133176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87459 : Forces 14 118 13 [1,3,0,5,0,0,10,6,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49433 : Forces 14 118 12 [1,3,0,5,0,0,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step87455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87456⟩, True.intro⟩, step87457⟩, step87458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26786 : Forces 14 118 11 [1,3,0,5,0,0,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step49428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49429⟩, True.intro⟩, step49430⟩, step49431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49432⟩, step49433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26787 : Forces 14 118 11 [1,3,0,5,0,0,0,6,8,10,0,7,2] [] Required := by
  refine priced 10001 [(59,p 0x6cd5a86ad235682eaa2394834518828c2),(710,p 0x6cd5a86ad22d682a9a2394834518828c2),(59,p 0x6cd5a86ad22d682a9a239482c518828c2),(60,p 0x6cd5a86ad22d682a99a314824418820c2),(236,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step49434 : Forces 14 118 12 [1,3,0,5,0,0,0,6,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step49435 : Forces 14 118 12 [1,3,11,5,0,0,0,6,8,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step87460 : Forces 14 118 13 [1,3,0,5,11,0,0,6,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step87461 : Forces 14 118 13 [1,3,12,5,11,0,0,6,8,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87462 : Forces 14 118 13 [1,3,0,5,11,12,0,6,8,0,10,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step133178 : Forces 14 118 14 [1,3,0,5,11,0,12,6,8,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133179 : Forces 14 118 14 [1,3,13,5,11,0,12,6,8,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133180 : Forces 14 118 14 [1,3,0,5,11,13,12,6,8,0,10,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step133181 : Forces 14 118 14 [1,3,0,5,11,0,12,6,8,13,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step87463 : Forces 14 118 13 [1,3,0,5,11,0,12,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step133178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133179⟩, True.intro⟩, True.intro⟩, step133180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87464 : Forces 14 118 13 [1,3,0,5,11,0,0,6,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step49436 : Forces 14 118 12 [1,3,0,5,11,0,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step87460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87461⟩, True.intro⟩, True.intro⟩, step87462⟩, step87463⟩, True.intro⟩, True.intro⟩, step87464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87465 : Forces 14 118 13 [1,3,0,5,0,11,0,6,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87466 : Forces 14 118 13 [1,3,12,5,0,11,0,6,8,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87467 : Forces 14 118 13 [1,3,0,5,12,11,0,6,8,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step133182 : Forces 14 118 14 [1,3,0,5,0,11,12,6,8,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133183 : Forces 14 118 14 [1,3,13,5,0,11,12,6,8,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133184 : Forces 14 118 14 [1,3,0,5,13,11,12,6,8,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133185 : Forces 14 118 14 [1,3,0,5,0,11,12,6,8,13,10,7,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step87468 : Forces 14 118 13 [1,3,0,5,0,11,12,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step133182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133183⟩, True.intro⟩, step133184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87469 : Forces 14 118 13 [1,3,0,5,0,11,0,6,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49437 : Forces 14 118 12 [1,3,0,5,0,11,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step87465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87466⟩, True.intro⟩, step87467⟩, True.intro⟩, step87468⟩, True.intro⟩, True.intro⟩, step87469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49438 : Forces 14 118 12 [1,3,0,5,0,0,11,6,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step49439 : Forces 14 118 12 [1,3,0,5,0,0,0,6,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step26788 : Forces 14 118 11 [1,3,0,5,0,0,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step49434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49435⟩, True.intro⟩, step49436⟩, step49437⟩, step49438⟩, True.intro⟩, True.intro⟩, step49439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13902 : Forces 14 118 10 [1,3,0,5,0,0,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step26782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26783⟩, True.intro⟩, step26784⟩, step26785⟩, step26786⟩, True.intro⟩, True.intro⟩, step26787⟩, step26788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6613 : Forces 14 118 9 [1,3,0,5,0,0,0,6,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13902
  decide +kernel

theorem step26789 : Forces 14 118 11 [1,3,0,5,0,0,0,6,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step26790 : Forces 14 118 11 [1,3,10,5,0,0,0,6,0,8,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8c94941544f18a40a51852882942)] ?_
  decide +kernel

theorem step26791 : Forces 14 118 11 [1,3,0,5,10,0,0,6,0,8,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step26792 : Forces 14 118 11 [1,3,0,5,0,10,0,6,0,8,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step49440 : Forces 14 118 12 [1,3,0,5,0,0,10,6,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49441 : Forces 14 118 12 [1,3,11,5,0,0,10,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49442 : Forces 14 118 12 [1,3,0,5,11,0,10,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step87470 : Forces 14 118 13 [1,3,0,5,0,11,10,6,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87471 : Forces 14 118 13 [1,3,12,5,0,11,10,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step87472 : Forces 14 118 13 [1,3,0,5,12,11,10,6,0,8,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step87473 : Forces 14 118 13 [1,3,0,5,0,11,10,6,12,8,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step87474 : Forces 14 118 13 [1,3,0,5,0,11,10,6,0,8,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step49443 : Forces 14 118 12 [1,3,0,5,0,11,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step87470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87471⟩, True.intro⟩, step87472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87473⟩, True.intro⟩, step87474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49444 : Forces 14 118 12 [1,3,0,5,0,0,10,6,11,8,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step49445 : Forces 14 118 12 [1,3,0,5,0,0,10,6,0,8,11,7,2] [] Required := by
  refine priced 10001 [(541,p 0xd96940a49c9a241482c518828c2),(270,p 0xa94940949c89e31482c418820c2),(270,p 0xa94940949c89e314824418820c2),(270,p 0xa94940949c89a314824418820c2)] ?_
  decide +kernel

theorem step26793 : Forces 14 118 11 [1,3,0,5,0,0,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step49440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49441⟩, True.intro⟩, step49442⟩, step49443⟩, True.intro⟩, True.intro⟩, step49444⟩, True.intro⟩, step49445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26794 : Forces 14 118 11 [1,3,0,5,0,0,0,6,10,8,0,7,2] [] Required := by
  refine priced 10001 [(59,p 0x6cd5a86ad235682eaa2394834518828c2),(710,p 0x6cd5a86ad22d682a9a2394834518828c2),(59,p 0x6cd5a86ad22d682a9a239482c518828c2),(60,p 0x6cd5a86ad22d682a99a314824418820c2),(236,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step26795 : Forces 14 118 11 [1,3,0,5,0,0,0,6,0,8,10,7,2] [] Required := by
  refine priced 10000 [(263,p 0x1b35282a9a2414834618828c2),(263,p 0x1b2d282a8a239482c518828c2),(790,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step13903 : Forces 14 118 10 [1,3,0,5,0,0,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step26789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26790⟩, True.intro⟩, step26791⟩, step26792⟩, step26793⟩, True.intro⟩, step26794⟩, True.intro⟩, step26795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6614 : Forces 14 118 9 [1,3,0,5,0,0,0,6,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13903
  decide +kernel

end Pure14L118
