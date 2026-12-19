import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13397 : Forces 14 118 10 [1,6,0,0,0,0,4,8,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step13398 : Forces 14 118 10 [1,6,9,0,0,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0xdb6a94940a49c9a258a41842082102),(527,p 0xdb6a94940949c89e58a41842082102),(526,p 0xdb2a94940949c89e58a41842082102),(526,p 0x6554c94a07962108)] ?_
  decide +kernel

theorem step25535 : Forces 14 118 11 [1,6,0,9,0,0,4,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step25536 : Forces 14 118 11 [1,6,10,9,0,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4d11ca40a51852882942),(715,p 0xdb2a92940949c89e2948)] ?_
  decide +kernel

theorem step47321 : Forces 14 118 12 [1,6,0,9,10,0,4,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step47322 : Forces 14 118 12 [1,6,11,9,10,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step47323 : Forces 14 118 12 [1,6,0,9,10,11,4,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step47324 : Forces 14 118 12 [1,6,0,9,10,0,4,8,11,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step47325 : Forces 14 118 12 [1,6,0,9,10,0,4,8,0,11,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x366ad46ca4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2),(556,p 0x5ad6)] ?_
  decide +kernel

theorem step47326 : Forces 14 118 12 [1,6,0,9,10,0,4,8,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step25537 : Forces 14 118 11 [1,6,0,9,10,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47322⟩, True.intro⟩, True.intro⟩, step47323⟩, True.intro⟩, True.intro⟩, step47324⟩, step47325⟩, step47326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25538 : Forces 14 118 11 [1,6,0,9,0,10,4,8,0,0,0,2,3] [] Required := by
  refine priced 10002 [(108,p 0x6db6cd4a0524e29262641483c618830c2),(215,p 0x6db5ca4a04a4e25262239482c418820c2),(107,p 0x6db5ca4a04a4e252622394824418820c2),(215,p 0x6db54a4a04a4e252622394824418820c2),(645,p 0x6db54a4a04a4e25261e314824418820c2),(108,p 0x6db5494a04a4e25261e314824418820c2),(107,p 0x36daa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step47327 : Forces 14 118 12 [1,6,0,9,0,0,4,8,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47328 : Forces 14 118 12 [1,6,11,9,0,0,4,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step132443 : Forces 14 118 14 [1,6,0,9,11,0,4,8,10,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step132444 : Forces 14 118 14 [1,6,13,9,11,0,4,8,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step132445 : Forces 14 118 14 [1,6,0,9,11,13,4,8,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step132446 : Forces 14 118 14 [1,6,0,9,11,0,4,8,10,13,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step132447 : Forces 14 118 14 [1,6,0,9,11,0,4,8,10,0,13,2,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step85766 : Forces 14 118 13 [1,6,0,9,11,0,4,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step132443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132444⟩, True.intro⟩, True.intro⟩, step132445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132446⟩, step132447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47329 : Forces 14 118 12 [1,6,0,9,11,0,4,8,10,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step85766
  decide +kernel

theorem step47330 : Forces 14 118 12 [1,6,0,9,0,11,4,8,10,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47331 : Forces 14 118 12 [1,6,0,9,0,0,4,8,10,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab50d5a49a239482c518828c2),(666,p 0x6cd5a889e314824418820c2)] ?_
  decide +kernel

theorem step47332 : Forces 14 118 12 [1,6,0,9,0,0,4,8,10,0,11,2,3] [] Required := by
  refine priced 9998 [(476,p 0x1b35491aa40d51caa6414834518828c2),(714,p 0xa528796294824318818c2),(1191,p 0x52943c529418c6),(1190,p 0x529418c6)] ?_
  decide +kernel

theorem step25539 : Forces 14 118 11 [1,6,0,9,0,0,4,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47328⟩, True.intro⟩, step47329⟩, step47330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47331⟩, step47332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25540 : Forces 14 118 11 [1,6,0,9,0,0,4,8,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step25541 : Forces 14 118 11 [1,6,0,9,0,0,4,8,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step13399 : Forces 14 118 10 [1,6,0,9,0,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25536⟩, True.intro⟩, step25537⟩, step25538⟩, True.intro⟩, True.intro⟩, step25539⟩, step25540⟩, step25541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25542 : Forces 14 118 11 [1,6,0,0,9,0,4,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47333 : Forces 14 118 12 [1,6,10,0,9,0,4,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47334 : Forces 14 118 12 [1,6,10,11,9,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step47335 : Forces 14 118 12 [1,6,10,0,9,11,4,8,0,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x1b6d5292814938949878a41852082902),(666,p 0x36aaa4a502527162106),(1334,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step132448 : Forces 14 118 14 [1,6,10,0,9,0,4,8,11,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step132449 : Forces 14 118 14 [1,6,10,13,9,0,4,8,11,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step132450 : Forces 14 118 14 [1,6,10,0,9,13,4,8,11,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step160477 : Forces 14 118 15 [1,6,10,0,9,0,4,8,11,13,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step160478 : Forces 14 118 15 [1,6,10,14,9,0,4,8,11,13,0,2,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step160479 : Forces 14 118 15 [1,6,10,0,9,14,4,8,11,13,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step160480 : Forces 14 118 15 [1,6,10,0,9,0,4,8,11,13,14,2,3] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step132451 : Forces 14 118 14 [1,6,10,0,9,0,4,8,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step160477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160478⟩, True.intro⟩, step160479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132452 : Forces 14 118 14 [1,6,10,0,9,0,4,8,11,0,13,2,3] [] Required := by
  refine priced 10002 [(741,p 0xd9aa48a520528e4c831468a41852082902),(370,p 0x2e52923c731458841842082102),(1111,p 0x14a5073182108),(371,p 0x14a5063182108)] ?_
  decide +kernel

theorem step85767 : Forces 14 118 13 [1,6,10,0,9,0,4,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step132448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132449⟩, True.intro⟩, step132450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132451⟩, step132452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47336 : Forces 14 118 12 [1,6,10,0,9,0,4,8,11,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step85767
  decide +kernel

theorem step47337 : Forces 14 118 12 [1,6,10,0,9,0,4,8,0,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step47338 : Forces 14 118 12 [1,6,10,0,9,0,4,8,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25543 : Forces 14 118 11 [1,6,10,0,9,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47334⟩, True.intro⟩, step47335⟩, True.intro⟩, True.intro⟩, step47336⟩, step47337⟩, step47338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47339 : Forces 14 118 12 [1,6,0,10,9,0,4,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step47340 : Forces 14 118 12 [1,6,11,10,9,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step47341 : Forces 14 118 12 [1,6,0,10,9,11,4,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step47342 : Forces 14 118 12 [1,6,0,10,9,0,4,8,11,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step47343 : Forces 14 118 12 [1,6,0,10,9,0,4,8,0,11,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x366ad46ca4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2),(556,p 0x5ad6)] ?_
  decide +kernel

theorem step47344 : Forces 14 118 12 [1,6,0,10,9,0,4,8,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step25544 : Forces 14 118 11 [1,6,0,10,9,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47340⟩, True.intro⟩, True.intro⟩, step47341⟩, True.intro⟩, True.intro⟩, step47342⟩, step47343⟩, step47344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25545 : Forces 14 118 11 [1,6,0,0,9,10,4,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x36daa5250292712930f2c418820c2),(370,p 0x1b6d5252812938b1c318818c2),(371,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step47345 : Forces 14 118 12 [1,6,0,0,9,0,4,8,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step47346 : Forces 14 118 12 [1,6,11,0,9,0,4,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step47347 : Forces 14 118 12 [1,6,0,11,9,0,4,8,10,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x36d9aa48a520528e4c831439882c518828c2),(477,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step47348 : Forces 14 118 12 [1,6,0,0,9,11,4,8,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step47349 : Forces 14 118 12 [1,6,0,0,9,0,4,8,10,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step47350 : Forces 14 118 12 [1,6,0,0,9,0,4,8,10,0,11,2,3] [] Required := by
  refine priced 9999 [(417,p 0x1b354918a40a51c992628f2c518828c2),(416,p 0x1b354914a40a51c990628f2c518828c2),(625,p 0xa52878c628b1c318818c2),(209,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step25546 : Forces 14 118 11 [1,6,0,0,9,0,4,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47346⟩, step47347⟩, True.intro⟩, step47348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47349⟩, step47350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47351 : Forces 14 118 12 [1,6,0,0,9,0,4,8,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47352 : Forces 14 118 12 [1,6,11,0,9,0,4,8,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step47353 : Forces 14 118 12 [1,6,0,11,9,0,4,8,0,10,0,2,3] [] Required := by
  refine priced 10002 [(638,p 0x366ad46ca4a0524e4c831439882c518828c2),(213,p 0x366ad464a4a0524e44831439882c518828c2),(213,p 0x366ad454a4a04a4e44831431882c418820c2),(213,p 0x1b356a2a4a50252722398a24318818c2)] ?_
  decide +kernel

theorem step47354 : Forces 14 118 12 [1,6,0,0,9,11,4,8,0,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0xd98b515252812938b24318818c2)] ?_
  decide +kernel

theorem step47355 : Forces 14 118 12 [1,6,0,0,9,0,4,8,11,10,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step47356 : Forces 14 118 12 [1,6,0,0,9,0,4,8,0,10,11,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd94940a49c990628f2c518828c2),(357,p 0xa92940949c88e628b24418820c2),(358,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step25547 : Forces 14 118 11 [1,6,0,0,9,0,4,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47352⟩, step47353⟩, True.intro⟩, step47354⟩, True.intro⟩, True.intro⟩, step47355⟩, True.intro⟩, step47356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25548 : Forces 14 118 11 [1,6,0,0,9,0,4,8,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step13400 : Forces 14 118 10 [1,6,0,0,9,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25543⟩, step25544⟩, True.intro⟩, step25545⟩, True.intro⟩, True.intro⟩, step25546⟩, step25547⟩, step25548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13401 : Forces 14 118 10 [1,6,0,0,0,9,4,8,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25549 : Forces 14 118 11 [1,6,0,0,0,0,4,8,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step25550 : Forces 14 118 11 [1,6,10,0,0,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step47357 : Forces 14 118 12 [1,6,0,10,0,0,4,8,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47358 : Forces 14 118 12 [1,6,11,10,0,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step47359 : Forces 14 118 12 [1,6,0,10,11,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step47360 : Forces 14 118 12 [1,6,0,10,0,11,4,8,9,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47361 : Forces 14 118 12 [1,6,0,10,0,0,4,8,9,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0xd9ab50d5a49a239482c518828c2),(666,p 0x6cd5a889e314824418820c2)] ?_
  decide +kernel

theorem step47362 : Forces 14 118 12 [1,6,0,10,0,0,4,8,9,0,11,2,3] [] Required := by
  refine priced 9998 [(476,p 0x1b35491aa40d51caa6414834518828c2),(714,p 0xa528796294824318818c2),(1191,p 0x52943c529418c6),(1190,p 0x529418c6)] ?_
  decide +kernel

theorem step25551 : Forces 14 118 11 [1,6,0,10,0,0,4,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47358⟩, True.intro⟩, step47359⟩, step47360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47361⟩, step47362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47363 : Forces 14 118 12 [1,6,0,0,10,0,4,8,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step47364 : Forces 14 118 12 [1,6,11,0,10,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step47365 : Forces 14 118 12 [1,6,0,11,10,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step47366 : Forces 14 118 12 [1,6,0,0,10,11,4,8,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step47367 : Forces 14 118 12 [1,6,0,0,10,0,4,8,9,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step47368 : Forces 14 118 12 [1,6,0,0,10,0,4,8,9,0,11,2,3] [] Required := by
  refine priced 9999 [(417,p 0x1b354918a40a51c992628f2c518828c2),(416,p 0x1b354914a40a51c990628f2c518828c2),(625,p 0xa52878c628b1c318818c2),(209,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step25552 : Forces 14 118 11 [1,6,0,0,10,0,4,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47364⟩, step47365⟩, True.intro⟩, step47366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47367⟩, step47368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25553 : Forces 14 118 11 [1,6,0,0,0,10,4,8,9,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25554 : Forces 14 118 11 [1,6,0,0,0,0,4,8,9,10,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab49344f2c518828c2),(357,p 0xd98b5113cb24418820c2),(358,p 0xd98b5113cb24318818c2)] ?_
  decide +kernel

theorem step25555 : Forces 14 118 11 [1,6,0,0,0,0,4,8,9,0,10,2,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step13402 : Forces 14 118 10 [1,6,0,0,0,0,4,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25550⟩, step25551⟩, step25552⟩, step25553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25554⟩, step25555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25556 : Forces 14 118 11 [1,6,0,0,0,0,4,8,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step25557 : Forces 14 118 11 [1,6,10,0,0,0,4,8,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step25558 : Forces 14 118 11 [1,6,0,10,0,0,4,8,0,9,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step47369 : Forces 14 118 12 [1,6,0,0,10,0,4,8,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47370 : Forces 14 118 12 [1,6,11,0,10,0,4,8,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step47371 : Forces 14 118 12 [1,6,0,11,10,0,4,8,0,9,0,2,3] [] Required := by
  refine priced 10002 [(638,p 0x366ad46ca4a0524e4c831439882c518828c2),(213,p 0x366ad464a4a0524e44831439882c518828c2),(213,p 0x366ad454a4a04a4e44831431882c418820c2),(213,p 0x1b356a2a4a50252722398a24318818c2)] ?_
  decide +kernel

theorem step47372 : Forces 14 118 12 [1,6,0,0,10,11,4,8,0,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0xd98b515252812938b24318818c2)] ?_
  decide +kernel

theorem step47373 : Forces 14 118 12 [1,6,0,0,10,0,4,8,11,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step47374 : Forces 14 118 12 [1,6,0,0,10,0,4,8,0,9,11,2,3] [] Required := by
  refine priced 10001 [(714,p 0xd94940a49c990628f2c518828c2),(357,p 0xa92940949c88e628b24418820c2),(358,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step25559 : Forces 14 118 11 [1,6,0,0,10,0,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47370⟩, step47371⟩, True.intro⟩, step47372⟩, True.intro⟩, True.intro⟩, step47373⟩, True.intro⟩, step47374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25560 : Forces 14 118 11 [1,6,0,0,0,10,4,8,0,9,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8a94940a49c4a4c44f2c418820c2),(333,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(333,p 0x366ad454a4a04a4e3cb24418820c2),(334,p 0x366ad45494a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step25561 : Forces 14 118 11 [1,6,0,0,0,0,4,8,10,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab49344f2c518828c2),(357,p 0xd98b5113cb24418820c2),(358,p 0xd98b5113cb24318818c2)] ?_
  decide +kernel

theorem step25562 : Forces 14 118 11 [1,6,0,0,0,0,4,8,0,9,10,2,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step13403 : Forces 14 118 10 [1,6,0,0,0,0,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25557⟩, step25558⟩, step25559⟩, step25560⟩, True.intro⟩, True.intro⟩, step25561⟩, True.intro⟩, step25562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13404 : Forces 14 118 10 [1,6,0,0,0,0,4,8,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step6348 : Forces 14 118 9 [1,6,0,0,0,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13398⟩, step13399⟩, step13400⟩, step13401⟩, True.intro⟩, True.intro⟩, step13402⟩, step13403⟩, step13404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13405 : Forces 14 118 10 [1,6,0,0,0,0,4,0,8,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step25563 : Forces 14 118 11 [1,6,9,0,0,0,4,0,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step25564 : Forces 14 118 11 [1,6,9,10,0,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step47375 : Forces 14 118 12 [1,6,9,0,10,0,4,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47376 : Forces 14 118 12 [1,6,9,11,10,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step47377 : Forces 14 118 12 [1,6,9,0,10,11,4,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step47378 : Forces 14 118 12 [1,6,9,0,10,0,4,11,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step85768 : Forces 14 118 13 [1,6,9,0,10,0,4,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85769 : Forces 14 118 13 [1,6,9,12,10,0,4,0,8,11,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step85770 : Forces 14 118 13 [1,6,9,0,10,12,4,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85771 : Forces 14 118 13 [1,6,9,0,10,0,4,12,8,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step85772 : Forces 14 118 13 [1,6,9,0,10,0,4,0,8,11,12,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x264a0e3c731458a41842082102),(556,p 0x992838f1cc5162106),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step47379 : Forces 14 118 12 [1,6,9,0,10,0,4,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85769⟩, True.intro⟩, step85770⟩, True.intro⟩, step85771⟩, True.intro⟩, True.intro⟩, step85772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47380 : Forces 14 118 12 [1,6,9,0,10,0,4,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25565 : Forces 14 118 11 [1,6,9,0,10,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47376⟩, True.intro⟩, step47377⟩, True.intro⟩, step47378⟩, True.intro⟩, step47379⟩, step47380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47381 : Forces 14 118 12 [1,6,9,0,0,10,4,0,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step47382 : Forces 14 118 12 [1,6,9,11,0,10,4,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0x36d9aa49529071283111ca40c51852882942),(1053,p 0x6d92949264a0e21061e2948),(526,p 0x5294)] ?_
  decide +kernel

theorem step85773 : Forces 14 118 13 [1,6,9,0,11,10,4,0,8,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step85774 : Forces 14 118 13 [1,6,9,12,11,10,4,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step85775 : Forces 14 118 13 [1,6,9,0,11,10,4,12,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step132453 : Forces 14 118 14 [1,6,9,0,11,10,4,0,8,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132454 : Forces 14 118 14 [1,6,9,13,11,10,4,0,8,12,0,2,3] [] Required := by
  refine priced 9999 [(526,p 0xd9ab50d5a4a948389418420a),(1053,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step132455 : Forces 14 118 14 [1,6,9,0,11,10,4,13,8,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step132456 : Forces 14 118 14 [1,6,9,0,11,10,4,0,8,12,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85776 : Forces 14 118 13 [1,6,9,0,11,10,4,0,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step132453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132455⟩, True.intro⟩, True.intro⟩, step132456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85777 : Forces 14 118 13 [1,6,9,0,11,10,4,0,8,0,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step47383 : Forces 14 118 12 [1,6,9,0,11,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step85773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85775⟩, True.intro⟩, step85776⟩, step85777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47384 : Forces 14 118 12 [1,6,9,0,0,10,4,11,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step85778 : Forces 14 118 13 [1,6,9,0,0,10,4,0,8,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85779 : Forces 14 118 13 [1,6,9,12,0,10,4,0,8,11,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0x1b356a1ab49529071283111ca40a51852882942),(385,p 0x6cd5a862d254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step132457 : Forces 14 118 14 [1,6,9,0,12,10,4,0,8,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132458 : Forces 14 118 14 [1,6,9,13,12,10,4,0,8,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step132459 : Forces 14 118 14 [1,6,9,0,12,10,4,13,8,11,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a478a41852082902),(1,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132460 : Forces 14 118 14 [1,6,9,0,12,10,4,0,8,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85780 : Forces 14 118 13 [1,6,9,0,12,10,4,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step132457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132459⟩, True.intro⟩, True.intro⟩, step132460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85781 : Forces 14 118 13 [1,6,9,0,0,10,4,12,8,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step85782 : Forces 14 118 13 [1,6,9,0,0,10,4,0,8,11,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step47385 : Forces 14 118 12 [1,6,9,0,0,10,4,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step85778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85779⟩, step85780⟩, True.intro⟩, True.intro⟩, step85781⟩, True.intro⟩, True.intro⟩, step85782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47386 : Forces 14 118 12 [1,6,9,0,0,10,4,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25566 : Forces 14 118 11 [1,6,9,0,0,10,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47382⟩, step47383⟩, True.intro⟩, True.intro⟩, step47384⟩, True.intro⟩, step47385⟩, step47386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25567 : Forces 14 118 11 [1,6,9,0,0,0,4,10,8,0,0,2,3] [] Required := by
  refine priced 10001 [(370,p 0x6db354914a40a51c9a278a41852082902),(371,p 0x6db314914a40a51c9a268a41852082902),(740,p 0x6d529491e6962106),(741,p 0x1954a5247962108)] ?_
  decide +kernel

theorem step25568 : Forces 14 118 11 [1,6,9,0,0,0,4,0,8,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c9a278a41852082902),(370,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step25569 : Forces 14 118 11 [1,6,9,0,0,0,4,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13406 : Forces 14 118 10 [1,6,9,0,0,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25564⟩, step25565⟩, step25566⟩, True.intro⟩, step25567⟩, True.intro⟩, step25568⟩, step25569⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
