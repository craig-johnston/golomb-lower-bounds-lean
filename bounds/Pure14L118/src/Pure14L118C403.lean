import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31574 : Forces 14 118 11 [1,3,0,6,9,0,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step31575 : Forces 14 118 11 [1,3,10,6,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step58044 : Forces 14 118 12 [1,3,0,6,9,10,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step58045 : Forces 14 118 12 [1,3,11,6,9,10,0,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step58046 : Forces 14 118 12 [1,3,0,6,9,10,11,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step58047 : Forces 14 118 12 [1,3,0,6,9,10,0,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step99426 : Forces 14 118 13 [1,3,0,6,9,10,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99427 : Forces 14 118 13 [1,3,12,6,9,10,0,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step140328 : Forces 14 118 14 [1,3,0,6,9,10,12,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140329 : Forces 14 118 14 [1,3,13,6,9,10,12,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step140330 : Forces 14 118 14 [1,3,0,6,9,10,12,8,13,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step140331 : Forces 14 118 14 [1,3,0,6,9,10,12,8,0,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99428 : Forces 14 118 13 [1,3,0,6,9,10,12,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step140328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140330⟩, True.intro⟩, step140331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99429 : Forces 14 118 13 [1,3,0,6,9,10,0,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step99430 : Forces 14 118 13 [1,3,0,6,9,10,0,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step58048 : Forces 14 118 12 [1,3,0,6,9,10,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99428⟩, True.intro⟩, step99429⟩, True.intro⟩, step99430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99431 : Forces 14 118 13 [1,3,0,6,9,10,0,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99432 : Forces 14 118 13 [1,3,12,6,9,10,0,8,0,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step140332 : Forces 14 118 14 [1,3,0,6,9,10,12,8,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140333 : Forces 14 118 14 [1,3,13,6,9,10,12,8,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step165219 : Forces 14 118 15 [1,3,0,6,9,10,12,8,13,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165220 : Forces 14 118 15 [1,3,14,6,9,10,12,8,13,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step165221 : Forces 14 118 15 [1,3,0,6,9,10,12,8,13,14,11,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step140334 : Forces 14 118 14 [1,3,0,6,9,10,12,8,13,0,11,5,2] [] Required := by
  refine splitGap ?_ step165219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140335 : Forces 14 118 14 [1,3,0,6,9,10,12,8,0,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step99433 : Forces 14 118 13 [1,3,0,6,9,10,12,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step140332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140334⟩, step140335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140336 : Forces 14 118 14 [1,3,0,6,9,10,0,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140337 : Forces 14 118 14 [1,3,13,6,9,10,0,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step165222 : Forces 14 118 15 [1,3,0,6,9,10,13,8,12,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165223 : Forces 14 118 15 [1,3,14,6,9,10,13,8,12,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step165224 : Forces 14 118 15 [1,3,0,6,9,10,13,8,12,14,11,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step140338 : Forces 14 118 14 [1,3,0,6,9,10,13,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step165222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140339 : Forces 14 118 14 [1,3,0,6,9,10,0,8,12,13,11,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step99434 : Forces 14 118 13 [1,3,0,6,9,10,0,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step140336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140338⟩, True.intro⟩, True.intro⟩, step140339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140340 : Forces 14 118 14 [1,3,0,6,9,10,0,8,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step140341 : Forces 14 118 14 [1,3,13,6,9,10,0,8,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140342 : Forces 14 118 14 [1,3,0,6,9,10,13,8,0,12,11,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step140343 : Forces 14 118 14 [1,3,0,6,9,10,0,8,13,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step99435 : Forces 14 118 13 [1,3,0,6,9,10,0,8,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step140340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140342⟩, True.intro⟩, step140343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58049 : Forces 14 118 12 [1,3,0,6,9,10,0,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step99431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99433⟩, True.intro⟩, step99434⟩, step99435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31576 : Forces 14 118 11 [1,3,0,6,9,10,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58046⟩, True.intro⟩, step58047⟩, step58048⟩, step58049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58050 : Forces 14 118 12 [1,3,0,6,9,0,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step58051 : Forces 14 118 12 [1,3,11,6,9,0,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step99436 : Forces 14 118 13 [1,3,0,6,9,11,10,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step99437 : Forces 14 118 13 [1,3,12,6,9,11,10,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99438 : Forces 14 118 13 [1,3,0,6,9,11,10,8,12,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step140344 : Forces 14 118 14 [1,3,0,6,9,11,10,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140345 : Forces 14 118 14 [1,3,13,6,9,11,10,8,0,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step140346 : Forces 14 118 14 [1,3,0,6,9,11,10,8,13,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140347 : Forces 14 118 14 [1,3,0,6,9,11,10,8,0,12,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step99439 : Forces 14 118 13 [1,3,0,6,9,11,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step140344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140346⟩, True.intro⟩, step140347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140348 : Forces 14 118 14 [1,3,0,6,9,11,10,8,0,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140349 : Forces 14 118 14 [1,3,13,6,9,11,10,8,0,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step140350 : Forces 14 118 14 [1,3,0,6,9,11,10,8,13,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140351 : Forces 14 118 14 [1,3,0,6,9,11,10,8,0,13,12,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step99440 : Forces 14 118 13 [1,3,0,6,9,11,10,8,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step140348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140350⟩, step140351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58052 : Forces 14 118 12 [1,3,0,6,9,11,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99438⟩, step99439⟩, step99440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99441 : Forces 14 118 13 [1,3,0,6,9,0,10,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99442 : Forces 14 118 13 [1,3,12,6,9,0,10,8,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step140352 : Forces 14 118 14 [1,3,0,6,9,12,10,8,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step140353 : Forces 14 118 14 [1,3,13,6,9,12,10,8,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step140354 : Forces 14 118 14 [1,3,0,6,9,12,10,8,11,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step140355 : Forces 14 118 14 [1,3,0,6,9,12,10,8,11,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step99443 : Forces 14 118 13 [1,3,0,6,9,12,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step140352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140354⟩, step140355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140356 : Forces 14 118 14 [1,3,0,6,9,0,10,8,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140357 : Forces 14 118 14 [1,3,13,6,9,0,10,8,11,12,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140358 : Forces 14 118 14 [1,3,0,6,9,13,10,8,11,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step140359 : Forces 14 118 14 [1,3,0,6,9,0,10,8,11,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step99444 : Forces 14 118 13 [1,3,0,6,9,0,10,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step140356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140357⟩, True.intro⟩, True.intro⟩, step140358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99445 : Forces 14 118 13 [1,3,0,6,9,0,10,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58053 : Forces 14 118 12 [1,3,0,6,9,0,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step99441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99442⟩, True.intro⟩, True.intro⟩, step99443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99444⟩, step99445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99446 : Forces 14 118 13 [1,3,0,6,9,0,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99447 : Forces 14 118 13 [1,3,12,6,9,0,10,8,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step140360 : Forces 14 118 14 [1,3,0,6,9,12,10,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140361 : Forces 14 118 14 [1,3,13,6,9,12,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step140362 : Forces 14 118 14 [1,3,0,6,9,12,10,8,13,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140363 : Forces 14 118 14 [1,3,0,6,9,12,10,8,0,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step99448 : Forces 14 118 13 [1,3,0,6,9,12,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step140360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140362⟩, True.intro⟩, step140363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140364 : Forces 14 118 14 [1,3,0,6,9,0,10,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140365 : Forces 14 118 14 [1,3,13,6,9,0,10,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140366 : Forces 14 118 14 [1,3,0,6,9,13,10,8,12,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step140367 : Forces 14 118 14 [1,3,0,6,9,0,10,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step99449 : Forces 14 118 13 [1,3,0,6,9,0,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step140364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140365⟩, True.intro⟩, True.intro⟩, step140366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140368 : Forces 14 118 14 [1,3,0,6,9,0,10,8,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140369 : Forces 14 118 14 [1,3,13,6,9,0,10,8,0,11,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step140370 : Forces 14 118 14 [1,3,0,6,9,13,10,8,0,11,12,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step140371 : Forces 14 118 14 [1,3,0,6,9,0,10,8,13,11,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99450 : Forces 14 118 13 [1,3,0,6,9,0,10,8,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step140368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140369⟩, True.intro⟩, True.intro⟩, step140370⟩, True.intro⟩, True.intro⟩, step140371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58054 : Forces 14 118 12 [1,3,0,6,9,0,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99447⟩, True.intro⟩, True.intro⟩, step99448⟩, True.intro⟩, True.intro⟩, step99449⟩, True.intro⟩, step99450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58055 : Forces 14 118 12 [1,3,0,6,9,0,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31577 : Forces 14 118 11 [1,3,0,6,9,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58051⟩, True.intro⟩, True.intro⟩, step58052⟩, True.intro⟩, True.intro⟩, step58053⟩, step58054⟩, step58055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58056 : Forces 14 118 12 [1,3,0,6,9,0,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step58057 : Forces 14 118 12 [1,3,11,6,9,0,0,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step58058 : Forces 14 118 12 [1,3,0,6,9,11,0,8,10,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step99451 : Forces 14 118 13 [1,3,0,6,9,0,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99452 : Forces 14 118 13 [1,3,12,6,9,0,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step140372 : Forces 14 118 14 [1,3,0,6,9,12,11,8,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step140373 : Forces 14 118 14 [1,3,13,6,9,12,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140374 : Forces 14 118 14 [1,3,0,6,9,12,11,8,10,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step140375 : Forces 14 118 14 [1,3,0,6,9,12,11,8,10,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step99453 : Forces 14 118 13 [1,3,0,6,9,12,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step140372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140374⟩, step140375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140376 : Forces 14 118 14 [1,3,0,6,9,0,11,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140377 : Forces 14 118 14 [1,3,13,6,9,0,11,8,10,12,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step140378 : Forces 14 118 14 [1,3,0,6,9,13,11,8,10,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step140379 : Forces 14 118 14 [1,3,0,6,9,0,11,8,10,12,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step99454 : Forces 14 118 13 [1,3,0,6,9,0,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step140376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140377⟩, True.intro⟩, True.intro⟩, step140378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99455 : Forces 14 118 13 [1,3,0,6,9,0,11,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58059 : Forces 14 118 12 [1,3,0,6,9,0,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step99451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99452⟩, True.intro⟩, True.intro⟩, step99453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99454⟩, step99455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58060 : Forces 14 118 12 [1,3,0,6,9,0,0,8,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58061 : Forces 14 118 12 [1,3,0,6,9,0,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31578 : Forces 14 118 11 [1,3,0,6,9,0,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58057⟩, True.intro⟩, True.intro⟩, step58058⟩, step58059⟩, True.intro⟩, True.intro⟩, step58060⟩, step58061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58062 : Forces 14 118 12 [1,3,0,6,9,0,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58063 : Forces 14 118 12 [1,3,11,6,9,0,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step99456 : Forces 14 118 13 [1,3,0,6,9,11,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99457 : Forces 14 118 13 [1,3,12,6,9,11,0,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step99458 : Forces 14 118 13 [1,3,0,6,9,11,12,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step99459 : Forces 14 118 13 [1,3,0,6,9,11,0,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step140380 : Forces 14 118 14 [1,3,0,6,9,11,0,8,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step140381 : Forces 14 118 14 [1,3,13,6,9,11,0,8,0,10,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step165225 : Forces 14 118 15 [1,3,0,6,9,11,13,8,0,10,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step165226 : Forces 14 118 15 [1,3,14,6,9,11,13,8,0,10,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step165227 : Forces 14 118 15 [1,3,0,6,9,11,13,8,14,10,12,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140382 : Forces 14 118 14 [1,3,0,6,9,11,13,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step165225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140383 : Forces 14 118 14 [1,3,0,6,9,11,0,8,13,10,12,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730839441c834618830c2)] ?_
  decide +kernel

theorem step99460 : Forces 14 118 13 [1,3,0,6,9,11,0,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step140380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140382⟩, True.intro⟩, step140383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58064 : Forces 14 118 12 [1,3,0,6,9,11,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step99456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99458⟩, True.intro⟩, step99459⟩, True.intro⟩, step99460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99461 : Forces 14 118 13 [1,3,0,6,9,0,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99462 : Forces 14 118 13 [1,3,12,6,9,0,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step140384 : Forces 14 118 14 [1,3,0,6,9,12,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140385 : Forces 14 118 14 [1,3,13,6,9,12,11,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140386 : Forces 14 118 14 [1,3,0,6,9,12,11,8,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step140387 : Forces 14 118 14 [1,3,0,6,9,12,11,8,0,10,13,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step99463 : Forces 14 118 13 [1,3,0,6,9,12,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step140384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140386⟩, True.intro⟩, step140387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99464 : Forces 14 118 13 [1,3,0,6,9,0,11,8,12,10,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step99465 : Forces 14 118 13 [1,3,0,6,9,0,11,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58065 : Forces 14 118 12 [1,3,0,6,9,0,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step99461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99462⟩, True.intro⟩, True.intro⟩, step99463⟩, True.intro⟩, True.intro⟩, step99464⟩, True.intro⟩, step99465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58066 : Forces 14 118 12 [1,3,0,6,9,0,0,8,11,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step99466 : Forces 14 118 13 [1,3,0,6,9,0,0,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step99467 : Forces 14 118 13 [1,3,12,6,9,0,0,8,0,10,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99468 : Forces 14 118 13 [1,3,0,6,9,12,0,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step140388 : Forces 14 118 14 [1,3,0,6,9,0,12,8,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140389 : Forces 14 118 14 [1,3,13,6,9,0,12,8,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140390 : Forces 14 118 14 [1,3,0,6,9,13,12,8,0,10,11,5,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step140391 : Forces 14 118 14 [1,3,0,6,9,0,12,8,13,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step99469 : Forces 14 118 13 [1,3,0,6,9,0,12,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step140388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140389⟩, True.intro⟩, True.intro⟩, step140390⟩, True.intro⟩, True.intro⟩, step140391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99470 : Forces 14 118 13 [1,3,0,6,9,0,0,8,12,10,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step58067 : Forces 14 118 12 [1,3,0,6,9,0,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step99466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99467⟩, True.intro⟩, True.intro⟩, step99468⟩, step99469⟩, True.intro⟩, step99470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31579 : Forces 14 118 11 [1,3,0,6,9,0,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58063⟩, True.intro⟩, True.intro⟩, step58064⟩, step58065⟩, True.intro⟩, step58066⟩, True.intro⟩, step58067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31580 : Forces 14 118 11 [1,3,0,6,9,0,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step17282 : Forces 14 118 10 [1,3,0,6,9,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31575⟩, True.intro⟩, True.intro⟩, step31576⟩, step31577⟩, True.intro⟩, step31578⟩, step31579⟩, step31580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31581 : Forces 14 118 11 [1,3,0,6,0,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step31582 : Forces 14 118 11 [1,3,10,6,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step58068 : Forces 14 118 12 [1,3,0,6,10,9,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step58069 : Forces 14 118 12 [1,3,11,6,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step58070 : Forces 14 118 12 [1,3,0,6,10,9,11,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step58071 : Forces 14 118 12 [1,3,0,6,10,9,0,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step99471 : Forces 14 118 13 [1,3,0,6,10,9,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99472 : Forces 14 118 13 [1,3,12,6,10,9,0,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step140392 : Forces 14 118 14 [1,3,0,6,10,9,12,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140393 : Forces 14 118 14 [1,3,13,6,10,9,12,8,0,11,0,5,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step140394 : Forces 14 118 14 [1,3,0,6,10,9,12,8,13,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140395 : Forces 14 118 14 [1,3,0,6,10,9,12,8,0,11,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99473 : Forces 14 118 13 [1,3,0,6,10,9,12,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step140392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140394⟩, True.intro⟩, step140395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99474 : Forces 14 118 13 [1,3,0,6,10,9,0,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step99475 : Forces 14 118 13 [1,3,0,6,10,9,0,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step58072 : Forces 14 118 12 [1,3,0,6,10,9,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99473⟩, True.intro⟩, step99474⟩, True.intro⟩, step99475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58073 : Forces 14 118 12 [1,3,0,6,10,9,0,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31583 : Forces 14 118 11 [1,3,0,6,10,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58070⟩, True.intro⟩, step58071⟩, step58072⟩, step58073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58074 : Forces 14 118 12 [1,3,0,6,0,9,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step58075 : Forces 14 118 12 [1,3,11,6,0,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x1b55325281a2948),(1428,p 0x6d54c94a0314a),(1429,p 0x5d54c94a0314a)] ?_
  decide +kernel

theorem step99476 : Forces 14 118 13 [1,3,0,6,11,9,10,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step99477 : Forces 14 118 13 [1,3,12,6,11,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99478 : Forces 14 118 13 [1,3,0,6,11,9,10,8,12,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step140396 : Forces 14 118 14 [1,3,0,6,11,9,10,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140397 : Forces 14 118 14 [1,3,13,6,11,9,10,8,0,12,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step140398 : Forces 14 118 14 [1,3,0,6,11,9,10,8,13,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step140399 : Forces 14 118 14 [1,3,0,6,11,9,10,8,0,12,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step99479 : Forces 14 118 13 [1,3,0,6,11,9,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step140396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140398⟩, True.intro⟩, step140399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99480 : Forces 14 118 13 [1,3,0,6,11,9,10,8,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58076 : Forces 14 118 12 [1,3,0,6,11,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99478⟩, step99479⟩, step99480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58077 : Forces 14 118 12 [1,3,0,6,0,9,10,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step99481 : Forces 14 118 13 [1,3,0,6,0,9,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99482 : Forces 14 118 13 [1,3,12,6,0,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99483 : Forces 14 118 13 [1,3,0,6,12,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140400 : Forces 14 118 14 [1,3,0,6,0,9,10,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140401 : Forces 14 118 14 [1,3,13,6,0,9,10,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step140402 : Forces 14 118 14 [1,3,0,6,13,9,10,8,12,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step140403 : Forces 14 118 14 [1,3,0,6,0,9,10,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step99484 : Forces 14 118 13 [1,3,0,6,0,9,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step140400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140401⟩, True.intro⟩, step140402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99485 : Forces 14 118 13 [1,3,0,6,0,9,10,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58078 : Forces 14 118 12 [1,3,0,6,0,9,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99482⟩, True.intro⟩, step99483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99484⟩, True.intro⟩, step99485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58079 : Forces 14 118 12 [1,3,0,6,0,9,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31584 : Forces 14 118 11 [1,3,0,6,0,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58075⟩, True.intro⟩, step58076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58077⟩, step58078⟩, step58079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58080 : Forces 14 118 12 [1,3,0,6,0,9,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step58081 : Forces 14 118 12 [1,3,11,6,0,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step99486 : Forces 14 118 13 [1,3,0,6,11,9,0,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step99487 : Forces 14 118 13 [1,3,12,6,11,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99488 : Forces 14 118 13 [1,3,0,6,11,9,12,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step99489 : Forces 14 118 13 [1,3,0,6,11,9,0,8,10,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step99490 : Forces 14 118 13 [1,3,0,6,11,9,0,8,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58082 : Forces 14 118 12 [1,3,0,6,11,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step99486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99488⟩, True.intro⟩, True.intro⟩, step99489⟩, step99490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99491 : Forces 14 118 13 [1,3,0,6,0,9,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99492 : Forces 14 118 13 [1,3,12,6,0,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99493 : Forces 14 118 13 [1,3,0,6,12,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140404 : Forces 14 118 14 [1,3,0,6,0,9,11,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140405 : Forces 14 118 14 [1,3,13,6,0,9,11,8,10,12,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step140406 : Forces 14 118 14 [1,3,0,6,13,9,11,8,10,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step140407 : Forces 14 118 14 [1,3,0,6,0,9,11,8,10,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99494 : Forces 14 118 13 [1,3,0,6,0,9,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step140404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140405⟩, True.intro⟩, step140406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99495 : Forces 14 118 13 [1,3,0,6,0,9,11,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58083 : Forces 14 118 12 [1,3,0,6,0,9,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step99491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99492⟩, True.intro⟩, step99493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99494⟩, step99495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99496 : Forces 14 118 13 [1,3,0,6,0,9,0,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99497 : Forces 14 118 13 [1,3,12,6,0,9,0,8,10,11,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step99498 : Forces 14 118 13 [1,3,0,6,12,9,0,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99499 : Forces 14 118 13 [1,3,0,6,0,9,12,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99500 : Forces 14 118 13 [1,3,0,6,0,9,0,8,10,11,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58084 : Forces 14 118 12 [1,3,0,6,0,9,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step99496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99497⟩, True.intro⟩, step99498⟩, True.intro⟩, step99499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58085 : Forces 14 118 12 [1,3,0,6,0,9,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31585 : Forces 14 118 11 [1,3,0,6,0,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58081⟩, True.intro⟩, step58082⟩, True.intro⟩, step58083⟩, True.intro⟩, True.intro⟩, step58084⟩, step58085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58086 : Forces 14 118 12 [1,3,0,6,0,9,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step58087 : Forces 14 118 12 [1,3,11,6,0,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step99501 : Forces 14 118 13 [1,3,0,6,11,9,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99502 : Forces 14 118 13 [1,3,12,6,11,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step99503 : Forces 14 118 13 [1,3,0,6,11,9,12,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step99504 : Forces 14 118 13 [1,3,0,6,11,9,0,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step99505 : Forces 14 118 13 [1,3,0,6,11,9,0,8,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58088 : Forces 14 118 12 [1,3,0,6,11,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step99501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99503⟩, True.intro⟩, step99504⟩, True.intro⟩, step99505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99506 : Forces 14 118 13 [1,3,0,6,0,9,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99507 : Forces 14 118 13 [1,3,12,6,0,9,11,8,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e3148),(1,p 0x1b2d6a2a525025271e3148)] ?_
  decide +kernel

theorem step140408 : Forces 14 118 14 [1,3,0,6,12,9,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140409 : Forces 14 118 14 [1,3,13,6,12,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140410 : Forces 14 118 14 [1,3,0,6,12,9,11,8,13,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140411 : Forces 14 118 14 [1,3,0,6,12,9,11,8,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99508 : Forces 14 118 13 [1,3,0,6,12,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step140408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140410⟩, True.intro⟩, step140411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99509 : Forces 14 118 13 [1,3,0,6,0,9,11,8,12,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99510 : Forces 14 118 13 [1,3,0,6,0,9,11,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58089 : Forces 14 118 12 [1,3,0,6,0,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step99506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99507⟩, True.intro⟩, step99508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99509⟩, True.intro⟩, step99510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99511 : Forces 14 118 13 [1,3,0,6,0,9,0,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99512 : Forces 14 118 13 [1,3,12,6,0,9,0,8,11,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step99513 : Forces 14 118 13 [1,3,0,6,12,9,0,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99514 : Forces 14 118 13 [1,3,0,6,0,9,12,8,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99515 : Forces 14 118 13 [1,3,0,6,0,9,0,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58090 : Forces 14 118 12 [1,3,0,6,0,9,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step99511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99512⟩, True.intro⟩, step99513⟩, True.intro⟩, step99514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99516 : Forces 14 118 13 [1,3,0,6,0,9,0,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99517 : Forces 14 118 13 [1,3,12,6,0,9,0,8,0,10,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99518 : Forces 14 118 13 [1,3,0,6,12,9,0,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step99519 : Forces 14 118 13 [1,3,0,6,0,9,12,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step99520 : Forces 14 118 13 [1,3,0,6,0,9,0,8,12,10,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58091 : Forces 14 118 12 [1,3,0,6,0,9,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step99516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99517⟩, True.intro⟩, step99518⟩, True.intro⟩, step99519⟩, True.intro⟩, step99520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31586 : Forces 14 118 11 [1,3,0,6,0,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58087⟩, True.intro⟩, step58088⟩, True.intro⟩, step58089⟩, True.intro⟩, step58090⟩, True.intro⟩, step58091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58092 : Forces 14 118 12 [1,3,0,6,0,9,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step58093 : Forces 14 118 12 [1,3,11,6,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step58094 : Forces 14 118 12 [1,3,0,6,11,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step99521 : Forces 14 118 13 [1,3,0,6,0,9,11,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99522 : Forces 14 118 13 [1,3,12,6,0,9,11,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140412 : Forces 14 118 14 [1,3,0,6,12,9,11,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140413 : Forces 14 118 14 [1,3,13,6,12,9,11,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140414 : Forces 14 118 14 [1,3,0,6,12,9,11,8,13,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140415 : Forces 14 118 14 [1,3,0,6,12,9,11,8,0,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step99523 : Forces 14 118 13 [1,3,0,6,12,9,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step140412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140414⟩, step140415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99524 : Forces 14 118 13 [1,3,0,6,0,9,11,8,12,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step140416 : Forces 14 118 14 [1,3,0,6,0,9,11,8,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step140417 : Forces 14 118 14 [1,3,13,6,0,9,11,8,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140418 : Forces 14 118 14 [1,3,0,6,13,9,11,8,0,12,10,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step165228 : Forces 14 118 15 [1,3,0,6,0,9,11,8,13,12,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step165229 : Forces 14 118 15 [1,3,14,6,0,9,11,8,13,12,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165230 : Forces 14 118 15 [1,3,0,6,14,9,11,8,13,12,10,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step140419 : Forces 14 118 14 [1,3,0,6,0,9,11,8,13,12,10,5,2] [] Required := by
  refine splitGap ?_ step165228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165229⟩, True.intro⟩, step165230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99525 : Forces 14 118 13 [1,3,0,6,0,9,11,8,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step140416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140417⟩, True.intro⟩, step140418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58095 : Forces 14 118 12 [1,3,0,6,0,9,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step99521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99522⟩, True.intro⟩, step99523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99524⟩, step99525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99526 : Forces 14 118 13 [1,3,0,6,0,9,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99527 : Forces 14 118 13 [1,3,12,6,0,9,0,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140420 : Forces 14 118 14 [1,3,0,6,12,9,0,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140421 : Forces 14 118 14 [1,3,13,6,12,9,0,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140422 : Forces 14 118 14 [1,3,0,6,12,9,13,8,11,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step165231 : Forces 14 118 15 [1,3,0,6,12,9,0,8,11,13,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step165232 : Forces 14 118 15 [1,3,14,6,12,9,0,8,11,13,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165233 : Forces 14 118 15 [1,3,0,6,12,9,14,8,11,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step140423 : Forces 14 118 14 [1,3,0,6,12,9,0,8,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step165231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99528 : Forces 14 118 13 [1,3,0,6,12,9,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step140420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140422⟩, True.intro⟩, True.intro⟩, step140423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140424 : Forces 14 118 14 [1,3,0,6,0,9,12,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140425 : Forces 14 118 14 [1,3,13,6,0,9,12,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140426 : Forces 14 118 14 [1,3,0,6,13,9,12,8,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step165234 : Forces 14 118 15 [1,3,0,6,0,9,12,8,11,13,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step165235 : Forces 14 118 15 [1,3,14,6,0,9,12,8,11,13,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165236 : Forces 14 118 15 [1,3,0,6,14,9,12,8,11,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step140427 : Forces 14 118 14 [1,3,0,6,0,9,12,8,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step165234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165235⟩, True.intro⟩, step165236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99529 : Forces 14 118 13 [1,3,0,6,0,9,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step140424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140425⟩, True.intro⟩, step140426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140428 : Forces 14 118 14 [1,3,0,6,0,9,0,8,11,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step140429 : Forces 14 118 14 [1,3,13,6,0,9,0,8,11,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140430 : Forces 14 118 14 [1,3,0,6,13,9,0,8,11,12,10,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step140431 : Forces 14 118 14 [1,3,0,6,0,9,13,8,11,12,10,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step99530 : Forces 14 118 13 [1,3,0,6,0,9,0,8,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step140428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140429⟩, True.intro⟩, step140430⟩, True.intro⟩, step140431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58096 : Forces 14 118 12 [1,3,0,6,0,9,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step99526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99527⟩, True.intro⟩, step99528⟩, True.intro⟩, step99529⟩, True.intro⟩, True.intro⟩, step99530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99531 : Forces 14 118 13 [1,3,0,6,0,9,0,8,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99532 : Forces 14 118 13 [1,3,12,6,0,9,0,8,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step99533 : Forces 14 118 13 [1,3,0,6,12,9,0,8,0,11,10,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step99534 : Forces 14 118 13 [1,3,0,6,0,9,12,8,0,11,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step140432 : Forces 14 118 14 [1,3,0,6,0,9,0,8,12,11,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step140433 : Forces 14 118 14 [1,3,13,6,0,9,0,8,12,11,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140434 : Forces 14 118 14 [1,3,0,6,13,9,0,8,12,11,10,5,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step140435 : Forces 14 118 14 [1,3,0,6,0,9,13,8,12,11,10,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step99535 : Forces 14 118 13 [1,3,0,6,0,9,0,8,12,11,10,5,2] [] Required := by
  refine splitGap ?_ step140432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140433⟩, True.intro⟩, step140434⟩, True.intro⟩, step140435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58097 : Forces 14 118 12 [1,3,0,6,0,9,0,8,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step99531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99532⟩, True.intro⟩, step99533⟩, True.intro⟩, step99534⟩, True.intro⟩, step99535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31587 : Forces 14 118 11 [1,3,0,6,0,9,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step58092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58093⟩, True.intro⟩, step58094⟩, True.intro⟩, step58095⟩, True.intro⟩, step58096⟩, step58097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17283 : Forces 14 118 10 [1,3,0,6,0,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31582⟩, True.intro⟩, step31583⟩, True.intro⟩, step31584⟩, True.intro⟩, step31585⟩, step31586⟩, step31587⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
