import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29504 : Forces 14 118 11 [1,3,0,0,7,0,9,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step29505 : Forces 14 118 11 [1,3,10,0,7,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step54376 : Forces 14 118 12 [1,3,0,10,7,0,9,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step54377 : Forces 14 118 12 [1,3,11,10,7,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step54378 : Forces 14 118 12 [1,3,0,10,7,11,9,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xdb6c96940a49c4a4c2c518828c2),(555,p 0xdb6b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step94285 : Forces 14 118 13 [1,3,0,10,7,0,9,5,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step94286 : Forces 14 118 13 [1,3,12,10,7,0,9,5,11,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step94287 : Forces 14 118 13 [1,3,0,10,7,12,9,5,11,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step94288 : Forces 14 118 13 [1,3,0,10,7,0,9,5,11,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step136807 : Forces 14 118 14 [1,3,0,10,7,0,9,5,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136808 : Forces 14 118 14 [1,3,13,10,7,0,9,5,11,0,12,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step136809 : Forces 14 118 14 [1,3,0,10,7,13,9,5,11,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step136810 : Forces 14 118 14 [1,3,0,10,7,0,9,5,11,13,12,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step94289 : Forces 14 118 13 [1,3,0,10,7,0,9,5,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step136807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136808⟩, True.intro⟩, True.intro⟩, step136809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54379 : Forces 14 118 12 [1,3,0,10,7,0,9,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step94285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94286⟩, True.intro⟩, True.intro⟩, step94287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94288⟩, step94289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94290 : Forces 14 118 13 [1,3,0,10,7,0,9,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94291 : Forces 14 118 13 [1,3,12,10,7,0,9,5,0,11,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step94292 : Forces 14 118 13 [1,3,0,10,7,12,9,5,0,11,0,6,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step94293 : Forces 14 118 13 [1,3,0,10,7,0,9,5,12,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step136811 : Forces 14 118 14 [1,3,0,10,7,0,9,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136812 : Forces 14 118 14 [1,3,13,10,7,0,9,5,0,11,12,6,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step136813 : Forces 14 118 14 [1,3,0,10,7,13,9,5,0,11,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step136814 : Forces 14 118 14 [1,3,0,10,7,0,9,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94294 : Forces 14 118 13 [1,3,0,10,7,0,9,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136812⟩, True.intro⟩, True.intro⟩, step136813⟩, True.intro⟩, True.intro⟩, step136814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54380 : Forces 14 118 12 [1,3,0,10,7,0,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94291⟩, True.intro⟩, True.intro⟩, step94292⟩, True.intro⟩, True.intro⟩, step94293⟩, True.intro⟩, step94294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54381 : Forces 14 118 12 [1,3,0,10,7,0,9,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29506 : Forces 14 118 11 [1,3,0,10,7,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54377⟩, True.intro⟩, True.intro⟩, step54378⟩, True.intro⟩, True.intro⟩, step54379⟩, step54380⟩, step54381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54382 : Forces 14 118 12 [1,3,0,0,7,10,9,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step54383 : Forces 14 118 12 [1,3,11,0,7,10,9,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step54384 : Forces 14 118 12 [1,3,0,11,7,10,9,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xdb6c96940a49c4a4c2c518828c2),(555,p 0xdb6b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step54385 : Forces 14 118 12 [1,3,0,0,7,10,9,5,11,0,0,6,2] [] Required := by
  refine priced 10001 [(233,p 0x36d9aa48d5206a8e294614a29344718838c2),(232,p 0x36d9aa48d5205a8e294614a29134618830c2),(465,p 0x6d5294914a40b1c318818c2),(698,p 0xd94a50b1c318818c2)] ?_
  decide +kernel

theorem step94295 : Forces 14 118 13 [1,3,0,0,7,10,9,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step136815 : Forces 14 118 14 [1,3,12,0,7,10,9,5,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step136816 : Forces 14 118 14 [1,3,12,13,7,10,9,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step136817 : Forces 14 118 14 [1,3,12,0,7,10,9,5,13,11,0,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step136818 : Forces 14 118 14 [1,3,12,0,7,10,9,5,0,11,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step94296 : Forces 14 118 13 [1,3,12,0,7,10,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step136815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136817⟩, True.intro⟩, step136818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94297 : Forces 14 118 13 [1,3,0,12,7,10,9,5,0,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step94298 : Forces 14 118 13 [1,3,0,0,7,10,9,5,12,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step94299 : Forces 14 118 13 [1,3,0,0,7,10,9,5,0,11,12,6,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step54386 : Forces 14 118 12 [1,3,0,0,7,10,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94296⟩, step94297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94298⟩, True.intro⟩, step94299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54387 : Forces 14 118 12 [1,3,0,0,7,10,9,5,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step29507 : Forces 14 118 11 [1,3,0,0,7,10,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54383⟩, step54384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54385⟩, step54386⟩, step54387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54388 : Forces 14 118 12 [1,3,0,0,7,0,9,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step54389 : Forces 14 118 12 [1,3,11,0,7,0,9,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step94300 : Forces 14 118 13 [1,3,0,11,7,0,9,5,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step94301 : Forces 14 118 13 [1,3,12,11,7,0,9,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94302 : Forces 14 118 13 [1,3,0,11,7,12,9,5,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step94303 : Forces 14 118 13 [1,3,0,11,7,0,9,5,10,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step94304 : Forces 14 118 13 [1,3,0,11,7,0,9,5,10,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54390 : Forces 14 118 12 [1,3,0,11,7,0,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step94300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94301⟩, True.intro⟩, True.intro⟩, step94302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94303⟩, step94304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54391 : Forces 14 118 12 [1,3,0,0,7,11,9,5,10,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step94305 : Forces 14 118 13 [1,3,0,0,7,0,9,5,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step94306 : Forces 14 118 13 [1,3,12,0,7,0,9,5,10,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94307 : Forces 14 118 13 [1,3,0,12,7,0,9,5,10,11,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step94308 : Forces 14 118 13 [1,3,0,0,7,12,9,5,10,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step94309 : Forces 14 118 13 [1,3,0,0,7,0,9,5,10,11,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step54392 : Forces 14 118 12 [1,3,0,0,7,0,9,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step94305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94306⟩, step94307⟩, True.intro⟩, step94308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94310 : Forces 14 118 13 [1,3,0,0,7,0,9,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step94311 : Forces 14 118 13 [1,3,12,0,7,0,9,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94312 : Forces 14 118 13 [1,3,0,12,7,0,9,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94313 : Forces 14 118 13 [1,3,0,0,7,12,9,5,10,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94314 : Forces 14 118 13 [1,3,0,0,7,0,9,5,10,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step54393 : Forces 14 118 12 [1,3,0,0,7,0,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step94310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94311⟩, step94312⟩, True.intro⟩, step94313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29508 : Forces 14 118 11 [1,3,0,0,7,0,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54389⟩, step54390⟩, True.intro⟩, step54391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54392⟩, step54393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54394 : Forces 14 118 12 [1,3,0,0,7,0,9,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54395 : Forces 14 118 12 [1,3,11,0,7,0,9,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step94315 : Forces 14 118 13 [1,3,0,11,7,0,9,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94316 : Forces 14 118 13 [1,3,12,11,7,0,9,5,0,10,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step136819 : Forces 14 118 14 [1,3,0,11,7,12,9,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136820 : Forces 14 118 14 [1,3,13,11,7,12,9,5,0,10,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step136821 : Forces 14 118 14 [1,3,0,11,7,12,9,5,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step136822 : Forces 14 118 14 [1,3,0,11,7,12,9,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94317 : Forces 14 118 13 [1,3,0,11,7,12,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136821⟩, True.intro⟩, step136822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94318 : Forces 14 118 13 [1,3,0,11,7,0,9,5,12,10,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step94319 : Forces 14 118 13 [1,3,0,11,7,0,9,5,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54396 : Forces 14 118 12 [1,3,0,11,7,0,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94316⟩, True.intro⟩, True.intro⟩, step94317⟩, True.intro⟩, True.intro⟩, step94318⟩, True.intro⟩, step94319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94320 : Forces 14 118 13 [1,3,0,0,7,11,9,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step136823 : Forces 14 118 14 [1,3,12,0,7,11,9,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step136824 : Forces 14 118 14 [1,3,12,13,7,11,9,5,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step136825 : Forces 14 118 14 [1,3,12,0,7,11,9,5,13,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step136826 : Forces 14 118 14 [1,3,12,0,7,11,9,5,0,10,13,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step94321 : Forces 14 118 13 [1,3,12,0,7,11,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136825⟩, True.intro⟩, step136826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136827 : Forces 14 118 14 [1,3,0,12,7,11,9,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136828 : Forces 14 118 14 [1,3,13,12,7,11,9,5,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step136829 : Forces 14 118 14 [1,3,0,12,7,11,9,5,13,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step136830 : Forces 14 118 14 [1,3,0,12,7,11,9,5,0,10,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94322 : Forces 14 118 13 [1,3,0,12,7,11,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136829⟩, True.intro⟩, step136830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94323 : Forces 14 118 13 [1,3,0,0,7,11,9,5,12,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step94324 : Forces 14 118 13 [1,3,0,0,7,11,9,5,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54397 : Forces 14 118 12 [1,3,0,0,7,11,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94321⟩, step94322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94323⟩, True.intro⟩, step94324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94325 : Forces 14 118 13 [1,3,0,0,7,0,9,5,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step94326 : Forces 14 118 13 [1,3,12,0,7,0,9,5,11,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step94327 : Forces 14 118 13 [1,3,0,12,7,0,9,5,11,10,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step94328 : Forces 14 118 13 [1,3,0,0,7,12,9,5,11,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step94329 : Forces 14 118 13 [1,3,0,0,7,0,9,5,11,10,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step54398 : Forces 14 118 12 [1,3,0,0,7,0,9,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step94325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94326⟩, step94327⟩, True.intro⟩, step94328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94330 : Forces 14 118 13 [1,3,0,0,7,0,9,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step136831 : Forces 14 118 14 [1,3,12,0,7,0,9,5,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step136832 : Forces 14 118 14 [1,3,12,13,7,0,9,5,0,10,11,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step136833 : Forces 14 118 14 [1,3,12,0,7,13,9,5,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step136834 : Forces 14 118 14 [1,3,12,0,7,0,9,5,13,10,11,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step94331 : Forces 14 118 13 [1,3,12,0,7,0,9,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step136831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136832⟩, True.intro⟩, step136833⟩, True.intro⟩, True.intro⟩, step136834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94332 : Forces 14 118 13 [1,3,0,12,7,0,9,5,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94333 : Forces 14 118 13 [1,3,0,0,7,12,9,5,0,10,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94334 : Forces 14 118 13 [1,3,0,0,7,0,9,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54399 : Forces 14 118 12 [1,3,0,0,7,0,9,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step94330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94331⟩, step94332⟩, True.intro⟩, step94333⟩, True.intro⟩, True.intro⟩, step94334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29509 : Forces 14 118 11 [1,3,0,0,7,0,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54395⟩, step54396⟩, True.intro⟩, step54397⟩, True.intro⟩, True.intro⟩, step54398⟩, True.intro⟩, step54399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54400 : Forces 14 118 12 [1,3,0,0,7,0,9,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54401 : Forces 14 118 12 [1,3,11,0,7,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step54402 : Forces 14 118 12 [1,3,0,11,7,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step54403 : Forces 14 118 12 [1,3,0,0,7,11,9,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step54404 : Forces 14 118 12 [1,3,0,0,7,0,9,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step94335 : Forces 14 118 13 [1,3,0,0,7,0,9,5,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step94336 : Forces 14 118 13 [1,3,12,0,7,0,9,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136835 : Forces 14 118 14 [1,3,0,12,7,0,9,5,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136836 : Forces 14 118 14 [1,3,13,12,7,0,9,5,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136837 : Forces 14 118 14 [1,3,0,12,7,13,9,5,0,11,10,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step136838 : Forces 14 118 14 [1,3,0,12,7,0,9,5,13,11,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step94337 : Forces 14 118 13 [1,3,0,12,7,0,9,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step136835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136836⟩, True.intro⟩, True.intro⟩, step136837⟩, True.intro⟩, True.intro⟩, step136838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94338 : Forces 14 118 13 [1,3,0,0,7,12,9,5,0,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step94339 : Forces 14 118 13 [1,3,0,0,7,0,9,5,12,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step54405 : Forces 14 118 12 [1,3,0,0,7,0,9,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step94335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94336⟩, step94337⟩, True.intro⟩, step94338⟩, True.intro⟩, True.intro⟩, step94339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29510 : Forces 14 118 11 [1,3,0,0,7,0,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step54400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54401⟩, step54402⟩, True.intro⟩, step54403⟩, True.intro⟩, True.intro⟩, step54404⟩, step54405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15906 : Forces 14 118 10 [1,3,0,0,7,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29505⟩, step29506⟩, True.intro⟩, step29507⟩, True.intro⟩, True.intro⟩, step29508⟩, step29509⟩, step29510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29511 : Forces 14 118 11 [1,3,0,0,7,0,0,5,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step29512 : Forces 14 118 11 [1,3,10,0,7,0,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step54406 : Forces 14 118 12 [1,3,0,10,7,0,0,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step54407 : Forces 14 118 12 [1,3,11,10,7,0,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54408 : Forces 14 118 12 [1,3,0,10,7,11,0,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step94340 : Forces 14 118 13 [1,3,0,10,7,0,11,5,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step94341 : Forces 14 118 13 [1,3,12,10,7,0,11,5,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step94342 : Forces 14 118 13 [1,3,0,10,7,12,11,5,9,0,0,6,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step94343 : Forces 14 118 13 [1,3,0,10,7,0,11,5,9,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step136839 : Forces 14 118 14 [1,3,0,10,7,0,11,5,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136840 : Forces 14 118 14 [1,3,13,10,7,0,11,5,9,0,12,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step136841 : Forces 14 118 14 [1,3,0,10,7,13,11,5,9,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step136842 : Forces 14 118 14 [1,3,0,10,7,0,11,5,9,13,12,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step94344 : Forces 14 118 13 [1,3,0,10,7,0,11,5,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step136839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136840⟩, True.intro⟩, True.intro⟩, step136841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54409 : Forces 14 118 12 [1,3,0,10,7,0,11,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step94340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94341⟩, True.intro⟩, True.intro⟩, step94342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94343⟩, step94344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54410 : Forces 14 118 12 [1,3,0,10,7,0,0,5,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54411 : Forces 14 118 12 [1,3,0,10,7,0,0,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29513 : Forces 14 118 11 [1,3,0,10,7,0,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54407⟩, True.intro⟩, True.intro⟩, step54408⟩, step54409⟩, True.intro⟩, True.intro⟩, step54410⟩, step54411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54412 : Forces 14 118 12 [1,3,0,0,7,10,0,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step54413 : Forces 14 118 12 [1,3,11,0,7,10,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54414 : Forces 14 118 12 [1,3,0,11,7,10,0,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step54415 : Forces 14 118 12 [1,3,0,0,7,10,11,5,9,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step54416 : Forces 14 118 12 [1,3,0,0,7,10,0,5,9,11,0,6,2] [] Required := by
  refine priced 10005 [(357,p 0x366ad435691ab41728e614729134618830c2),(179,p 0x366ad435691ab41524e612728f34618830c2),(268,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step54417 : Forces 14 118 12 [1,3,0,0,7,10,0,5,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step29514 : Forces 14 118 11 [1,3,0,0,7,10,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54413⟩, step54414⟩, True.intro⟩, True.intro⟩, step54415⟩, True.intro⟩, True.intro⟩, step54416⟩, step54417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54418 : Forces 14 118 12 [1,3,0,0,7,0,10,5,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step54419 : Forces 14 118 12 [1,3,11,0,7,0,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step94345 : Forces 14 118 13 [1,3,0,11,7,0,10,5,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step94346 : Forces 14 118 13 [1,3,12,11,7,0,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94347 : Forces 14 118 13 [1,3,0,11,7,12,10,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step94348 : Forces 14 118 13 [1,3,0,11,7,0,10,5,9,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step94349 : Forces 14 118 13 [1,3,0,11,7,0,10,5,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54420 : Forces 14 118 12 [1,3,0,11,7,0,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step94345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94346⟩, True.intro⟩, True.intro⟩, step94347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94348⟩, step94349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54421 : Forces 14 118 12 [1,3,0,0,7,11,10,5,9,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step54422 : Forces 14 118 12 [1,3,0,0,7,0,10,5,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a18b48b5a0992628d2c518828c2)] ?_
  decide +kernel

theorem step94350 : Forces 14 118 13 [1,3,0,0,7,0,10,5,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step94351 : Forces 14 118 13 [1,3,12,0,7,0,10,5,9,0,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94352 : Forces 14 118 13 [1,3,0,12,7,0,10,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94353 : Forces 14 118 13 [1,3,0,0,7,12,10,5,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94354 : Forces 14 118 13 [1,3,0,0,7,0,10,5,9,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step54423 : Forces 14 118 12 [1,3,0,0,7,0,10,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step94350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94351⟩, step94352⟩, True.intro⟩, step94353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29515 : Forces 14 118 11 [1,3,0,0,7,0,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step54418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54419⟩, step54420⟩, True.intro⟩, step54421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54422⟩, step54423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29516 : Forces 14 118 11 [1,3,0,0,7,0,0,5,9,10,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x6cd5a86ad235682ea92629134618830c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step54424 : Forces 14 118 12 [1,3,0,0,7,0,0,5,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step54425 : Forces 14 118 12 [1,3,11,0,7,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step54426 : Forces 14 118 12 [1,3,0,11,7,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step54427 : Forces 14 118 12 [1,3,0,0,7,11,0,5,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step54428 : Forces 14 118 12 [1,3,0,0,7,0,11,5,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54429 : Forces 14 118 12 [1,3,0,0,7,0,0,5,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step29517 : Forces 14 118 11 [1,3,0,0,7,0,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step54424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54425⟩, step54426⟩, True.intro⟩, step54427⟩, step54428⟩, True.intro⟩, True.intro⟩, step54429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15907 : Forces 14 118 10 [1,3,0,0,7,0,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step29511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29512⟩, step29513⟩, True.intro⟩, step29514⟩, step29515⟩, True.intro⟩, True.intro⟩, step29516⟩, step29517⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
