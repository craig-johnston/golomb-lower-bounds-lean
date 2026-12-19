import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2090 : Forces 15 137 10 [1,3,0,0,0,0,0,0,0,5,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0x3a72d465755344f34518828c2),(2,p 0x3a5ad45d54d13cd24418820c2),(2,p 0x5ad655344f3491c318818c2)] ?_
  decide +kernel

theorem step2091 : Forces 15 137 10 [1,3,9,0,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

theorem step4263 : Forces 15 137 11 [1,3,0,9,0,0,0,0,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa9a2394834518828c2),(2,p 0x1d2d6a2eaa689e314824418820c2),(2,p 0xb5acaa689e314a1c318818c2)] ?_
  decide +kernel

theorem step4264 : Forces 15 137 11 [1,3,10,9,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step4265 : Forces 15 137 11 [1,3,0,9,10,0,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cb5195d54c8314398834518828c2),(434,p 0xb5acaa689e318a1c318818c2)] ?_
  decide +kernel

theorem step9377 : Forces 15 137 12 [1,3,0,9,0,10,0,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step9378 : Forces 15 137 12 [1,3,11,9,0,10,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9379 : Forces 15 137 12 [1,3,0,9,11,10,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 10006 [(149,p 0x74e5a8daea94730939441c83c618830c2),(150,p 0x74e5a8daea94730939441c834618830c2),(149,p 0x74e5a8caea92730839439c834618830c2),(298,p 0x74e5a8caea92730839439c834518828c2),(150,p 0x74e5a8caaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step18241 : Forces 15 137 13 [1,3,0,9,0,10,11,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18242 : Forces 15 137 13 [1,3,12,9,0,10,11,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18243 : Forces 15 137 13 [1,3,0,9,12,10,11,0,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step35505 : Forces 15 137 15 [1,3,0,9,0,10,11,12,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35506 : Forces 15 137 15 [1,3,14,9,0,10,11,12,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step35507 : Forces 15 137 15 [1,3,0,9,14,10,11,12,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step40495 : Forces 15 137 17 [1,3,0,9,0,10,11,12,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40496 : Forces 15 137 17 [1,3,16,9,0,10,11,12,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40497 : Forces 15 137 17 [1,3,0,9,16,10,11,12,14,5,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step40498 : Forces 15 137 17 [1,3,0,9,0,10,11,12,14,5,16,7,6,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step38553 : Forces 15 137 16 [1,3,0,9,0,10,11,12,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40496⟩, True.intro⟩, step40497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35508 : Forces 15 137 15 [1,3,0,9,0,10,11,12,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38553
  decide +kernel

theorem step35509 : Forces 15 137 15 [1,3,0,9,0,10,11,12,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28879 : Forces 15 137 14 [1,3,0,9,0,10,11,12,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35506⟩, True.intro⟩, step35507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35508⟩, True.intro⟩, step35509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18244 : Forces 15 137 13 [1,3,0,9,0,10,11,12,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28879
  decide +kernel

theorem step18245 : Forces 15 137 13 [1,3,0,9,0,10,11,0,12,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d431692a520e25061e39482c518828c2),(1,p 0x10840529418c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step18246 : Forces 15 137 13 [1,3,0,9,0,10,11,0,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9380 : Forces 15 137 12 [1,3,0,9,0,10,11,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18242⟩, True.intro⟩, step18243⟩, True.intro⟩, True.intro⟩, step18244⟩, step18245⟩, True.intro⟩, step18246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18247 : Forces 15 137 13 [1,3,0,9,0,10,0,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18248 : Forces 15 137 13 [1,3,12,9,0,10,0,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18249 : Forces 15 137 13 [1,3,0,9,12,10,0,11,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step35510 : Forces 15 137 15 [1,3,0,9,0,10,12,11,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35511 : Forces 15 137 15 [1,3,14,9,0,10,12,11,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step35512 : Forces 15 137 15 [1,3,0,9,14,10,12,11,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step40499 : Forces 15 137 17 [1,3,0,9,0,10,12,11,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40500 : Forces 15 137 17 [1,3,16,9,0,10,12,11,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40501 : Forces 15 137 17 [1,3,0,9,16,10,12,11,14,5,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step40502 : Forces 15 137 17 [1,3,0,9,0,10,12,11,14,5,16,7,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step38554 : Forces 15 137 16 [1,3,0,9,0,10,12,11,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40500⟩, True.intro⟩, step40501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35513 : Forces 15 137 15 [1,3,0,9,0,10,12,11,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38554
  decide +kernel

theorem step35514 : Forces 15 137 15 [1,3,0,9,0,10,12,11,0,5,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28880 : Forces 15 137 14 [1,3,0,9,0,10,12,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35511⟩, True.intro⟩, step35512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35513⟩, True.intro⟩, step35514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18250 : Forces 15 137 13 [1,3,0,9,0,10,12,11,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28880
  decide +kernel

theorem step18251 : Forces 15 137 13 [1,3,0,9,0,10,0,11,12,5,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x3a72d4396918b41528e622394834618830c2),(357,p 0x739c294a1c318818c2),(358,p 0xe738529418c6),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step18252 : Forces 15 137 13 [1,3,0,9,0,10,0,11,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9381 : Forces 15 137 12 [1,3,0,9,0,10,0,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18248⟩, True.intro⟩, step18249⟩, True.intro⟩, step18250⟩, True.intro⟩, step18251⟩, True.intro⟩, step18252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9382 : Forces 15 137 12 [1,3,0,9,0,10,0,0,11,5,0,7,6,2] [] Required := by
  refine priced 10004 [(244,p 0x74e5a872d25d528e626394834618830c2),(488,p 0x74e5a872d25d528e622394834518828c2),(488,p 0x16b5933c7398294a1c318818c2),(731,p 0x88e738529418c6)] ?_
  decide +kernel

theorem step9383 : Forces 15 137 12 [1,3,0,9,0,10,0,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4266 : Forces 15 137 11 [1,3,0,9,0,10,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9378⟩, True.intro⟩, step9379⟩, True.intro⟩, step9380⟩, step9381⟩, step9382⟩, True.intro⟩, step9383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4267 : Forces 15 137 11 [1,3,0,9,0,0,10,0,0,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0xe9cb51954a41c99e39482c518828c2),(1,p 0x26421034529418c6),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step9384 : Forces 15 137 12 [1,3,0,9,0,0,0,10,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step9385 : Forces 15 137 12 [1,3,11,9,0,0,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9386 : Forces 15 137 12 [1,3,0,9,11,0,0,10,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(112,p 0x74e5a8d989415549314418834618830c2),(562,p 0x74e5a8c9694154c8314398834518828c2),(225,p 0x74e5a8b9494154c831439882c518828c2),(337,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step18253 : Forces 15 137 13 [1,3,0,9,0,11,0,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18254 : Forces 15 137 13 [1,3,12,9,0,11,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18255 : Forces 15 137 13 [1,3,0,9,12,11,0,10,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839441c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step35515 : Forces 15 137 15 [1,3,0,9,0,11,12,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35516 : Forces 15 137 15 [1,3,14,9,0,11,12,10,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step35517 : Forces 15 137 15 [1,3,0,9,14,11,12,10,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step40503 : Forces 15 137 17 [1,3,0,9,0,11,12,10,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40504 : Forces 15 137 17 [1,3,16,9,0,11,12,10,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40505 : Forces 15 137 17 [1,3,0,9,16,11,12,10,14,5,0,7,6,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step40506 : Forces 15 137 17 [1,3,0,9,0,11,12,10,14,5,16,7,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step38555 : Forces 15 137 16 [1,3,0,9,0,11,12,10,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40504⟩, True.intro⟩, step40505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35518 : Forces 15 137 15 [1,3,0,9,0,11,12,10,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38555
  decide +kernel

theorem step35519 : Forces 15 137 15 [1,3,0,9,0,11,12,10,0,5,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28881 : Forces 15 137 14 [1,3,0,9,0,11,12,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35516⟩, True.intro⟩, step35517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35518⟩, True.intro⟩, step35519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18256 : Forces 15 137 13 [1,3,0,9,0,11,12,10,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28881
  decide +kernel

theorem step18257 : Forces 15 137 13 [1,3,0,9,0,11,0,10,12,5,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x3a72d4396918b41528e622394834618830c2),(357,p 0x739c294a1c318818c2),(358,p 0xe738529418c6),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step18258 : Forces 15 137 13 [1,3,0,9,0,11,0,10,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9387 : Forces 15 137 12 [1,3,0,9,0,11,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18254⟩, True.intro⟩, step18255⟩, True.intro⟩, step18256⟩, True.intro⟩, step18257⟩, True.intro⟩, step18258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9388 : Forces 15 137 12 [1,3,0,9,0,0,11,10,0,5,0,7,6,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c9a239482c518828c2),(527,p 0x74e5a8b94940a49c89e31482c418820c2),(1579,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step9389 : Forces 15 137 12 [1,3,0,9,0,0,0,10,11,5,0,7,6,2] [] Required := by
  refine priced 10001 [(455,p 0x74e5a862d22d682aaa2394834518828c2),(454,p 0x74e5a862d22d682a99e31482c518828c2),(1364,p 0xf34529418c6)] ?_
  decide +kernel

theorem step9390 : Forces 15 137 12 [1,3,0,9,0,0,0,10,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4268 : Forces 15 137 11 [1,3,0,9,0,0,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9385⟩, True.intro⟩, step9386⟩, step9387⟩, step9388⟩, True.intro⟩, step9389⟩, True.intro⟩, step9390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4269 : Forces 15 137 11 [1,3,0,9,0,0,0,0,10,5,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4270 : Forces 15 137 11 [1,3,0,9,0,0,0,0,0,5,10,7,6,2] [] Required := by
  refine collision 9 11 11 14 15 ?_
  decide +kernel

theorem step2092 : Forces 15 137 10 [1,3,0,9,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step4263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4264⟩, True.intro⟩, step4265⟩, step4266⟩, step4267⟩, step4268⟩, step4269⟩, True.intro⟩, step4270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4271 : Forces 15 137 11 [1,3,0,0,9,0,0,0,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa990628f34518828c2),(2,p 0x1d2d6a2eaa688e628d24418820c2),(2,p 0x2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step4272 : Forces 15 137 11 [1,3,10,0,9,0,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step4273 : Forces 15 137 11 [1,3,0,10,9,0,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cb5195d54c8314398834518828c2),(434,p 0xb5acaa689e318a1c318818c2)] ?_
  decide +kernel

theorem step9391 : Forces 15 137 12 [1,3,0,0,9,10,0,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e610728f34518828c2),(2,p 0xe96b51755320e60e728d24418820c2),(2,p 0xb5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step9392 : Forces 15 137 12 [1,3,11,0,9,10,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9393 : Forces 15 137 12 [1,3,0,11,9,10,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 10006 [(149,p 0x74e5a8daea94730939441c83c618830c2),(150,p 0x74e5a8daea94730939441c834618830c2),(149,p 0x74e5a8caea92730839439c834618830c2),(298,p 0x74e5a8caea92730839439c834518828c2),(150,p 0x74e5a8caaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step9394 : Forces 15 137 12 [1,3,0,0,9,10,11,0,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8caa520e250610828f2c518828c2),(477,p 0x2d6b2a89083891c318818c2),(476,p 0x264210)] ?_
  decide +kernel

theorem step18259 : Forces 15 137 13 [1,3,0,0,9,10,0,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18260 : Forces 15 137 13 [1,3,12,0,9,10,0,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18261 : Forces 15 137 13 [1,3,0,12,9,10,0,11,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step18262 : Forces 15 137 13 [1,3,0,0,9,10,12,11,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(175,p 0x3a72d474c4a0524e292612929134618830c2),(702,p 0x1d396a325250292712930f2c518828c2),(527,p 0x2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step18263 : Forces 15 137 13 [1,3,0,0,9,10,0,11,12,5,0,7,6,2] [] Required := by
  refine priced 5002 [(345,p 0x3a72d4396918b41528e612729134618830c2),(172,p 0xb5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step18264 : Forces 15 137 13 [1,3,0,0,9,10,0,11,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step9395 : Forces 15 137 12 [1,3,0,0,9,10,0,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18260⟩, step18261⟩, True.intro⟩, True.intro⟩, step18262⟩, True.intro⟩, step18263⟩, True.intro⟩, step18264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9396 : Forces 15 137 12 [1,3,0,0,9,10,0,0,11,5,0,7,6,2] [] Required := by
  refine priced 10003 [(370,p 0x74e5a872d265528e614729134618830c2),(371,p 0x74e5a872d25d524e610728f34518828c2),(617,p 0x88e73891c318818c2),(123,p 0x44739c2108)] ?_
  decide +kernel

theorem step9397 : Forces 15 137 12 [1,3,0,0,9,10,0,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e610728f34518828c2),(2,p 0x1755320e60e728d24418820c2),(2,p 0xaa688e73091c318818c2)] ?_
  decide +kernel

theorem step4274 : Forces 15 137 11 [1,3,0,0,9,10,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9392⟩, step9393⟩, True.intro⟩, True.intro⟩, step9394⟩, step9395⟩, step9396⟩, True.intro⟩, step9397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4275 : Forces 15 137 11 [1,3,0,0,9,0,10,0,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb51954a41c990628f2c518828c2),(834,p 0xb96b5154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step9398 : Forces 15 137 12 [1,3,0,0,9,0,0,10,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step9399 : Forces 15 137 12 [1,3,11,0,9,0,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9400 : Forces 15 137 12 [1,3,0,11,9,0,0,10,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(112,p 0x74e5a8d989415549314418834618830c2),(562,p 0x74e5a8c9694154c8314398834518828c2),(225,p 0x74e5a8b9494154c831439882c518828c2),(337,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step18265 : Forces 15 137 13 [1,3,0,0,9,11,0,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18266 : Forces 15 137 13 [1,3,12,0,9,11,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18267 : Forces 15 137 13 [1,3,0,12,9,11,0,10,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step35520 : Forces 15 137 15 [1,3,0,0,9,11,12,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step35521 : Forces 15 137 15 [1,3,14,0,9,11,12,10,0,5,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step35522 : Forces 15 137 15 [1,3,0,14,9,11,12,10,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step40507 : Forces 15 137 17 [1,3,0,0,9,11,12,10,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b40f34518828c2),(2,p 0x1d2d6a16b48d24418820c2),(2,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step40508 : Forces 15 137 17 [1,3,16,0,9,11,12,10,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40509 : Forces 15 137 17 [1,3,0,16,9,11,12,10,14,5,0,7,6,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step40510 : Forces 15 137 17 [1,3,0,0,9,11,12,10,14,5,16,7,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step38556 : Forces 15 137 16 [1,3,0,0,9,11,12,10,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40508⟩, step40509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35523 : Forces 15 137 15 [1,3,0,0,9,11,12,10,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38556
  decide +kernel

theorem step35524 : Forces 15 137 15 [1,3,0,0,9,11,12,10,0,5,14,7,6,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step28882 : Forces 15 137 14 [1,3,0,0,9,11,12,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35521⟩, step35522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35523⟩, True.intro⟩, step35524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18268 : Forces 15 137 13 [1,3,0,0,9,11,12,10,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28882
  decide +kernel

theorem step18269 : Forces 15 137 13 [1,3,0,0,9,11,0,10,12,5,0,7,6,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step18270 : Forces 15 137 13 [1,3,0,0,9,11,0,10,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9401 : Forces 15 137 12 [1,3,0,0,9,11,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18266⟩, step18267⟩, True.intro⟩, True.intro⟩, step18268⟩, True.intro⟩, step18269⟩, True.intro⟩, step18270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9402 : Forces 15 137 12 [1,3,0,0,9,0,11,10,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8c94940a49c990628f2c518828c2),(477,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step9403 : Forces 15 137 12 [1,3,0,0,9,0,0,10,11,5,0,7,6,2] [] Required := by
  refine priced 9999 [(714,p 0x74e5a862d22d682a990628f34518828c2),(715,p 0x192d6a2278c628b1c318818c2),(714,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step9404 : Forces 15 137 12 [1,3,0,0,9,0,0,10,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4276 : Forces 15 137 11 [1,3,0,0,9,0,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9399⟩, step9400⟩, True.intro⟩, step9401⟩, step9402⟩, True.intro⟩, step9403⟩, True.intro⟩, step9404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4277 : Forces 15 137 11 [1,3,0,0,9,0,0,0,10,5,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4278 : Forces 15 137 11 [1,3,0,0,9,0,0,0,0,5,10,7,6,2] [] Required := by
  refine collision 9 11 11 14 15 ?_
  decide +kernel

theorem step2093 : Forces 15 137 10 [1,3,0,0,9,0,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step4271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4272⟩, step4273⟩, True.intro⟩, step4274⟩, step4275⟩, step4276⟩, step4277⟩, True.intro⟩, step4278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
