import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4279 : Forces 15 137 11 [1,3,0,0,0,9,0,0,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step4280 : Forces 15 137 11 [1,3,10,0,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step9405 : Forces 15 137 12 [1,3,0,10,0,9,0,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step9406 : Forces 15 137 12 [1,3,11,10,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9407 : Forces 15 137 12 [1,3,0,10,11,9,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 10006 [(149,p 0x74e5a8daea94730939441c83c618830c2),(150,p 0x74e5a8daea94730939441c834618830c2),(149,p 0x74e5a8caea92730839439c834618830c2),(298,p 0x74e5a8caea92730839439c834518828c2),(150,p 0x74e5a8caaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step18271 : Forces 15 137 13 [1,3,0,10,0,9,11,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18272 : Forces 15 137 13 [1,3,12,10,0,9,11,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18273 : Forces 15 137 13 [1,3,0,10,12,9,11,0,0,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1d396a32a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step35525 : Forces 15 137 15 [1,3,0,10,0,9,11,12,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35526 : Forces 15 137 15 [1,3,14,10,0,9,11,12,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step35527 : Forces 15 137 15 [1,3,0,10,14,9,11,12,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step40511 : Forces 15 137 17 [1,3,0,10,0,9,11,12,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40512 : Forces 15 137 17 [1,3,16,10,0,9,11,12,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40513 : Forces 15 137 17 [1,3,0,10,16,9,11,12,14,5,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step40514 : Forces 15 137 17 [1,3,0,10,0,9,11,12,14,5,16,7,6,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step38557 : Forces 15 137 16 [1,3,0,10,0,9,11,12,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40512⟩, True.intro⟩, step40513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35528 : Forces 15 137 15 [1,3,0,10,0,9,11,12,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38557
  decide +kernel

theorem step35529 : Forces 15 137 15 [1,3,0,10,0,9,11,12,0,5,14,7,6,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step28883 : Forces 15 137 14 [1,3,0,10,0,9,11,12,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35526⟩, True.intro⟩, step35527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35528⟩, True.intro⟩, step35529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18274 : Forces 15 137 13 [1,3,0,10,0,9,11,12,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28883
  decide +kernel

theorem step18275 : Forces 15 137 13 [1,3,0,10,0,9,11,0,12,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d431692a520e25061e39482c518828c2),(1,p 0x10840529418c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step18276 : Forces 15 137 13 [1,3,0,10,0,9,11,0,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9408 : Forces 15 137 12 [1,3,0,10,0,9,11,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18272⟩, True.intro⟩, step18273⟩, True.intro⟩, True.intro⟩, step18274⟩, step18275⟩, True.intro⟩, step18276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18277 : Forces 15 137 13 [1,3,0,10,0,9,0,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18278 : Forces 15 137 13 [1,3,12,10,0,9,0,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18279 : Forces 15 137 13 [1,3,0,10,12,9,0,11,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step35530 : Forces 15 137 15 [1,3,0,10,0,9,12,11,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35531 : Forces 15 137 15 [1,3,14,10,0,9,12,11,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step35532 : Forces 15 137 15 [1,3,0,10,14,9,12,11,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step40515 : Forces 15 137 17 [1,3,0,10,0,9,12,11,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40516 : Forces 15 137 17 [1,3,16,10,0,9,12,11,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40517 : Forces 15 137 17 [1,3,0,10,16,9,12,11,14,5,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step40518 : Forces 15 137 17 [1,3,0,10,0,9,12,11,14,5,16,7,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step38558 : Forces 15 137 16 [1,3,0,10,0,9,12,11,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40516⟩, True.intro⟩, step40517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35533 : Forces 15 137 15 [1,3,0,10,0,9,12,11,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38558
  decide +kernel

theorem step35534 : Forces 15 137 15 [1,3,0,10,0,9,12,11,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28884 : Forces 15 137 14 [1,3,0,10,0,9,12,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35531⟩, True.intro⟩, step35532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35533⟩, True.intro⟩, step35534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18280 : Forces 15 137 13 [1,3,0,10,0,9,12,11,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28884
  decide +kernel

theorem step18281 : Forces 15 137 13 [1,3,0,10,0,9,0,11,12,5,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x3a72d4396918b41528e622394834618830c2),(357,p 0x739c294a1c318818c2),(358,p 0xe738529418c6),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step18282 : Forces 15 137 13 [1,3,0,10,0,9,0,11,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9409 : Forces 15 137 12 [1,3,0,10,0,9,0,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18278⟩, True.intro⟩, step18279⟩, True.intro⟩, step18280⟩, True.intro⟩, step18281⟩, True.intro⟩, step18282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9410 : Forces 15 137 12 [1,3,0,10,0,9,0,0,11,5,0,7,6,2] [] Required := by
  refine priced 10004 [(244,p 0x74e5a872d25d528e626394834618830c2),(488,p 0x74e5a872d25d528e622394834518828c2),(488,p 0x16b5933c7398294a1c318818c2),(731,p 0x88e738529418c6)] ?_
  decide +kernel

theorem step9411 : Forces 15 137 12 [1,3,0,10,0,9,0,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4281 : Forces 15 137 11 [1,3,0,10,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9406⟩, True.intro⟩, step9407⟩, True.intro⟩, step9408⟩, step9409⟩, step9410⟩, True.intro⟩, step9411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9412 : Forces 15 137 12 [1,3,0,0,10,9,0,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e610728f34518828c2),(2,p 0xe96b51755320e60e728d24418820c2),(2,p 0xb5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step9413 : Forces 15 137 12 [1,3,11,0,10,9,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9414 : Forces 15 137 12 [1,3,0,11,10,9,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 10006 [(149,p 0x74e5a8daea94730939441c83c618830c2),(150,p 0x74e5a8daea94730939441c834618830c2),(149,p 0x74e5a8caea92730839439c834618830c2),(298,p 0x74e5a8caea92730839439c834518828c2),(150,p 0x74e5a8caaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step9415 : Forces 15 137 12 [1,3,0,0,10,9,11,0,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8caa520e250610828f2c518828c2),(477,p 0x2d6b2a89083891c318818c2),(476,p 0x264210)] ?_
  decide +kernel

theorem step18283 : Forces 15 137 13 [1,3,0,0,10,9,0,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18284 : Forces 15 137 13 [1,3,12,0,10,9,0,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18285 : Forces 15 137 13 [1,3,0,12,10,9,0,11,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step35535 : Forces 15 137 15 [1,3,0,0,10,9,12,11,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step35536 : Forces 15 137 15 [1,3,14,0,10,9,12,11,0,5,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step35537 : Forces 15 137 15 [1,3,0,14,10,9,12,11,0,5,0,7,6,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step35538 : Forces 15 137 15 [1,3,0,0,10,9,12,11,14,5,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step35539 : Forces 15 137 15 [1,3,0,0,10,9,12,11,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28885 : Forces 15 137 14 [1,3,0,0,10,9,12,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35536⟩, step35537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35538⟩, True.intro⟩, step35539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18286 : Forces 15 137 13 [1,3,0,0,10,9,12,11,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28885
  decide +kernel

theorem step18287 : Forces 15 137 13 [1,3,0,0,10,9,0,11,12,5,0,7,6,2] [] Required := by
  refine priced 5002 [(345,p 0x3a72d4396918b41528e612729134618830c2),(172,p 0xb5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step18288 : Forces 15 137 13 [1,3,0,0,10,9,0,11,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step9416 : Forces 15 137 12 [1,3,0,0,10,9,0,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18284⟩, step18285⟩, True.intro⟩, True.intro⟩, step18286⟩, True.intro⟩, step18287⟩, True.intro⟩, step18288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9417 : Forces 15 137 12 [1,3,0,0,10,9,0,0,11,5,0,7,6,2] [] Required := by
  refine priced 10003 [(370,p 0x74e5a872d265528e614729134618830c2),(371,p 0x74e5a872d25d524e610728f34518828c2),(617,p 0x88e73891c318818c2),(123,p 0x44739c2108)] ?_
  decide +kernel

theorem step9418 : Forces 15 137 12 [1,3,0,0,10,9,0,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e610728f34518828c2),(2,p 0x1755320e60e728d24418820c2),(2,p 0xaa688e73091c318818c2)] ?_
  decide +kernel

theorem step4282 : Forces 15 137 11 [1,3,0,0,10,9,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9413⟩, step9414⟩, True.intro⟩, True.intro⟩, step9415⟩, step9416⟩, step9417⟩, True.intro⟩, step9418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9419 : Forces 15 137 12 [1,3,0,0,0,9,10,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step9420 : Forces 15 137 12 [1,3,11,0,0,9,10,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18289 : Forces 15 137 13 [1,3,0,11,0,9,10,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18290 : Forces 15 137 13 [1,3,12,11,0,9,10,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18291 : Forces 15 137 13 [1,3,0,11,12,9,10,0,0,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1d396a32a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step35540 : Forces 15 137 15 [1,3,0,11,0,9,10,12,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35541 : Forces 15 137 15 [1,3,14,11,0,9,10,12,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step35542 : Forces 15 137 15 [1,3,0,11,14,9,10,12,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step35543 : Forces 15 137 15 [1,3,0,11,0,9,10,12,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step35544 : Forces 15 137 15 [1,3,0,11,0,9,10,12,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step28886 : Forces 15 137 14 [1,3,0,11,0,9,10,12,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35541⟩, True.intro⟩, step35542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35543⟩, True.intro⟩, step35544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18292 : Forces 15 137 13 [1,3,0,11,0,9,10,12,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28886
  decide +kernel

theorem step18293 : Forces 15 137 13 [1,3,0,11,0,9,10,0,12,5,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290622394834518828c2),(370,p 0x16b588420294a1c318818c2),(1482,p 0x10840529418c6)] ?_
  decide +kernel

theorem step18294 : Forces 15 137 13 [1,3,0,11,0,9,10,0,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step9421 : Forces 15 137 12 [1,3,0,11,0,9,10,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18290⟩, True.intro⟩, step18291⟩, True.intro⟩, True.intro⟩, step18292⟩, step18293⟩, True.intro⟩, step18294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9422 : Forces 15 137 12 [1,3,0,0,11,9,10,0,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8caa520e250610828f2c518828c2),(477,p 0x2d6b2a89083891c318818c2),(476,p 0x264210)] ?_
  decide +kernel

theorem step18295 : Forces 15 137 13 [1,3,0,0,0,9,10,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step18296 : Forces 15 137 13 [1,3,12,0,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35545 : Forces 15 137 15 [1,3,0,12,0,9,10,11,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35546 : Forces 15 137 15 [1,3,14,12,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step35547 : Forces 15 137 15 [1,3,0,12,14,9,10,11,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step35548 : Forces 15 137 15 [1,3,0,12,0,9,10,11,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step35549 : Forces 15 137 15 [1,3,0,12,0,9,10,11,0,5,14,7,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step28887 : Forces 15 137 14 [1,3,0,12,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35546⟩, True.intro⟩, step35547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35548⟩, True.intro⟩, step35549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18297 : Forces 15 137 13 [1,3,0,12,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28887
  decide +kernel

theorem step18298 : Forces 15 137 13 [1,3,0,0,12,9,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18299 : Forces 15 137 13 [1,3,0,0,0,9,10,11,12,5,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1d396a1cb48d5a05ace4d134618830c2),(247,p 0xe9cb50c5a45ad044f24418820c2),(1358,p 0x5ad63491c318818c2),(1729,p 0x2108)] ?_
  decide +kernel

theorem step18300 : Forces 15 137 13 [1,3,0,0,0,9,10,11,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step9423 : Forces 15 137 12 [1,3,0,0,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18296⟩, step18297⟩, step18298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18299⟩, True.intro⟩, step18300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9424 : Forces 15 137 12 [1,3,0,0,0,9,10,0,11,5,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25ca41c520c44f34518828c2),(370,p 0xb5ac42102c91c318818c2),(1482,p 0x842059218c6)] ?_
  decide +kernel

theorem step9425 : Forces 15 137 12 [1,3,0,0,0,9,10,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step4283 : Forces 15 137 11 [1,3,0,0,0,9,10,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9420⟩, step9421⟩, step9422⟩, True.intro⟩, True.intro⟩, step9423⟩, step9424⟩, True.intro⟩, step9425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9426 : Forces 15 137 12 [1,3,0,0,0,9,0,10,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step9427 : Forces 15 137 12 [1,3,11,0,0,9,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18301 : Forces 15 137 13 [1,3,0,11,0,9,0,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18302 : Forces 15 137 13 [1,3,12,11,0,9,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18303 : Forces 15 137 13 [1,3,0,11,12,9,0,10,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step35550 : Forces 15 137 15 [1,3,0,11,0,9,12,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35551 : Forces 15 137 15 [1,3,14,11,0,9,12,10,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step35552 : Forces 15 137 15 [1,3,0,11,14,9,12,10,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step40519 : Forces 15 137 17 [1,3,0,11,0,9,12,10,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40520 : Forces 15 137 17 [1,3,16,11,0,9,12,10,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40521 : Forces 15 137 17 [1,3,0,11,16,9,12,10,14,5,0,7,6,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step40522 : Forces 15 137 17 [1,3,0,11,0,9,12,10,14,5,16,7,6,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step38559 : Forces 15 137 16 [1,3,0,11,0,9,12,10,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40520⟩, True.intro⟩, step40521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35553 : Forces 15 137 15 [1,3,0,11,0,9,12,10,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38559
  decide +kernel

theorem step35554 : Forces 15 137 15 [1,3,0,11,0,9,12,10,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28888 : Forces 15 137 14 [1,3,0,11,0,9,12,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35551⟩, True.intro⟩, step35552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35553⟩, True.intro⟩, step35554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18304 : Forces 15 137 13 [1,3,0,11,0,9,12,10,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28888
  decide +kernel

theorem step18305 : Forces 15 137 13 [1,3,0,11,0,9,0,10,12,5,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x3a72d4396918b41528e622394834618830c2),(357,p 0x739c294a1c318818c2),(358,p 0xe738529418c6),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step18306 : Forces 15 137 13 [1,3,0,11,0,9,0,10,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9428 : Forces 15 137 12 [1,3,0,11,0,9,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18302⟩, True.intro⟩, step18303⟩, True.intro⟩, step18304⟩, True.intro⟩, step18305⟩, True.intro⟩, step18306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18307 : Forces 15 137 13 [1,3,0,0,11,9,0,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18308 : Forces 15 137 13 [1,3,12,0,11,9,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18309 : Forces 15 137 13 [1,3,0,12,11,9,0,10,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step35555 : Forces 15 137 15 [1,3,0,0,11,9,12,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step35556 : Forces 15 137 15 [1,3,14,0,11,9,12,10,0,5,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step35557 : Forces 15 137 15 [1,3,0,14,11,9,12,10,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35558 : Forces 15 137 15 [1,3,0,0,11,9,12,10,14,5,0,7,6,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41134618830c2),(666,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step35559 : Forces 15 137 15 [1,3,0,0,11,9,12,10,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28889 : Forces 15 137 14 [1,3,0,0,11,9,12,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35556⟩, step35557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35558⟩, True.intro⟩, step35559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18310 : Forces 15 137 13 [1,3,0,0,11,9,12,10,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28889
  decide +kernel

theorem step18311 : Forces 15 137 13 [1,3,0,0,11,9,0,10,12,5,0,7,6,2] [] Required := by
  refine priced 5002 [(345,p 0x3a72d4396918b41528e612729134618830c2),(172,p 0xb5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step18312 : Forces 15 137 13 [1,3,0,0,11,9,0,10,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9429 : Forces 15 137 12 [1,3,0,0,11,9,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18308⟩, step18309⟩, True.intro⟩, True.intro⟩, step18310⟩, True.intro⟩, step18311⟩, True.intro⟩, step18312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18313 : Forces 15 137 13 [1,3,0,0,0,9,11,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step18314 : Forces 15 137 13 [1,3,12,0,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35560 : Forces 15 137 15 [1,3,0,12,0,9,11,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35561 : Forces 15 137 15 [1,3,14,12,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step35562 : Forces 15 137 15 [1,3,0,12,14,9,11,10,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step40523 : Forces 15 137 17 [1,3,0,12,0,9,11,10,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40524 : Forces 15 137 17 [1,3,16,12,0,9,11,10,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step42067 : Forces 15 137 18 [1,3,0,12,16,9,11,10,14,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42068 : Forces 15 137 18 [1,3,17,12,16,9,11,10,14,5,0,7,6,2] [] Required := by
  refine collision 2 4 7 10 29 ?_
  decide +kernel

theorem step42069 : Forces 15 137 18 [1,3,0,12,16,9,11,10,14,5,17,7,6,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step40525 : Forces 15 137 17 [1,3,0,12,16,9,11,10,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step42067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40526 : Forces 15 137 17 [1,3,0,12,0,9,11,10,14,5,16,7,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step38560 : Forces 15 137 16 [1,3,0,12,0,9,11,10,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40524⟩, True.intro⟩, step40525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35563 : Forces 15 137 15 [1,3,0,12,0,9,11,10,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38560
  decide +kernel

theorem step35564 : Forces 15 137 15 [1,3,0,12,0,9,11,10,0,5,14,7,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step28890 : Forces 15 137 14 [1,3,0,12,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35561⟩, True.intro⟩, step35562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35563⟩, True.intro⟩, step35564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18315 : Forces 15 137 13 [1,3,0,12,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28890
  decide +kernel

theorem step18316 : Forces 15 137 13 [1,3,0,0,12,9,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18317 : Forces 15 137 13 [1,3,0,0,0,9,11,10,12,5,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1d396a1cb48d5a05ace4d134618830c2),(247,p 0xe9cb50c5a45ad044f24418820c2),(1358,p 0x5ad63491c318818c2),(1729,p 0x2108)] ?_
  decide +kernel

theorem step18318 : Forces 15 137 13 [1,3,0,0,0,9,11,10,0,5,12,7,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step9430 : Forces 15 137 12 [1,3,0,0,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18314⟩, step18315⟩, step18316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18317⟩, True.intro⟩, step18318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9431 : Forces 15 137 12 [1,3,0,0,0,9,0,10,11,5,0,7,6,2] [] Required := by
  refine priced 9999 [(357,p 0x74e5a872d231682a51cc44f34618830c2),(357,p 0x74e5a86ad22d682a51cc44f34518828c2),(715,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step9432 : Forces 15 137 12 [1,3,0,0,0,9,0,10,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step4284 : Forces 15 137 11 [1,3,0,0,0,9,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9427⟩, step9428⟩, step9429⟩, True.intro⟩, step9430⟩, True.intro⟩, step9431⟩, True.intro⟩, step9432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4285 : Forces 15 137 11 [1,3,0,0,0,9,0,0,10,5,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4286 : Forces 15 137 11 [1,3,0,0,0,9,0,0,0,5,10,7,6,2] [] Required := by
  refine collision 9 11 11 14 15 ?_
  decide +kernel

theorem step2094 : Forces 15 137 10 [1,3,0,0,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step4279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4280⟩, step4281⟩, step4282⟩, True.intro⟩, step4283⟩, step4284⟩, step4285⟩, True.intro⟩, step4286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2095 : Forces 15 137 10 [1,3,0,0,0,0,9,0,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(714,p 0x1d396a32a94839544f2c518828c2),(238,p 0x1d396a32a94839144f2c518828c2),(477,p 0x2d6b2a890838f2c91c318818c2)] ?_
  decide +kernel

end Pure15L137
