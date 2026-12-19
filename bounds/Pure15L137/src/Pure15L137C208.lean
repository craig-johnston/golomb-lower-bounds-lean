import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6202 : Forces 15 137 11 [1,3,0,9,0,8,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step6203 : Forces 15 137 11 [1,3,10,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 5000 [(354,p 0x1d74e5a8caea9273111ca40c51852882942),(44,p 0x1d74e5a8baa990730f18a40a51852882942),(133,p 0x3ac96b51755120e61a2948),(177,p 0x3a5ad6553447398314a)] ?_
  decide +kernel

theorem step6204 : Forces 15 137 11 [1,3,0,9,10,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(96,p 0x1d74e5a8eaea94730a39449c83c718838c2),(769,p 0x1d74e5a8caea92730839439c834518828c2),(145,p 0xeae5ad455544739839ca24418820c2)] ?_
  decide +kernel

theorem step14362 : Forces 15 137 12 [1,3,0,9,0,8,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14363 : Forces 15 137 12 [1,3,11,9,0,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xeae5ad455121071a2948),(3334,p 0x2d6b264210)] ?_
  decide +kernel

theorem step14364 : Forces 15 137 12 [1,3,0,9,11,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25566 : Forces 15 137 13 [1,3,0,9,0,8,10,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25567 : Forces 15 137 13 [1,3,12,9,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step25568 : Forces 15 137 13 [1,3,0,9,12,8,10,11,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step25569 : Forces 15 137 13 [1,3,0,9,0,8,10,11,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25570 : Forces 15 137 13 [1,3,0,9,0,8,10,11,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step33352 : Forces 15 137 14 [1,3,0,9,0,8,10,11,0,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33353 : Forces 15 137 14 [1,3,13,9,0,8,10,11,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33354 : Forces 15 137 14 [1,3,0,9,13,8,10,11,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step33355 : Forces 15 137 14 [1,3,0,9,0,8,10,11,13,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step33356 : Forces 15 137 14 [1,3,0,9,0,8,10,11,0,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step25571 : Forces 15 137 13 [1,3,0,9,0,8,10,11,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33353⟩, True.intro⟩, step33354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33355⟩, True.intro⟩, step33356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14365 : Forces 15 137 12 [1,3,0,9,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25567⟩, True.intro⟩, step25568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25569⟩, True.intro⟩, step25570⟩, step25571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25572 : Forces 15 137 13 [1,3,0,9,0,8,10,0,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25573 : Forces 15 137 13 [1,3,12,9,0,8,10,0,11,6,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step25574 : Forces 15 137 13 [1,3,0,9,12,8,10,0,11,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25575 : Forces 15 137 13 [1,3,0,9,0,8,10,12,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25576 : Forces 15 137 13 [1,3,0,9,0,8,10,0,11,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step25577 : Forces 15 137 13 [1,3,0,9,0,8,10,0,11,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step14366 : Forces 15 137 12 [1,3,0,9,0,8,10,0,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25573⟩, True.intro⟩, step25574⟩, True.intro⟩, True.intro⟩, step25575⟩, True.intro⟩, True.intro⟩, step25576⟩, step25577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14367 : Forces 15 137 12 [1,3,0,9,0,8,10,0,0,6,11,0,5,2] [] Required := by
  refine priced 5000 [(45,p 0xe9cc58e628eae5a0e290622394834618830c2),(374,p 0xe9cc58e628cae520e250622394834518828c2),(90,p 0xe9cc58c628baa4a0e21061a294824418820c2),(30,p 0x1cc6154c841c294a24418820c2)] ?_
  decide +kernel

theorem step14368 : Forces 15 137 12 [1,3,0,9,0,8,10,0,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6205 : Forces 15 137 11 [1,3,0,9,0,8,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14363⟩, True.intro⟩, step14364⟩, True.intro⟩, True.intro⟩, step14365⟩, step14366⟩, True.intro⟩, step14367⟩, step14368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14369 : Forces 15 137 12 [1,3,0,9,0,8,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14370 : Forces 15 137 12 [1,3,11,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step14371 : Forces 15 137 12 [1,3,0,9,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xeba72d464b4a0a94730939441c834618830c2),(625,p 0xeba72d464b4a0a92730839439c834518828c2),(89,p 0x3ab96b51529282239cc24418820c2),(179,p 0xc6304a52)] ?_
  decide +kernel

theorem step25578 : Forces 15 137 13 [1,3,0,9,0,8,11,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25579 : Forces 15 137 13 [1,3,12,9,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step25580 : Forces 15 137 13 [1,3,0,9,12,8,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step25581 : Forces 15 137 13 [1,3,0,9,0,8,11,10,12,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25582 : Forces 15 137 13 [1,3,0,9,0,8,11,10,0,6,12,0,5,2] [] Required := by
  refine priced 5002 [(399,p 0x74e62c731464b4a0524e252622394834518828c2),(92,p 0x74e62c73145cb4a0524e25261e31482c418820c2),(61,p 0x73185494a0294a24418820c2)] ?_
  decide +kernel

theorem step25583 : Forces 15 137 13 [1,3,0,9,0,8,11,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14372 : Forces 15 137 12 [1,3,0,9,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25579⟩, True.intro⟩, step25580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25581⟩, True.intro⟩, step25582⟩, step25583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25584 : Forces 15 137 13 [1,3,0,9,0,8,0,10,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step25585 : Forces 15 137 13 [1,3,12,9,0,8,0,10,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step25586 : Forces 15 137 13 [1,3,0,9,12,8,0,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step25587 : Forces 15 137 13 [1,3,0,9,0,8,12,10,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25588 : Forces 15 137 13 [1,3,0,9,0,8,0,10,11,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step25589 : Forces 15 137 13 [1,3,0,9,0,8,0,10,11,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step14373 : Forces 15 137 12 [1,3,0,9,0,8,0,10,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25585⟩, True.intro⟩, step25586⟩, True.intro⟩, step25587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25588⟩, step25589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14374 : Forces 15 137 12 [1,3,0,9,0,8,0,10,0,6,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cc58e628c96941524e622394834518828c2),(527,p 0xe9cc58e628b96941524e61e31482c518828c2)] ?_
  decide +kernel

theorem step25590 : Forces 15 137 13 [1,3,0,9,0,8,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25591 : Forces 15 137 13 [1,3,12,9,0,8,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25592 : Forces 15 137 13 [1,3,0,9,12,8,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33357 : Forces 15 137 14 [1,3,0,9,0,8,12,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33358 : Forces 15 137 14 [1,3,13,9,0,8,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33359 : Forces 15 137 14 [1,3,0,9,13,8,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step37602 : Forces 15 137 15 [1,3,0,9,0,8,12,10,13,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37603 : Forces 15 137 15 [1,3,14,9,0,8,12,10,13,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37604 : Forces 15 137 15 [1,3,0,9,14,8,12,10,13,6,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step37605 : Forces 15 137 15 [1,3,0,9,0,8,12,10,13,6,14,11,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step33360 : Forces 15 137 14 [1,3,0,9,0,8,12,10,13,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37603⟩, True.intro⟩, step37604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33361 : Forces 15 137 14 [1,3,0,9,0,8,12,10,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step25593 : Forces 15 137 13 [1,3,0,9,0,8,12,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33358⟩, True.intro⟩, step33359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33360⟩, True.intro⟩, step33361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25594 : Forces 15 137 13 [1,3,0,9,0,8,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25595 : Forces 15 137 13 [1,3,0,9,0,8,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14375 : Forces 15 137 12 [1,3,0,9,0,8,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25591⟩, True.intro⟩, step25592⟩, True.intro⟩, step25593⟩, True.intro⟩, step25594⟩, True.intro⟩, step25595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6206 : Forces 15 137 11 [1,3,0,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14370⟩, True.intro⟩, step14371⟩, True.intro⟩, step14372⟩, True.intro⟩, step14373⟩, True.intro⟩, step14374⟩, step14375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14376 : Forces 15 137 12 [1,3,0,9,0,8,0,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step14377 : Forces 15 137 12 [1,3,11,9,0,8,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xeba72d435692ea94730f1ca40c51862883142),(92,p 0x1d74b5a85ad25511ce61a2948),(833,p 0x1d5cb5a85ad25511ce61a2948),(186,p 0xe96b593447398314a),(92,p 0xe96b5933c7398314a)] ?_
  decide +kernel

theorem step14378 : Forces 15 137 12 [1,3,0,9,11,8,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step25596 : Forces 15 137 13 [1,3,0,9,0,8,11,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25597 : Forces 15 137 13 [1,3,12,9,0,8,11,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25598 : Forces 15 137 13 [1,3,0,9,12,8,11,0,10,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25599 : Forces 15 137 13 [1,3,0,9,0,8,11,12,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25600 : Forces 15 137 13 [1,3,0,9,0,8,11,0,10,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25601 : Forces 15 137 13 [1,3,0,9,0,8,11,0,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14379 : Forces 15 137 12 [1,3,0,9,0,8,11,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25597⟩, True.intro⟩, step25598⟩, True.intro⟩, True.intro⟩, step25599⟩, True.intro⟩, True.intro⟩, step25600⟩, step25601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25602 : Forces 15 137 13 [1,3,0,9,0,8,0,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step25603 : Forces 15 137 13 [1,3,12,9,0,8,0,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25604 : Forces 15 137 13 [1,3,0,9,12,8,0,11,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step25605 : Forces 15 137 13 [1,3,0,9,0,8,12,11,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25606 : Forces 15 137 13 [1,3,0,9,0,8,0,11,10,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step25607 : Forces 15 137 13 [1,3,0,9,0,8,0,11,10,6,0,12,5,2] [] Required := by
  refine priced 42 [(3,p 0x3a72d4396916b41528e622394834618830c2),(1,p 0xc96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step14380 : Forces 15 137 12 [1,3,0,9,0,8,0,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25603⟩, True.intro⟩, step25604⟩, True.intro⟩, step25605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25606⟩, step25607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14381 : Forces 15 137 12 [1,3,0,9,0,8,0,0,10,6,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step14382 : Forces 15 137 12 [1,3,0,9,0,8,0,0,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6207 : Forces 15 137 11 [1,3,0,9,0,8,0,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14377⟩, True.intro⟩, step14378⟩, True.intro⟩, step14379⟩, step14380⟩, True.intro⟩, True.intro⟩, step14381⟩, step14382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6208 : Forces 15 137 11 [1,3,0,9,0,8,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 9998 [(806,p 0x1d398b1cc5195d524e622394834518828c2),(81,p 0x1d398b1cc5195d524e61e31482c518828c2),(161,p 0x1d398b18c51755320e61a294824418820c2),(81,p 0xaa239ce1c318818c2)] ?_
  decide +kernel

theorem step14383 : Forces 15 137 12 [1,3,0,9,0,8,0,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step14384 : Forces 15 137 12 [1,3,11,9,0,8,0,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step14385 : Forces 15 137 12 [1,3,0,9,11,8,0,0,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(308,p 0x74e5a8caea94730939441c834618830c2),(77,p 0x74e5a8caea92730839439c834618830c2),(461,p 0x74e5a8caea92730839439c834518828c2),(77,p 0x74e5a8baaa90730739439c834518828c2)] ?_
  decide +kernel

theorem step25608 : Forces 15 137 13 [1,3,0,9,0,8,11,0,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25609 : Forces 15 137 13 [1,3,12,9,0,8,11,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25610 : Forces 15 137 13 [1,3,0,9,12,8,11,0,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33362 : Forces 15 137 14 [1,3,0,9,0,8,11,12,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33363 : Forces 15 137 14 [1,3,13,9,0,8,11,12,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33364 : Forces 15 137 14 [1,3,0,9,13,8,11,12,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step33365 : Forces 15 137 14 [1,3,0,9,0,8,11,12,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33366 : Forces 15 137 14 [1,3,0,9,0,8,11,12,0,6,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step25611 : Forces 15 137 13 [1,3,0,9,0,8,11,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33363⟩, True.intro⟩, step33364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33365⟩, True.intro⟩, step33366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33367 : Forces 15 137 14 [1,3,0,9,0,8,11,0,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33368 : Forces 15 137 14 [1,3,13,9,0,8,11,0,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33369 : Forces 15 137 14 [1,3,0,9,13,8,11,0,12,6,0,10,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step37606 : Forces 15 137 15 [1,3,0,9,0,8,11,13,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37607 : Forces 15 137 15 [1,3,14,9,0,8,11,13,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37608 : Forces 15 137 15 [1,3,0,9,14,8,11,13,12,6,0,10,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step37609 : Forces 15 137 15 [1,3,0,9,0,8,11,13,12,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step33370 : Forces 15 137 14 [1,3,0,9,0,8,11,13,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37607⟩, True.intro⟩, step37608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33371 : Forces 15 137 14 [1,3,0,9,0,8,11,0,12,6,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step25612 : Forces 15 137 13 [1,3,0,9,0,8,11,0,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33368⟩, True.intro⟩, step33369⟩, True.intro⟩, True.intro⟩, step33370⟩, True.intro⟩, True.intro⟩, step33371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25613 : Forces 15 137 13 [1,3,0,9,0,8,11,0,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14386 : Forces 15 137 12 [1,3,0,9,0,8,11,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25609⟩, True.intro⟩, step25610⟩, True.intro⟩, True.intro⟩, step25611⟩, step25612⟩, True.intro⟩, step25613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25614 : Forces 15 137 13 [1,3,0,9,0,8,0,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25615 : Forces 15 137 13 [1,3,12,9,0,8,0,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25616 : Forces 15 137 13 [1,3,0,9,12,8,0,11,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33372 : Forces 15 137 14 [1,3,0,9,0,8,12,11,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33373 : Forces 15 137 14 [1,3,13,9,0,8,12,11,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33374 : Forces 15 137 14 [1,3,0,9,13,8,12,11,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37610 : Forces 15 137 15 [1,3,0,9,0,8,12,11,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37611 : Forces 15 137 15 [1,3,14,9,0,8,12,11,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37612 : Forces 15 137 15 [1,3,0,9,14,8,12,11,13,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step37613 : Forces 15 137 15 [1,3,0,9,0,8,12,11,13,6,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step33375 : Forces 15 137 14 [1,3,0,9,0,8,12,11,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37611⟩, True.intro⟩, step37612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33376 : Forces 15 137 14 [1,3,0,9,0,8,12,11,0,6,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step25617 : Forces 15 137 13 [1,3,0,9,0,8,12,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33373⟩, True.intro⟩, step33374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33375⟩, True.intro⟩, step33376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33377 : Forces 15 137 14 [1,3,0,9,0,8,0,11,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33378 : Forces 15 137 14 [1,3,13,9,0,8,0,11,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33379 : Forces 15 137 14 [1,3,0,9,13,8,0,11,12,6,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(278,p 0x1d396a18b48b5a0a94730939441c834618830c2),(277,p 0x1d396a18b48b5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step37614 : Forces 15 137 15 [1,3,0,9,0,8,13,11,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37615 : Forces 15 137 15 [1,3,14,9,0,8,13,11,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37616 : Forces 15 137 15 [1,3,0,9,14,8,13,11,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step37617 : Forces 15 137 15 [1,3,0,9,0,8,13,11,12,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step33380 : Forces 15 137 14 [1,3,0,9,0,8,13,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37615⟩, True.intro⟩, step37616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33381 : Forces 15 137 14 [1,3,0,9,0,8,0,11,12,6,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step25618 : Forces 15 137 13 [1,3,0,9,0,8,0,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33378⟩, True.intro⟩, step33379⟩, True.intro⟩, step33380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25619 : Forces 15 137 13 [1,3,0,9,0,8,0,11,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14387 : Forces 15 137 12 [1,3,0,9,0,8,0,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25615⟩, True.intro⟩, step25616⟩, True.intro⟩, step25617⟩, True.intro⟩, step25618⟩, True.intro⟩, step25619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14388 : Forces 15 137 12 [1,3,0,9,0,8,0,0,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14389 : Forces 15 137 12 [1,3,0,9,0,8,0,0,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6209 : Forces 15 137 11 [1,3,0,9,0,8,0,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14384⟩, True.intro⟩, step14385⟩, True.intro⟩, step14386⟩, step14387⟩, step14388⟩, True.intro⟩, step14389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2591 : Forces 15 137 10 [1,3,0,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6203⟩, True.intro⟩, step6204⟩, True.intro⟩, step6205⟩, step6206⟩, step6207⟩, True.intro⟩, step6208⟩, step6209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6210 : Forces 15 137 11 [1,3,0,0,9,8,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e610728f34518828c2),(2,p 0x3ae96b51755320e60e728d24418820c2),(2,p 0x74b5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step6211 : Forces 15 137 11 [1,3,10,0,9,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1d74e5a8baea92730839478c41862083102),(715,p 0xd96b59544739c2108),(2142,p 0x64b5ac9a239ce)] ?_
  decide +kernel

theorem step6212 : Forces 15 137 11 [1,3,0,10,9,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(96,p 0x1d74e5a8eaea94730a39449c83c718838c2),(769,p 0x1d74e5a8caea92730839439c834518828c2),(145,p 0xeae5ad455544739839ca24418820c2)] ?_
  decide +kernel

theorem step14390 : Forces 15 137 12 [1,3,0,0,9,8,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250610828f34518828c2),(2,p 0xeba5ad45d5250710830d24418820c2),(2,p 0x1d2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step14391 : Forces 15 137 12 [1,3,11,0,9,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step14392 : Forces 15 137 12 [1,3,0,11,9,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0xeba72d4757290714830941442083c718838c2),(445,p 0x75d396a32b948389418420a34518828c2),(222,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step25620 : Forces 15 137 13 [1,3,0,0,9,8,10,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step25621 : Forces 15 137 13 [1,3,12,0,9,8,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0x75d396a3a5a502d2714930a49488e41872083902),(476,p 0x3ae9cb5192d2814938a49878c41862083102),(1111,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25622 : Forces 15 137 13 [1,3,0,12,9,8,10,11,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step25623 : Forces 15 137 13 [1,3,0,0,9,8,10,11,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25624 : Forces 15 137 13 [1,3,0,0,9,8,10,11,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step25625 : Forces 15 137 13 [1,3,0,0,9,8,10,11,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step14393 : Forces 15 137 12 [1,3,0,0,9,8,10,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25621⟩, step25622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25623⟩, True.intro⟩, step25624⟩, step25625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14394 : Forces 15 137 12 [1,3,0,0,9,8,10,0,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step14395 : Forces 15 137 12 [1,3,0,0,9,8,10,0,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step14396 : Forces 15 137 12 [1,3,0,0,9,8,10,0,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6213 : Forces 15 137 11 [1,3,0,0,9,8,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14391⟩, step14392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14393⟩, step14394⟩, True.intro⟩, step14395⟩, step14396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14397 : Forces 15 137 12 [1,3,0,0,9,8,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14398 : Forces 15 137 12 [1,3,11,0,9,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xeba72d464b4a0a92730839478c41862083102),(1,p 0xeba72d45cb4a0a92730839468c41852082902),(2,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step14399 : Forces 15 137 12 [1,3,0,11,9,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xeba72d464b4a0a94730939441c834618830c2),(625,p 0xeba72d464b4a0a92730839439c834518828c2),(89,p 0x3ab96b51529282239cc24418820c2),(179,p 0xc6304a52)] ?_
  decide +kernel

theorem step25626 : Forces 15 137 13 [1,3,0,0,9,8,11,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step25627 : Forces 15 137 13 [1,3,12,0,9,8,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0x75d396a3a5a502d2714930a49488e41872083902),(476,p 0x3ae9cb5192d2814938a49878c41862083102),(1111,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step25628 : Forces 15 137 13 [1,3,0,12,9,8,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step25629 : Forces 15 137 13 [1,3,0,0,9,8,11,10,12,6,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step25630 : Forces 15 137 13 [1,3,0,0,9,8,11,10,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a50292712930d2c518828c2)] ?_
  decide +kernel

theorem step25631 : Forces 15 137 13 [1,3,0,0,9,8,11,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14400 : Forces 15 137 12 [1,3,0,0,9,8,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25627⟩, step25628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25629⟩, True.intro⟩, step25630⟩, step25631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14401 : Forces 15 137 12 [1,3,0,0,9,8,0,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step14402 : Forces 15 137 12 [1,3,0,0,9,8,0,10,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step25632 : Forces 15 137 13 [1,3,0,0,9,8,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25633 : Forces 15 137 13 [1,3,12,0,9,8,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25634 : Forces 15 137 13 [1,3,0,12,9,8,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33382 : Forces 15 137 14 [1,3,0,0,9,8,12,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33383 : Forces 15 137 14 [1,3,13,0,9,8,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33384 : Forces 15 137 14 [1,3,0,13,9,8,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step33385 : Forces 15 137 14 [1,3,0,0,9,8,12,10,13,6,0,11,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step33386 : Forces 15 137 14 [1,3,0,0,9,8,12,10,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 10 13 29 ?_
  decide +kernel

theorem step25635 : Forces 15 137 13 [1,3,0,0,9,8,12,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33383⟩, step33384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33385⟩, True.intro⟩, step33386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25636 : Forces 15 137 13 [1,3,0,0,9,8,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25637 : Forces 15 137 13 [1,3,0,0,9,8,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14403 : Forces 15 137 12 [1,3,0,0,9,8,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25633⟩, step25634⟩, True.intro⟩, True.intro⟩, step25635⟩, True.intro⟩, step25636⟩, True.intro⟩, step25637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6214 : Forces 15 137 11 [1,3,0,0,9,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14398⟩, step14399⟩, True.intro⟩, True.intro⟩, step14400⟩, True.intro⟩, step14401⟩, True.intro⟩, step14402⟩, step14403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6215 : Forces 15 137 11 [1,3,0,0,9,8,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step6216 : Forces 15 137 11 [1,3,0,0,9,8,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195d524e610728f34518828c2),(434,p 0xe630aa688e73091c318818c2)] ?_
  decide +kernel

theorem step6217 : Forces 15 137 11 [1,3,0,0,9,8,0,0,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step2592 : Forces 15 137 10 [1,3,0,0,9,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6211⟩, step6212⟩, True.intro⟩, True.intro⟩, step6213⟩, step6214⟩, step6215⟩, True.intro⟩, step6216⟩, step6217⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
