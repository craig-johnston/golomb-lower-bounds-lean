import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5946 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step5947 : Forces 15 137 11 [1,3,10,0,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884206962108)] ?_
  decide +kernel

theorem step13718 : Forces 15 137 12 [1,3,0,10,0,0,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13719 : Forces 15 137 12 [1,3,11,10,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step24502 : Forces 15 137 13 [1,3,0,10,11,0,8,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c8314398834518828c2),(2,p 0xeba5ad42d692a4a0e447314318824418820c2),(2,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24503 : Forces 15 137 13 [1,3,12,10,11,0,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step24504 : Forces 15 137 13 [1,3,0,10,11,12,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24505 : Forces 15 137 13 [1,3,0,10,11,0,8,12,6,9,0,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x3ae9cb50c5a45ad054931439882c518828c2),(208,p 0x3ae9cb50c5a45ad04c831439882c518828c2),(417,p 0x7572d6a1e318a24418820c2)] ?_
  decide +kernel

theorem step24506 : Forces 15 137 13 [1,3,0,10,11,0,8,0,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step32579 : Forces 15 137 14 [1,3,0,10,11,0,8,0,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32580 : Forces 15 137 14 [1,3,13,10,11,0,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32581 : Forces 15 137 14 [1,3,0,10,11,13,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32582 : Forces 15 137 14 [1,3,0,10,11,0,8,13,6,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32583 : Forces 15 137 14 [1,3,0,10,11,0,8,0,6,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24507 : Forces 15 137 13 [1,3,0,10,11,0,8,0,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step32579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32580⟩, True.intro⟩, True.intro⟩, step32581⟩, True.intro⟩, step32582⟩, True.intro⟩, True.intro⟩, step32583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13720 : Forces 15 137 12 [1,3,0,10,11,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step24502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24503⟩, True.intro⟩, True.intro⟩, step24504⟩, True.intro⟩, step24505⟩, True.intro⟩, True.intro⟩, step24506⟩, step24507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24508 : Forces 15 137 13 [1,3,0,10,0,11,8,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24509 : Forces 15 137 13 [1,3,12,10,0,11,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step24510 : Forces 15 137 13 [1,3,0,10,12,11,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24511 : Forces 15 137 13 [1,3,0,10,0,11,8,12,6,9,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24512 : Forces 15 137 13 [1,3,0,10,0,11,8,0,6,9,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24513 : Forces 15 137 13 [1,3,0,10,0,11,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13721 : Forces 15 137 12 [1,3,0,10,0,11,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step24508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24509⟩, True.intro⟩, step24510⟩, True.intro⟩, True.intro⟩, step24511⟩, True.intro⟩, True.intro⟩, step24512⟩, step24513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13722 : Forces 15 137 12 [1,3,0,10,0,0,8,11,6,9,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13723 : Forces 15 137 12 [1,3,0,10,0,0,8,0,6,9,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step24514 : Forces 15 137 13 [1,3,0,10,0,0,8,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24515 : Forces 15 137 13 [1,3,12,10,0,0,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32584 : Forces 15 137 14 [1,3,0,10,12,0,8,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32585 : Forces 15 137 14 [1,3,13,10,12,0,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step37187 : Forces 15 137 15 [1,3,0,10,12,13,8,0,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step37188 : Forces 15 137 15 [1,3,14,10,12,13,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37189 : Forces 15 137 15 [1,3,0,10,12,13,8,14,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step37190 : Forces 15 137 15 [1,3,0,10,12,13,8,0,6,9,14,11,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step32586 : Forces 15 137 14 [1,3,0,10,12,13,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step37187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37189⟩, True.intro⟩, True.intro⟩, step37190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37191 : Forces 15 137 15 [1,3,0,10,12,0,8,13,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step37192 : Forces 15 137 15 [1,3,14,10,12,0,8,13,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37193 : Forces 15 137 15 [1,3,0,10,12,14,8,13,6,9,0,11,5,2] [] Required := by
  refine collision 3 6 6 10 36 ?_
  decide +kernel

theorem step37194 : Forces 15 137 15 [1,3,0,10,12,0,8,13,6,9,14,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step32587 : Forces 15 137 14 [1,3,0,10,12,0,8,13,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step37191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37192⟩, True.intro⟩, True.intro⟩, step37193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32588 : Forces 15 137 14 [1,3,0,10,12,0,8,0,6,9,13,11,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step24516 : Forces 15 137 13 [1,3,0,10,12,0,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step32584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32585⟩, True.intro⟩, True.intro⟩, step32586⟩, True.intro⟩, step32587⟩, True.intro⟩, True.intro⟩, step32588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32589 : Forces 15 137 14 [1,3,0,10,0,12,8,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32590 : Forces 15 137 14 [1,3,13,10,0,12,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step37195 : Forces 15 137 15 [1,3,0,10,13,12,8,0,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step37196 : Forces 15 137 15 [1,3,14,10,13,12,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37197 : Forces 15 137 15 [1,3,0,10,13,12,8,14,6,9,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step37198 : Forces 15 137 15 [1,3,0,10,13,12,8,0,6,9,14,11,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step32591 : Forces 15 137 14 [1,3,0,10,13,12,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step37195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37197⟩, True.intro⟩, True.intro⟩, step37198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37199 : Forces 15 137 15 [1,3,0,10,0,12,8,13,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37200 : Forces 15 137 15 [1,3,14,10,0,12,8,13,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37201 : Forces 15 137 15 [1,3,0,10,14,12,8,13,6,9,0,11,5,2] [] Required := by
  refine collision 3 6 6 10 36 ?_
  decide +kernel

theorem step37202 : Forces 15 137 15 [1,3,0,10,0,12,8,13,6,9,14,11,5,2] [] Required := by
  refine collision 5 9 9 13 39 ?_
  decide +kernel

theorem step32592 : Forces 15 137 14 [1,3,0,10,0,12,8,13,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step37199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37200⟩, True.intro⟩, step37201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32593 : Forces 15 137 14 [1,3,0,10,0,12,8,0,6,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24517 : Forces 15 137 13 [1,3,0,10,0,12,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step32589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32590⟩, True.intro⟩, step32591⟩, True.intro⟩, True.intro⟩, step32592⟩, True.intro⟩, True.intro⟩, step32593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24518 : Forces 15 137 13 [1,3,0,10,0,0,8,12,6,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24519 : Forces 15 137 13 [1,3,0,10,0,0,8,0,6,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13724 : Forces 15 137 12 [1,3,0,10,0,0,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step24514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24515⟩, True.intro⟩, step24516⟩, step24517⟩, True.intro⟩, step24518⟩, True.intro⟩, True.intro⟩, step24519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5948 : Forces 15 137 11 [1,3,0,10,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13719⟩, True.intro⟩, step13720⟩, step13721⟩, True.intro⟩, step13722⟩, True.intro⟩, True.intro⟩, step13723⟩, step13724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13725 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13726 : Forces 15 137 12 [1,3,11,0,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step24520 : Forces 15 137 13 [1,3,0,11,10,0,8,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c8314398834518828c2),(2,p 0xeba5ad42d692a4a0e447314318824418820c2),(2,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24521 : Forces 15 137 13 [1,3,12,11,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step24522 : Forces 15 137 13 [1,3,0,11,10,12,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24523 : Forces 15 137 13 [1,3,0,11,10,0,8,12,6,9,0,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x3ae9cb50c5a45ad054931439882c518828c2),(208,p 0x3ae9cb50c5a45ad04c831439882c518828c2),(417,p 0x7572d6a1e318a24418820c2)] ?_
  decide +kernel

theorem step24524 : Forces 15 137 13 [1,3,0,11,10,0,8,0,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step32594 : Forces 15 137 14 [1,3,0,11,10,0,8,0,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32595 : Forces 15 137 14 [1,3,13,11,10,0,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32596 : Forces 15 137 14 [1,3,0,11,10,13,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32597 : Forces 15 137 14 [1,3,0,11,10,0,8,13,6,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32598 : Forces 15 137 14 [1,3,0,11,10,0,8,0,6,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24525 : Forces 15 137 13 [1,3,0,11,10,0,8,0,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step32594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32595⟩, True.intro⟩, True.intro⟩, step32596⟩, True.intro⟩, step32597⟩, True.intro⟩, True.intro⟩, step32598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13727 : Forces 15 137 12 [1,3,0,11,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step24520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24521⟩, True.intro⟩, True.intro⟩, step24522⟩, True.intro⟩, step24523⟩, True.intro⟩, True.intro⟩, step24524⟩, step24525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13728 : Forces 15 137 12 [1,3,0,0,10,11,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13729 : Forces 15 137 12 [1,3,0,0,10,0,8,11,6,9,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xeba72d4396918b40b59ca94629134618830c2),(406,p 0x75d396a18b48b5a0990628d2c518828c2),(675,p 0x1d5cb5a878c628b24318818c2),(135,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step13730 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,9,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step24526 : Forces 15 137 13 [1,3,0,0,10,0,8,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24527 : Forces 15 137 13 [1,3,12,0,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32599 : Forces 15 137 14 [1,3,0,12,10,0,8,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32600 : Forces 15 137 14 [1,3,13,12,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32601 : Forces 15 137 14 [1,3,0,12,10,13,8,0,6,9,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32602 : Forces 15 137 14 [1,3,0,12,10,0,8,13,6,9,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0xe9cb50e5a45ad054931439882c518828c2),(1333,p 0xb5ac398c1c318818c2)] ?_
  decide +kernel

theorem step32603 : Forces 15 137 14 [1,3,0,12,10,0,8,0,6,9,13,11,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step24528 : Forces 15 137 13 [1,3,0,12,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step32599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32600⟩, True.intro⟩, True.intro⟩, step32601⟩, True.intro⟩, step32602⟩, True.intro⟩, True.intro⟩, step32603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24529 : Forces 15 137 13 [1,3,0,0,10,12,8,0,6,9,0,11,5,2] [] Required := by
  refine priced 9998 [(288,p 0x3a72d439692e520e290612828f34618830c2),(144,p 0x3a72d439692e520e250612828f34618830c2),(287,p 0x3a72d439692e520e250612828f34518828c2),(576,p 0xb5ac990838b1c318818c2),(72,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step24530 : Forces 15 137 13 [1,3,0,0,10,0,8,12,6,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24531 : Forces 15 137 13 [1,3,0,0,10,0,8,0,6,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13731 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step24526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24527⟩, step24528⟩, True.intro⟩, step24529⟩, True.intro⟩, step24530⟩, True.intro⟩, True.intro⟩, step24531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5949 : Forces 15 137 11 [1,3,0,0,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13726⟩, step13727⟩, True.intro⟩, step13728⟩, True.intro⟩, step13729⟩, True.intro⟩, True.intro⟩, step13730⟩, step13731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13732 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step13733 : Forces 15 137 12 [1,3,11,0,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step24532 : Forces 15 137 13 [1,3,0,11,0,10,8,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24533 : Forces 15 137 13 [1,3,12,11,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step24534 : Forces 15 137 13 [1,3,0,11,12,10,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24535 : Forces 15 137 13 [1,3,0,11,0,10,8,12,6,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24536 : Forces 15 137 13 [1,3,0,11,0,10,8,0,6,9,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step32604 : Forces 15 137 14 [1,3,0,11,0,10,8,0,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32605 : Forces 15 137 14 [1,3,13,11,0,10,8,0,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32606 : Forces 15 137 14 [1,3,0,11,13,10,8,0,6,9,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32607 : Forces 15 137 14 [1,3,0,11,0,10,8,13,6,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32608 : Forces 15 137 14 [1,3,0,11,0,10,8,0,6,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24537 : Forces 15 137 13 [1,3,0,11,0,10,8,0,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step32604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32605⟩, True.intro⟩, step32606⟩, True.intro⟩, True.intro⟩, step32607⟩, True.intro⟩, True.intro⟩, step32608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13734 : Forces 15 137 12 [1,3,0,11,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step24532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24533⟩, True.intro⟩, step24534⟩, True.intro⟩, True.intro⟩, step24535⟩, True.intro⟩, True.intro⟩, step24536⟩, step24537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13735 : Forces 15 137 12 [1,3,0,0,11,10,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13736 : Forces 15 137 12 [1,3,0,0,0,10,8,11,6,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step13737 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,9,11,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step13738 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5950 : Forces 15 137 11 [1,3,0,0,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13733⟩, step13734⟩, step13735⟩, True.intro⟩, True.intro⟩, step13736⟩, True.intro⟩, True.intro⟩, step13737⟩, step13738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5951 : Forces 15 137 11 [1,3,0,0,0,0,8,10,6,9,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step5952 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,9,10,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step5953 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,9,0,10,5,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step2532 : Forces 15 137 10 [1,3,0,0,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5947⟩, step5948⟩, step5949⟩, step5950⟩, True.intro⟩, step5951⟩, True.intro⟩, True.intro⟩, step5952⟩, step5953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5954 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524b94839344f34518828c2),(2,p 0x3a73165cb524a9283913cd24418820c2),(2,p 0x731854a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step13739 : Forces 15 137 12 [1,3,10,0,0,0,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c9a278c41852082902),(2,p 0x1d398b2e5a9254941c89e68841842082102),(2,p 0x398c2a52924c841c79a2108)] ?_
  decide +kernel

theorem step13740 : Forces 15 137 12 [1,3,10,11,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 9998 [(617,p 0xe9cc5992d492e520e4cf18a40a51852882942),(494,p 0xe9cc5992d492a4a0e44f18a40a51852882942),(370,p 0x1d398b2e5a924c941c79a2948),(618,p 0xa528318c)] ?_
  decide +kernel

theorem step24538 : Forces 15 137 13 [1,3,10,0,11,0,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24539 : Forces 15 137 13 [1,3,10,12,11,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39765 : Forces 15 137 16 [1,3,10,0,11,12,8,0,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39766 : Forces 15 137 16 [1,3,10,15,11,12,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a731674e524b94838a4184a0a),(1191,p 0x1d398b2e5a9254941c420c)] ?_
  decide +kernel

theorem step39767 : Forces 15 137 16 [1,3,10,0,11,12,8,15,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step41413 : Forces 15 137 17 [1,3,10,0,11,12,8,0,6,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41414 : Forces 15 137 17 [1,3,10,16,11,12,8,0,6,15,9,0,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step41415 : Forces 15 137 17 [1,3,10,0,11,12,8,16,6,15,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step41416 : Forces 15 137 17 [1,3,10,0,11,12,8,0,6,15,9,16,5,2] [] Required := by
  refine collision 4 6 11 14 23 ?_
  decide +kernel

theorem step39768 : Forces 15 137 16 [1,3,10,0,11,12,8,0,6,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step41413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39769 : Forces 15 137 16 [1,3,10,0,11,12,8,0,6,0,9,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step37203 : Forces 15 137 15 [1,3,10,0,11,12,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39767⟩, True.intro⟩, step39768⟩, True.intro⟩, step39769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32609 : Forces 15 137 14 [1,3,10,0,11,12,8,0,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37203
  decide +kernel

theorem step24540 : Forces 15 137 13 [1,3,10,0,11,12,8,0,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32609
  decide +kernel

theorem step24541 : Forces 15 137 13 [1,3,10,0,11,0,8,12,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(112,p 0x74e62ce9ca48b5205a8e4c931468a41852082902),(562,p 0x74e62cc96a48b520528e4c931468a41852082902),(787,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step24542 : Forces 15 137 13 [1,3,10,0,11,0,8,0,6,12,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24543 : Forces 15 137 13 [1,3,10,0,11,0,8,0,6,0,9,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13741 : Forces 15 137 12 [1,3,10,0,11,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24539⟩, True.intro⟩, step24540⟩, True.intro⟩, step24541⟩, True.intro⟩, step24542⟩, True.intro⟩, step24543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13742 : Forces 15 137 12 [1,3,10,0,0,11,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cc59d39492e5a0e29062678e41862083102),(416,p 0xe9cc5972d492a4a0e21061e58841842082102),(417,p 0xe9cc5972d49264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step13743 : Forces 15 137 12 [1,3,10,0,0,0,8,11,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52089e58a41842082102),(1666,p 0x294a1a294a)] ?_
  decide +kernel

theorem step13744 : Forces 15 137 12 [1,3,10,0,0,0,8,0,6,11,9,0,5,2] [] Required := by
  refine priced 10004 [(183,p 0xe9cc58e62873125cb41caa678c41862083102),(342,p 0xe9cc58e62873125cb41caa278c41862083102),(183,p 0xe9cc58e62873125cb41caa278c41852082902),(91,p 0xe9cc58e62873125ca41c99e68a41852082902),(46,p 0x74e62c63145ca41c99e58841842082102),(23,p 0x3a63164c941c79a58841842082102)] ?_
  decide +kernel

theorem step13745 : Forces 15 137 12 [1,3,10,0,0,0,8,0,6,0,9,11,5,2] [] Required := by
  refine priced 10001 [(588,p 0x325a9254941c89e68841842082102),(588,p 0x325a924c941c79e58841842082102),(589,p 0x2e5a924c941c79e58841842082102),(588,p 0x2a52924c841c79a2108)] ?_
  decide +kernel

theorem step5955 : Forces 15 137 11 [1,3,10,0,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13740⟩, step13741⟩, step13742⟩, True.intro⟩, step13743⟩, True.intro⟩, step13744⟩, True.intro⟩, step13745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5956 : Forces 15 137 11 [1,3,0,10,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(139,p 0x1d398b3a72925cb41caa641483c618830c2),(278,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(277,p 0x1d398b2e5a9254941c89e31482c418820c2),(278,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step13746 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24544 : Forces 15 137 13 [1,3,11,0,10,0,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24545 : Forces 15 137 13 [1,3,11,12,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step32610 : Forces 15 137 14 [1,3,11,0,10,12,8,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32611 : Forces 15 137 14 [1,3,11,13,10,12,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41417 : Forces 15 137 17 [1,3,11,0,10,12,8,13,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41418 : Forces 15 137 17 [1,3,11,16,10,12,8,13,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step41419 : Forces 15 137 17 [1,3,11,0,10,12,8,13,6,16,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step41420 : Forces 15 137 17 [1,3,11,0,10,12,8,13,6,0,9,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step39770 : Forces 15 137 16 [1,3,11,0,10,12,8,13,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41419⟩, True.intro⟩, step41420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37204 : Forces 15 137 15 [1,3,11,0,10,12,8,13,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39770
  decide +kernel

theorem step32612 : Forces 15 137 14 [1,3,11,0,10,12,8,13,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37204
  decide +kernel

theorem step32613 : Forces 15 137 14 [1,3,11,0,10,12,8,0,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step32614 : Forces 15 137 14 [1,3,11,0,10,12,8,0,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step24546 : Forces 15 137 13 [1,3,11,0,10,12,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32612⟩, True.intro⟩, step32613⟩, True.intro⟩, step32614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24547 : Forces 15 137 13 [1,3,11,0,10,0,8,12,6,0,9,0,5,2] [] Required := by
  refine priced 10006 [(179,p 0x74e62ce9ca48b5205a8e54931478c41862083102),(357,p 0x74e62cc96a48b520528e4c831468a41852082902),(893,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step24548 : Forces 15 137 13 [1,3,11,0,10,0,8,0,6,12,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24549 : Forces 15 137 13 [1,3,11,0,10,0,8,0,6,0,9,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13747 : Forces 15 137 12 [1,3,11,0,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24545⟩, True.intro⟩, step24546⟩, True.intro⟩, step24547⟩, True.intro⟩, step24548⟩, True.intro⟩, step24549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13748 : Forces 15 137 12 [1,3,0,11,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xe9cc59d31492e520e4c9314398834518828c2),(232,p 0xe9cc59d31492e520e4c931439882c518828c2),(233,p 0xe9cc59d31492e520e4c831439882c518828c2),(232,p 0xe9cc5992d492a4a0e4c731439882c518828c2),(233,p 0xe9cc5972d49264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step24550 : Forces 15 137 13 [1,3,0,0,10,11,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32615 : Forces 15 137 14 [1,3,12,0,10,11,8,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32616 : Forces 15 137 14 [1,3,12,13,10,11,8,0,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step32617 : Forces 15 137 14 [1,3,12,0,10,11,8,13,6,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32618 : Forces 15 137 14 [1,3,12,0,10,11,8,0,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32619 : Forces 15 137 14 [1,3,12,0,10,11,8,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step24551 : Forces 15 137 13 [1,3,12,0,10,11,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32617⟩, True.intro⟩, step32618⟩, True.intro⟩, step32619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24552 : Forces 15 137 13 [1,3,0,12,10,11,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24553 : Forces 15 137 13 [1,3,0,0,10,11,8,12,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24554 : Forces 15 137 13 [1,3,0,0,10,11,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step24555 : Forces 15 137 13 [1,3,0,0,10,11,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13749 : Forces 15 137 12 [1,3,0,0,10,11,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24551⟩, step24552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24553⟩, True.intro⟩, step24554⟩, True.intro⟩, step24555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13750 : Forces 15 137 12 [1,3,0,0,10,0,8,11,6,0,9,0,5,2] [] Required := by
  refine priced 10000 [(444,p 0xe9cc59d314916a40a51c992628f2c518828c2),(223,p 0xe9cc5992d4916a40a51c992628f2c518828c2),(666,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step13751 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,11,9,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step13752 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,0,9,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step5957 : Forces 15 137 11 [1,3,0,0,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13747⟩, step13748⟩, True.intro⟩, step13749⟩, True.intro⟩, step13750⟩, True.intro⟩, step13751⟩, True.intro⟩, step13752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13753 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step13754 : Forces 15 137 12 [1,3,11,0,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cc59d39492e5a0e29062678e41862083102),(416,p 0xe9cc5972d492a4a0e21061e58841842082102),(417,p 0xe9cc5972d49264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step13755 : Forces 15 137 12 [1,3,0,11,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24556 : Forces 15 137 13 [1,3,0,0,11,10,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32620 : Forces 15 137 14 [1,3,12,0,11,10,8,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32621 : Forces 15 137 14 [1,3,12,13,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step32622 : Forces 15 137 14 [1,3,12,0,11,10,8,13,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32623 : Forces 15 137 14 [1,3,12,0,11,10,8,0,6,13,9,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32624 : Forces 15 137 14 [1,3,12,0,11,10,8,0,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step24557 : Forces 15 137 13 [1,3,12,0,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32622⟩, True.intro⟩, step32623⟩, True.intro⟩, step32624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24558 : Forces 15 137 13 [1,3,0,12,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24559 : Forces 15 137 13 [1,3,0,0,11,10,8,12,6,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24560 : Forces 15 137 13 [1,3,0,0,11,10,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step24561 : Forces 15 137 13 [1,3,0,0,11,10,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step13756 : Forces 15 137 12 [1,3,0,0,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24557⟩, step24558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24559⟩, True.intro⟩, step24560⟩, True.intro⟩, step24561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13757 : Forces 15 137 12 [1,3,0,0,0,10,8,11,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13758 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,11,9,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step13759 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5958 : Forces 15 137 11 [1,3,0,0,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13754⟩, step13755⟩, step13756⟩, True.intro⟩, True.intro⟩, step13757⟩, True.intro⟩, step13758⟩, True.intro⟩, step13759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5959 : Forces 15 137 11 [1,3,0,0,0,0,8,10,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step5960 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,10,9,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step5961 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,0,9,10,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2533 : Forces 15 137 10 [1,3,0,0,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5955⟩, step5956⟩, step5957⟩, step5958⟩, True.intro⟩, step5959⟩, True.intro⟩, step5960⟩, True.intro⟩, step5961⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
