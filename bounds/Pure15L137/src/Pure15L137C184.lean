import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5914 : Forces 15 137 11 [1,3,0,9,0,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a2394834518828c2),(2,p 0x3aeae5a9254941c89e314824418820c2),(2,p 0xeaea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step5915 : Forces 15 137 11 [1,3,10,9,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abae52924c841c79a2948)] ?_
  decide +kernel

theorem step5916 : Forces 15 137 11 [1,3,0,9,10,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x1d75d31492a520e4c831439882c518828c2),(370,p 0x1d7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13620 : Forces 15 137 12 [1,3,0,9,0,10,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step13621 : Forces 15 137 12 [1,3,11,9,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step13622 : Forces 15 137 12 [1,3,0,9,11,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10005 [(667,p 0xebae9ca4972d071483094144a083c718838c2),(666,p 0x325ad6)] ?_
  decide +kernel

theorem step13623 : Forces 15 137 12 [1,3,0,9,0,10,8,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step24358 : Forces 15 137 13 [1,3,0,9,0,10,8,0,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24359 : Forces 15 137 13 [1,3,12,9,0,10,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51321071a2948)] ?_
  decide +kernel

theorem step24360 : Forces 15 137 13 [1,3,0,9,12,10,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24361 : Forces 15 137 13 [1,3,0,9,0,10,8,12,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24362 : Forces 15 137 13 [1,3,0,9,0,10,8,0,6,11,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24363 : Forces 15 137 13 [1,3,0,9,0,10,8,0,6,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step13624 : Forces 15 137 12 [1,3,0,9,0,10,8,0,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step24358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24359⟩, True.intro⟩, step24360⟩, True.intro⟩, True.intro⟩, step24361⟩, True.intro⟩, True.intro⟩, step24362⟩, step24363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13625 : Forces 15 137 12 [1,3,0,9,0,10,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13626 : Forces 15 137 12 [1,3,0,9,0,10,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5917 : Forces 15 137 11 [1,3,0,9,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13621⟩, True.intro⟩, step13622⟩, True.intro⟩, True.intro⟩, step13623⟩, True.intro⟩, step13624⟩, step13625⟩, step13626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5918 : Forces 15 137 11 [1,3,0,9,0,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(469,p 0x1d75d314916a40a51c9a239482c518828c2),(156,p 0x1d7592d4914a40a51c9a239482c518828c2),(625,p 0x1d7572d4914a40a51c99e31482c418820c2)] ?_
  decide +kernel

theorem step13627 : Forces 15 137 12 [1,3,0,9,0,0,8,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13628 : Forces 15 137 12 [1,3,11,9,0,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0xeba62d42d692a4a0e44f18a40a51852882942),(715,p 0x1d64b5a85ad254941c79a2948),(714,p 0x1d5cb5a85ad24c841c79a2948)] ?_
  decide +kernel

theorem step13629 : Forces 15 137 12 [1,3,0,9,11,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(190,p 0xeba72d439692e520e549314418834618830c2),(381,p 0xeba72d431692e520e4c831439882c518828c2),(381,p 0xeba62d42d692a520e4c731439882c518828c2),(96,p 0xeba62d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step24364 : Forces 15 137 13 [1,3,0,9,0,11,8,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24365 : Forces 15 137 13 [1,3,12,9,0,11,8,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step24366 : Forces 15 137 13 [1,3,0,9,12,11,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24367 : Forces 15 137 13 [1,3,0,9,0,11,8,12,6,10,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24368 : Forces 15 137 13 [1,3,0,9,0,11,8,0,6,10,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24369 : Forces 15 137 13 [1,3,0,9,0,11,8,0,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13630 : Forces 15 137 12 [1,3,0,9,0,11,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24365⟩, True.intro⟩, step24366⟩, True.intro⟩, True.intro⟩, step24367⟩, True.intro⟩, True.intro⟩, step24368⟩, step24369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13631 : Forces 15 137 12 [1,3,0,9,0,0,8,11,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13632 : Forces 15 137 12 [1,3,0,9,0,0,8,0,6,10,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step13633 : Forces 15 137 12 [1,3,0,9,0,0,8,0,6,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step5919 : Forces 15 137 11 [1,3,0,9,0,0,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13628⟩, True.intro⟩, step13629⟩, step13630⟩, True.intro⟩, step13631⟩, True.intro⟩, True.intro⟩, step13632⟩, step13633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5920 : Forces 15 137 11 [1,3,0,9,0,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(139,p 0x1d398b3a72925cb41caa641483c618830c2),(278,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(277,p 0x1d398b2e5a9254941c89e31482c418820c2),(278,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step13634 : Forces 15 137 12 [1,3,0,9,0,0,8,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13635 : Forces 15 137 12 [1,3,11,9,0,0,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step24370 : Forces 15 137 13 [1,3,0,9,11,0,8,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24371 : Forces 15 137 13 [1,3,12,9,11,0,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step24372 : Forces 15 137 13 [1,3,0,9,11,12,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step24373 : Forces 15 137 13 [1,3,0,9,11,0,8,12,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step32505 : Forces 15 137 14 [1,3,0,9,11,0,8,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32506 : Forces 15 137 14 [1,3,13,9,11,0,8,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32507 : Forces 15 137 14 [1,3,0,9,11,13,8,0,6,12,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step37174 : Forces 15 137 15 [1,3,0,9,11,0,8,13,6,12,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step37175 : Forces 15 137 15 [1,3,14,9,11,0,8,13,6,12,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37176 : Forces 15 137 15 [1,3,0,9,11,14,8,13,6,12,0,10,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb50e5a45ad034618830c2),(1,p 0x74d5a85ad22c518828c2)] ?_
  decide +kernel

theorem step37177 : Forces 15 137 15 [1,3,0,9,11,0,8,13,6,12,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step32508 : Forces 15 137 14 [1,3,0,9,11,0,8,13,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step37174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37175⟩, True.intro⟩, True.intro⟩, step37176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32509 : Forces 15 137 14 [1,3,0,9,11,0,8,0,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24374 : Forces 15 137 13 [1,3,0,9,11,0,8,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32506⟩, True.intro⟩, True.intro⟩, step32507⟩, True.intro⟩, step32508⟩, True.intro⟩, True.intro⟩, step32509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24375 : Forces 15 137 13 [1,3,0,9,11,0,8,0,6,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d31492a520e4c831439882c518828c2),(278,p 0x192d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13636 : Forces 15 137 12 [1,3,0,9,11,0,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24371⟩, True.intro⟩, True.intro⟩, step24372⟩, True.intro⟩, step24373⟩, True.intro⟩, step24374⟩, step24375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24376 : Forces 15 137 13 [1,3,0,9,0,11,8,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24377 : Forces 15 137 13 [1,3,12,9,0,11,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32510 : Forces 15 137 14 [1,3,0,9,12,11,8,0,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32511 : Forces 15 137 14 [1,3,13,9,12,11,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32512 : Forces 15 137 14 [1,3,0,9,12,11,8,13,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32513 : Forces 15 137 14 [1,3,0,9,12,11,8,0,6,13,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32514 : Forces 15 137 14 [1,3,0,9,12,11,8,0,6,0,13,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step24378 : Forces 15 137 13 [1,3,0,9,12,11,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32512⟩, True.intro⟩, step32513⟩, step32514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24379 : Forces 15 137 13 [1,3,0,9,0,11,8,12,6,0,0,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d5cb524529029471e394824418820c2)] ?_
  decide +kernel

theorem step32515 : Forces 15 137 14 [1,3,0,9,0,11,8,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32516 : Forces 15 137 14 [1,3,13,9,0,11,8,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32517 : Forces 15 137 14 [1,3,0,9,13,11,8,0,6,12,0,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32518 : Forces 15 137 14 [1,3,0,9,0,11,8,13,6,12,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32519 : Forces 15 137 14 [1,3,0,9,0,11,8,0,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24380 : Forces 15 137 13 [1,3,0,9,0,11,8,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32516⟩, True.intro⟩, step32517⟩, True.intro⟩, True.intro⟩, step32518⟩, True.intro⟩, True.intro⟩, step32519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24381 : Forces 15 137 13 [1,3,0,9,0,11,8,0,6,0,12,10,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13637 : Forces 15 137 12 [1,3,0,9,0,11,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24377⟩, True.intro⟩, step24378⟩, True.intro⟩, True.intro⟩, step24379⟩, True.intro⟩, step24380⟩, step24381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13638 : Forces 15 137 12 [1,3,0,9,0,0,8,11,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step13639 : Forces 15 137 12 [1,3,0,9,0,0,8,0,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step13640 : Forces 15 137 12 [1,3,0,9,0,0,8,0,6,0,11,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72925ca41c99e39482c518828c2),(4,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step5921 : Forces 15 137 11 [1,3,0,9,0,0,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13635⟩, True.intro⟩, step13636⟩, step13637⟩, True.intro⟩, step13638⟩, True.intro⟩, step13639⟩, step13640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2528 : Forces 15 137 10 [1,3,0,9,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5915⟩, True.intro⟩, step5916⟩, step5917⟩, True.intro⟩, step5918⟩, True.intro⟩, step5919⟩, step5920⟩, step5921⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
