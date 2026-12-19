import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5882 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa49cc44f34518828c2),(2,p 0x3ae96b50b5a4aa641cc3cd24418820c2),(2,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5883 : Forces 15 137 11 [1,3,10,0,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x1d74e5a872d25d728e62678c41862083102),(303,p 0x1d74e5a872d25d528e62278c41862083102),(152,p 0xeae5ad44d11ce61a48841842082102),(757,p 0x3ab96b5134473986922106)] ?_
  decide +kernel

theorem step13543 : Forces 15 137 12 [1,3,0,10,0,8,0,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step13544 : Forces 15 137 12 [1,3,11,10,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step13545 : Forces 15 137 12 [1,3,0,10,11,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step24236 : Forces 15 137 13 [1,3,0,10,0,8,11,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24237 : Forces 15 137 13 [1,3,12,10,0,8,11,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step24238 : Forces 15 137 13 [1,3,0,10,12,8,11,0,6,9,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24239 : Forces 15 137 13 [1,3,0,10,0,8,11,12,6,9,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24240 : Forces 15 137 13 [1,3,0,10,0,8,11,0,6,9,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24241 : Forces 15 137 13 [1,3,0,10,0,8,11,0,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13546 : Forces 15 137 12 [1,3,0,10,0,8,11,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step24236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24237⟩, True.intro⟩, step24238⟩, True.intro⟩, True.intro⟩, step24239⟩, True.intro⟩, True.intro⟩, step24240⟩, step24241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13547 : Forces 15 137 12 [1,3,0,10,0,8,0,11,6,9,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(3,p 0xeba72d4396918b41528e626394834618830c2),(4,p 0x3ac96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step13548 : Forces 15 137 12 [1,3,0,10,0,8,0,0,6,9,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step24242 : Forces 15 137 13 [1,3,0,10,0,8,0,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step24243 : Forces 15 137 13 [1,3,12,10,0,8,0,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24244 : Forces 15 137 13 [1,3,0,10,12,8,0,0,6,9,0,11,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step32434 : Forces 15 137 14 [1,3,0,10,0,8,12,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32435 : Forces 15 137 14 [1,3,13,10,0,8,12,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32436 : Forces 15 137 14 [1,3,0,10,13,8,12,0,6,9,0,11,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step37146 : Forces 15 137 15 [1,3,0,10,0,8,12,13,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37147 : Forces 15 137 15 [1,3,14,10,0,8,12,13,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37148 : Forces 15 137 15 [1,3,0,10,14,8,12,13,6,9,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0xe9cb50e5a462d034618830c2),(666,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step37149 : Forces 15 137 15 [1,3,0,10,0,8,12,13,6,9,14,11,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step32437 : Forces 15 137 14 [1,3,0,10,0,8,12,13,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step37146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37147⟩, True.intro⟩, step37148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32438 : Forces 15 137 14 [1,3,0,10,0,8,12,0,6,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24245 : Forces 15 137 13 [1,3,0,10,0,8,12,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step32434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32435⟩, True.intro⟩, step32436⟩, True.intro⟩, True.intro⟩, step32437⟩, True.intro⟩, True.intro⟩, step32438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24246 : Forces 15 137 13 [1,3,0,10,0,8,0,12,6,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24247 : Forces 15 137 13 [1,3,0,10,0,8,0,0,6,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step13549 : Forces 15 137 12 [1,3,0,10,0,8,0,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step24242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24243⟩, True.intro⟩, step24244⟩, True.intro⟩, step24245⟩, step24246⟩, True.intro⟩, True.intro⟩, step24247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5884 : Forces 15 137 11 [1,3,0,10,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13544⟩, True.intro⟩, step13545⟩, True.intro⟩, step13546⟩, step13547⟩, True.intro⟩, True.intro⟩, step13548⟩, step13549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5885 : Forces 15 137 11 [1,3,0,0,10,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step13550 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step13551 : Forces 15 137 12 [1,3,11,0,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step24248 : Forces 15 137 13 [1,3,0,11,0,8,10,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24249 : Forces 15 137 13 [1,3,12,11,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step24250 : Forces 15 137 13 [1,3,0,11,12,8,10,0,6,9,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24251 : Forces 15 137 13 [1,3,0,11,0,8,10,12,6,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24252 : Forces 15 137 13 [1,3,0,11,0,8,10,0,6,9,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step32439 : Forces 15 137 14 [1,3,0,11,0,8,10,0,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32440 : Forces 15 137 14 [1,3,13,11,0,8,10,0,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32441 : Forces 15 137 14 [1,3,0,11,13,8,10,0,6,9,0,12,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step32442 : Forces 15 137 14 [1,3,0,11,0,8,10,13,6,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32443 : Forces 15 137 14 [1,3,0,11,0,8,10,0,6,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24253 : Forces 15 137 13 [1,3,0,11,0,8,10,0,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step32439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32440⟩, True.intro⟩, step32441⟩, True.intro⟩, True.intro⟩, step32442⟩, True.intro⟩, True.intro⟩, step32443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13552 : Forces 15 137 12 [1,3,0,11,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step24248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24249⟩, True.intro⟩, step24250⟩, True.intro⟩, True.intro⟩, step24251⟩, True.intro⟩, True.intro⟩, step24252⟩, step24253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13553 : Forces 15 137 12 [1,3,0,0,11,8,10,0,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13554 : Forces 15 137 12 [1,3,0,0,0,8,10,11,6,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step13555 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,9,11,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step13556 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5886 : Forces 15 137 11 [1,3,0,0,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13551⟩, step13552⟩, step13553⟩, True.intro⟩, True.intro⟩, step13554⟩, True.intro⟩, True.intro⟩, step13555⟩, step13556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5887 : Forces 15 137 11 [1,3,0,0,0,8,0,10,6,9,0,0,5,2] [] Required := by
  refine priced 10004 [(290,p 0x1d74e5a872d235682e51cc4d134618830c2),(290,p 0x1d74e5a872d22d682a51cc4cf34618830c2),(290,p 0xeb25ad42d692641cc34b24418820c2),(289,p 0x1d2d6b2239cc3491c318818c2),(145,p 0x74b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step5888 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,9,10,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5889 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step2523 : Forces 15 137 10 [1,3,0,0,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5883⟩, step5884⟩, step5885⟩, True.intro⟩, step5886⟩, step5887⟩, True.intro⟩, True.intro⟩, step5888⟩, step5889⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
