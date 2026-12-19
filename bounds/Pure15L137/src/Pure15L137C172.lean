import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5762 : Forces 15 137 11 [1,3,0,8,0,0,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa9a2394834518828c2),(2,p 0x3ae96b50b5a4aa689e314824418820c2),(2,p 0x1d2d6b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step5763 : Forces 15 137 11 [1,3,10,8,0,0,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 9999 [(156,p 0x1d74e5a872d25d54d11ca40c51862883142),(469,p 0x1d74e5a862d25d54d11ca40c51852882942),(156,p 0x1d74e5a862d25d54cf1ca40c51852882942),(235,p 0x3ab96b50b5a4aa679a2948),(156,p 0x1d2d6b2689e314a),(234,p 0x1d2d6b2689e294a)] ?_
  decide +kernel

theorem step5764 : Forces 15 137 11 [1,3,0,8,10,0,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 41 [(1,p 0x1d74e5a872d25d5549314418834618830c2),(2,p 0x1d74e5a862d25d54c8314398834518828c2),(1,p 0x1d74b5a85ad255544731431882c518828c2),(1,p 0x318c2239ce)] ?_
  decide +kernel

theorem step13235 : Forces 15 137 12 [1,3,0,8,0,10,0,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step13236 : Forces 15 137 12 [1,3,11,8,0,10,0,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step13237 : Forces 15 137 12 [1,3,0,8,11,10,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step23790 : Forces 15 137 13 [1,3,0,8,0,10,11,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23791 : Forces 15 137 13 [1,3,12,8,0,10,11,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step23792 : Forces 15 137 13 [1,3,0,8,12,10,11,0,6,9,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step23793 : Forces 15 137 13 [1,3,0,8,0,10,11,12,6,9,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step23794 : Forces 15 137 13 [1,3,0,8,0,10,11,0,6,9,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step32048 : Forces 15 137 14 [1,3,0,8,0,10,11,0,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32049 : Forces 15 137 14 [1,3,13,8,0,10,11,0,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32050 : Forces 15 137 14 [1,3,0,8,13,10,11,0,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32051 : Forces 15 137 14 [1,3,0,8,0,10,11,13,6,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32052 : Forces 15 137 14 [1,3,0,8,0,10,11,0,6,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23795 : Forces 15 137 13 [1,3,0,8,0,10,11,0,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step32048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32049⟩, True.intro⟩, step32050⟩, True.intro⟩, True.intro⟩, step32051⟩, True.intro⟩, True.intro⟩, step32052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13238 : Forces 15 137 12 [1,3,0,8,0,10,11,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step23790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23791⟩, True.intro⟩, step23792⟩, True.intro⟩, True.intro⟩, step23793⟩, True.intro⟩, True.intro⟩, step23794⟩, step23795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13239 : Forces 15 137 12 [1,3,0,8,0,10,0,11,6,9,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d4396918b41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(2,p 0x75b2d6a16b49320e61a314824418820c2),(1,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step13240 : Forces 15 137 12 [1,3,0,8,0,10,0,0,6,9,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step23796 : Forces 15 137 13 [1,3,0,8,0,10,0,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step23797 : Forces 15 137 13 [1,3,12,8,0,10,0,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23798 : Forces 15 137 13 [1,3,0,8,12,10,0,0,6,9,0,11,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step32053 : Forces 15 137 14 [1,3,0,8,0,10,12,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32054 : Forces 15 137 14 [1,3,13,8,0,10,12,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32055 : Forces 15 137 14 [1,3,0,8,13,10,12,0,6,9,0,11,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step37048 : Forces 15 137 15 [1,3,0,8,0,10,12,13,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37049 : Forces 15 137 15 [1,3,14,8,0,10,12,13,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37050 : Forces 15 137 15 [1,3,0,8,14,10,12,13,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step37051 : Forces 15 137 15 [1,3,0,8,0,10,12,13,6,9,14,11,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step32056 : Forces 15 137 14 [1,3,0,8,0,10,12,13,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step37048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37049⟩, True.intro⟩, step37050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32057 : Forces 15 137 14 [1,3,0,8,0,10,12,0,6,9,13,11,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step23799 : Forces 15 137 13 [1,3,0,8,0,10,12,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step32053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32054⟩, True.intro⟩, step32055⟩, True.intro⟩, True.intro⟩, step32056⟩, True.intro⟩, True.intro⟩, step32057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23800 : Forces 15 137 13 [1,3,0,8,0,10,0,12,6,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23801 : Forces 15 137 13 [1,3,0,8,0,10,0,0,6,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step13241 : Forces 15 137 12 [1,3,0,8,0,10,0,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step23796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23797⟩, True.intro⟩, step23798⟩, True.intro⟩, step23799⟩, step23800⟩, True.intro⟩, True.intro⟩, step23801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5765 : Forces 15 137 11 [1,3,0,8,0,10,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13236⟩, True.intro⟩, step13237⟩, True.intro⟩, step13238⟩, step13239⟩, True.intro⟩, True.intro⟩, step13240⟩, step13241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13242 : Forces 15 137 12 [1,3,0,8,0,0,10,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13243 : Forces 15 137 12 [1,3,11,8,0,0,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step13244 : Forces 15 137 12 [1,3,0,8,11,0,10,0,6,9,0,0,5,2] [] Required := by
  refine priced 10002 [(190,p 0xeba72d439692e520e549314418834618830c2),(381,p 0xeba72d431692e520e4c831439882c518828c2),(381,p 0xeba62d42d692a520e4c731439882c518828c2),(96,p 0xeba62d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step23802 : Forces 15 137 13 [1,3,0,8,0,11,10,0,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23803 : Forces 15 137 13 [1,3,12,8,0,11,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step23804 : Forces 15 137 13 [1,3,0,8,12,11,10,0,6,9,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step23805 : Forces 15 137 13 [1,3,0,8,0,11,10,12,6,9,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step23806 : Forces 15 137 13 [1,3,0,8,0,11,10,0,6,9,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step32058 : Forces 15 137 14 [1,3,0,8,0,11,10,0,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32059 : Forces 15 137 14 [1,3,13,8,0,11,10,0,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32060 : Forces 15 137 14 [1,3,0,8,13,11,10,0,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32061 : Forces 15 137 14 [1,3,0,8,0,11,10,13,6,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32062 : Forces 15 137 14 [1,3,0,8,0,11,10,0,6,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23807 : Forces 15 137 13 [1,3,0,8,0,11,10,0,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step32058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32059⟩, True.intro⟩, step32060⟩, True.intro⟩, True.intro⟩, step32061⟩, True.intro⟩, True.intro⟩, step32062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13245 : Forces 15 137 12 [1,3,0,8,0,11,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step23802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23803⟩, True.intro⟩, step23804⟩, True.intro⟩, True.intro⟩, step23805⟩, True.intro⟩, True.intro⟩, step23806⟩, step23807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13246 : Forces 15 137 12 [1,3,0,8,0,0,10,11,6,9,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13247 : Forces 15 137 12 [1,3,0,8,0,0,10,0,6,9,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step23808 : Forces 15 137 13 [1,3,0,8,0,0,10,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step23809 : Forces 15 137 13 [1,3,12,8,0,0,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32063 : Forces 15 137 14 [1,3,0,8,12,0,10,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32064 : Forces 15 137 14 [1,3,13,8,12,0,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32065 : Forces 15 137 14 [1,3,0,8,12,13,10,0,6,9,0,11,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step37052 : Forces 15 137 15 [1,3,0,8,12,0,10,13,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step37053 : Forces 15 137 15 [1,3,14,8,12,0,10,13,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37054 : Forces 15 137 15 [1,3,0,8,12,14,10,13,6,9,0,11,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb50e5a45ad034618830c2),(1,p 0x74d5a85ad22c518828c2)] ?_
  decide +kernel

theorem step37055 : Forces 15 137 15 [1,3,0,8,12,0,10,13,6,9,14,11,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step32066 : Forces 15 137 14 [1,3,0,8,12,0,10,13,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step37052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37053⟩, True.intro⟩, True.intro⟩, step37054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32067 : Forces 15 137 14 [1,3,0,8,12,0,10,0,6,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23810 : Forces 15 137 13 [1,3,0,8,12,0,10,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step32063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32064⟩, True.intro⟩, True.intro⟩, step32065⟩, True.intro⟩, step32066⟩, True.intro⟩, True.intro⟩, step32067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32068 : Forces 15 137 14 [1,3,0,8,0,12,10,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32069 : Forces 15 137 14 [1,3,13,8,0,12,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32070 : Forces 15 137 14 [1,3,0,8,13,12,10,0,6,9,0,11,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step37056 : Forces 15 137 15 [1,3,0,8,0,12,10,13,6,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37057 : Forces 15 137 15 [1,3,14,8,0,12,10,13,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37058 : Forces 15 137 15 [1,3,0,8,14,12,10,13,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step37059 : Forces 15 137 15 [1,3,0,8,0,12,10,13,6,9,14,11,5,2] [] Required := by
  refine collision 5 9 9 14 41 ?_
  decide +kernel

theorem step32071 : Forces 15 137 14 [1,3,0,8,0,12,10,13,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step37056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37057⟩, True.intro⟩, step37058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32072 : Forces 15 137 14 [1,3,0,8,0,12,10,0,6,9,13,11,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step23811 : Forces 15 137 13 [1,3,0,8,0,12,10,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step32068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32069⟩, True.intro⟩, step32070⟩, True.intro⟩, True.intro⟩, step32071⟩, True.intro⟩, True.intro⟩, step32072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23812 : Forces 15 137 13 [1,3,0,8,0,0,10,12,6,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23813 : Forces 15 137 13 [1,3,0,8,0,0,10,0,6,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13248 : Forces 15 137 12 [1,3,0,8,0,0,10,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step23808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23809⟩, True.intro⟩, step23810⟩, step23811⟩, True.intro⟩, step23812⟩, True.intro⟩, True.intro⟩, step23813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5766 : Forces 15 137 11 [1,3,0,8,0,0,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13243⟩, True.intro⟩, step13244⟩, step13245⟩, True.intro⟩, step13246⟩, True.intro⟩, True.intro⟩, step13247⟩, step13248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5767 : Forces 15 137 11 [1,3,0,8,0,0,0,10,6,9,0,0,5,2] [] Required := by
  refine priced 10002 [(250,p 0x1d74e5a872d239682eaaa494834618830c2),(83,p 0x1d74e5a872d239682eaa6414834618830c2),(167,p 0x1d74e5a872d231682aaa6414834618830c2),(667,p 0x7592d6a2679a294824418820c2)] ?_
  decide +kernel

theorem step5768 : Forces 15 137 11 [1,3,0,8,0,0,0,0,6,9,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc50c624baa9a2394834518828c2),(1,p 0x74e62caa689e314824418820c2)] ?_
  decide +kernel

theorem step5769 : Forces 15 137 11 [1,3,0,8,0,0,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step2505 : Forces 15 137 10 [1,3,0,8,0,0,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5763⟩, True.intro⟩, step5764⟩, step5765⟩, step5766⟩, step5767⟩, True.intro⟩, True.intro⟩, step5768⟩, step5769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2506 : Forces 15 137 10 [1,3,0,8,0,0,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a731674c524baa9a2394834518828c2),(1,p 0x3a73165cb524aa689e314824418820c2)] ?_
  decide +kernel

end Pure15L137
