import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6002 : Forces 15 137 11 [1,3,0,9,0,0,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa9a2394834518828c2),(2,p 0x3ae96b50b5a4aa689e314824418820c2),(2,p 0x1d2d6b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step6003 : Forces 15 137 11 [1,3,10,9,0,0,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step6004 : Forces 15 137 11 [1,3,0,9,10,0,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x1d74e5a872d25d5549314398834618830c2),(85,p 0x1d74e5a862d25d54c831439882c518828c2),(342,p 0x1d74c5a85ad255544731431882c518828c2),(598,p 0x318c2239ce)] ?_
  decide +kernel

theorem step13879 : Forces 15 137 12 [1,3,0,9,0,10,0,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step13880 : Forces 15 137 12 [1,3,11,9,0,10,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step13881 : Forces 15 137 12 [1,3,0,9,11,10,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step24736 : Forces 15 137 13 [1,3,0,9,0,10,11,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24737 : Forces 15 137 13 [1,3,12,9,0,10,11,0,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step24738 : Forces 15 137 13 [1,3,0,9,12,10,11,0,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step24739 : Forces 15 137 13 [1,3,0,9,0,10,11,12,6,8,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24740 : Forces 15 137 13 [1,3,0,9,0,10,11,0,6,8,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step32830 : Forces 15 137 14 [1,3,0,9,0,10,11,0,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32831 : Forces 15 137 14 [1,3,13,9,0,10,11,0,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32832 : Forces 15 137 14 [1,3,0,9,13,10,11,0,6,8,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32833 : Forces 15 137 14 [1,3,0,9,0,10,11,13,6,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32834 : Forces 15 137 14 [1,3,0,9,0,10,11,0,6,8,13,12,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step24741 : Forces 15 137 13 [1,3,0,9,0,10,11,0,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step32830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32831⟩, True.intro⟩, step32832⟩, True.intro⟩, True.intro⟩, step32833⟩, True.intro⟩, True.intro⟩, step32834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13882 : Forces 15 137 12 [1,3,0,9,0,10,11,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step24736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24737⟩, True.intro⟩, step24738⟩, True.intro⟩, True.intro⟩, step24739⟩, True.intro⟩, True.intro⟩, step24740⟩, step24741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13883 : Forces 15 137 12 [1,3,0,9,0,10,0,11,6,8,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(3,p 0xeba72d4396918b41528e626394834618830c2),(4,p 0x3ac96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step13884 : Forces 15 137 12 [1,3,0,9,0,10,0,0,6,8,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step24742 : Forces 15 137 13 [1,3,0,9,0,10,0,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step24743 : Forces 15 137 13 [1,3,12,9,0,10,0,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24744 : Forces 15 137 13 [1,3,0,9,12,10,0,0,6,8,0,11,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step32835 : Forces 15 137 14 [1,3,0,9,0,10,12,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32836 : Forces 15 137 14 [1,3,13,9,0,10,12,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32837 : Forces 15 137 14 [1,3,0,9,13,10,12,0,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step39807 : Forces 15 137 16 [1,3,0,9,0,10,12,13,6,8,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39808 : Forces 15 137 16 [1,3,15,9,0,10,12,13,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 14 18 ?_
  decide +kernel

theorem step39809 : Forces 15 137 16 [1,3,0,9,15,10,12,13,6,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step39810 : Forces 15 137 16 [1,3,0,9,0,10,12,13,6,8,15,11,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step37214 : Forces 15 137 15 [1,3,0,9,0,10,12,13,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step39807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39808⟩, True.intro⟩, step39809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32838 : Forces 15 137 14 [1,3,0,9,0,10,12,13,6,8,0,11,5,2] [] Required := by
  refine advance 8 10 ?_ step37214
  decide +kernel

theorem step32839 : Forces 15 137 14 [1,3,0,9,0,10,12,0,6,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24745 : Forces 15 137 13 [1,3,0,9,0,10,12,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step32835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32836⟩, True.intro⟩, step32837⟩, True.intro⟩, True.intro⟩, step32838⟩, True.intro⟩, True.intro⟩, step32839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24746 : Forces 15 137 13 [1,3,0,9,0,10,0,12,6,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24747 : Forces 15 137 13 [1,3,0,9,0,10,0,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step13885 : Forces 15 137 12 [1,3,0,9,0,10,0,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step24742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24743⟩, True.intro⟩, step24744⟩, True.intro⟩, step24745⟩, step24746⟩, True.intro⟩, True.intro⟩, step24747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6005 : Forces 15 137 11 [1,3,0,9,0,10,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13880⟩, True.intro⟩, step13881⟩, True.intro⟩, step13882⟩, step13883⟩, True.intro⟩, True.intro⟩, step13884⟩, step13885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13886 : Forces 15 137 12 [1,3,0,9,0,0,10,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13887 : Forces 15 137 12 [1,3,11,9,0,0,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step13888 : Forces 15 137 12 [1,3,0,9,11,0,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d439692e520e549314398834618830c2),(326,p 0xeba72d431692e520e4c831439882c518828c2),(36,p 0xeba62d42d692a520e44731431882c518828c2),(254,p 0x3ab96b51525071e318a24418820c2)] ?_
  decide +kernel

theorem step24748 : Forces 15 137 13 [1,3,0,9,0,11,10,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24749 : Forces 15 137 13 [1,3,12,9,0,11,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step24750 : Forces 15 137 13 [1,3,0,9,12,11,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step24751 : Forces 15 137 13 [1,3,0,9,0,11,10,12,6,8,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24752 : Forces 15 137 13 [1,3,0,9,0,11,10,0,6,8,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step32840 : Forces 15 137 14 [1,3,0,9,0,11,10,0,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32841 : Forces 15 137 14 [1,3,13,9,0,11,10,0,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32842 : Forces 15 137 14 [1,3,0,9,13,11,10,0,6,8,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32843 : Forces 15 137 14 [1,3,0,9,0,11,10,13,6,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32844 : Forces 15 137 14 [1,3,0,9,0,11,10,0,6,8,13,12,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step24753 : Forces 15 137 13 [1,3,0,9,0,11,10,0,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step32840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32841⟩, True.intro⟩, step32842⟩, True.intro⟩, True.intro⟩, step32843⟩, True.intro⟩, True.intro⟩, step32844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13889 : Forces 15 137 12 [1,3,0,9,0,11,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step24748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24749⟩, True.intro⟩, step24750⟩, True.intro⟩, True.intro⟩, step24751⟩, True.intro⟩, True.intro⟩, step24752⟩, step24753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13890 : Forces 15 137 12 [1,3,0,9,0,0,10,11,6,8,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13891 : Forces 15 137 12 [1,3,0,9,0,0,10,0,6,8,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step24754 : Forces 15 137 13 [1,3,0,9,0,0,10,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24755 : Forces 15 137 13 [1,3,12,9,0,0,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32845 : Forces 15 137 14 [1,3,0,9,12,0,10,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32846 : Forces 15 137 14 [1,3,13,9,12,0,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32847 : Forces 15 137 14 [1,3,0,9,12,13,10,0,6,8,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step39811 : Forces 15 137 16 [1,3,0,9,12,0,10,13,6,8,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39812 : Forces 15 137 16 [1,3,15,9,12,0,10,13,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 14 18 ?_
  decide +kernel

theorem step39813 : Forces 15 137 16 [1,3,0,9,12,15,10,13,6,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step39814 : Forces 15 137 16 [1,3,0,9,12,0,10,13,6,8,15,11,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step37215 : Forces 15 137 15 [1,3,0,9,12,0,10,13,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step39811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39812⟩, True.intro⟩, True.intro⟩, step39813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32848 : Forces 15 137 14 [1,3,0,9,12,0,10,13,6,8,0,11,5,2] [] Required := by
  refine advance 8 10 ?_ step37215
  decide +kernel

theorem step32849 : Forces 15 137 14 [1,3,0,9,12,0,10,0,6,8,13,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step24756 : Forces 15 137 13 [1,3,0,9,12,0,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step32845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32846⟩, True.intro⟩, True.intro⟩, step32847⟩, True.intro⟩, step32848⟩, True.intro⟩, True.intro⟩, step32849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32850 : Forces 15 137 14 [1,3,0,9,0,12,10,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32851 : Forces 15 137 14 [1,3,13,9,0,12,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32852 : Forces 15 137 14 [1,3,0,9,13,12,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step39815 : Forces 15 137 16 [1,3,0,9,0,12,10,13,6,8,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39816 : Forces 15 137 16 [1,3,15,9,0,12,10,13,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 14 18 ?_
  decide +kernel

theorem step39817 : Forces 15 137 16 [1,3,0,9,15,12,10,13,6,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step39818 : Forces 15 137 16 [1,3,0,9,0,12,10,13,6,8,15,11,5,2] [] Required := by
  refine collision 5 9 9 14 41 ?_
  decide +kernel

theorem step37216 : Forces 15 137 15 [1,3,0,9,0,12,10,13,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step39815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39816⟩, True.intro⟩, step39817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32853 : Forces 15 137 14 [1,3,0,9,0,12,10,13,6,8,0,11,5,2] [] Required := by
  refine advance 8 10 ?_ step37216
  decide +kernel

theorem step32854 : Forces 15 137 14 [1,3,0,9,0,12,10,0,6,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24757 : Forces 15 137 13 [1,3,0,9,0,12,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step32850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32851⟩, True.intro⟩, step32852⟩, True.intro⟩, True.intro⟩, step32853⟩, True.intro⟩, True.intro⟩, step32854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24758 : Forces 15 137 13 [1,3,0,9,0,0,10,12,6,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24759 : Forces 15 137 13 [1,3,0,9,0,0,10,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13892 : Forces 15 137 12 [1,3,0,9,0,0,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step24754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24755⟩, True.intro⟩, step24756⟩, step24757⟩, True.intro⟩, step24758⟩, True.intro⟩, True.intro⟩, step24759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6006 : Forces 15 137 11 [1,3,0,9,0,0,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13887⟩, True.intro⟩, step13888⟩, step13889⟩, True.intro⟩, step13890⟩, True.intro⟩, True.intro⟩, step13891⟩, step13892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6007 : Forces 15 137 11 [1,3,0,9,0,0,0,10,6,8,0,0,5,2] [] Required := by
  refine priced 10002 [(250,p 0x1d74e5a872d239682eaaa494834618830c2),(83,p 0x1d74e5a872d239682eaa6414834618830c2),(167,p 0x1d74e5a872d231682aaa6414834618830c2),(667,p 0x7592d6a2679a294824418820c2)] ?_
  decide +kernel

theorem step6008 : Forces 15 137 11 [1,3,0,9,0,0,0,0,6,8,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1d398b1cc50e624baea9e394834618830c2)] ?_
  decide +kernel

theorem step6009 : Forces 15 137 11 [1,3,0,9,0,0,0,0,6,8,0,10,5,2] [] Required := by
  refine priced 9997 [(238,p 0xe9cb50e5a4baaaa2394834618830c2),(476,p 0xe9cb50e5a4baaaa2394834518828c2),(238,p 0x64b5a8aa679a294824418820c2),(953,p 0x44f34529418c6)] ?_
  decide +kernel

theorem step2546 : Forces 15 137 10 [1,3,0,9,0,0,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6003⟩, True.intro⟩, step6004⟩, step6005⟩, step6006⟩, step6007⟩, True.intro⟩, True.intro⟩, step6008⟩, step6009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6010 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa990628f34518828c2),(2,p 0x3ae96b50b5a4aa688e628d24418820c2),(2,p 0x74b5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step6011 : Forces 15 137 11 [1,3,10,0,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step6012 : Forces 15 137 11 [1,3,0,10,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x1d74e5a872d25d5549314398834618830c2),(85,p 0x1d74e5a862d25d54c831439882c518828c2),(342,p 0x1d74c5a85ad255544731431882c518828c2),(598,p 0x318c2239ce)] ?_
  decide +kernel

theorem step6013 : Forces 15 137 11 [1,3,0,0,9,10,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step13893 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13894 : Forces 15 137 12 [1,3,11,0,9,0,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step13895 : Forces 15 137 12 [1,3,0,11,9,0,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0xeba72d439692e520e549314398834618830c2),(85,p 0xeba72d431692e520e4c831439882c518828c2),(342,p 0xeba62d42d692a520e44731431882c518828c2),(598,p 0xc6304210)] ?_
  decide +kernel

theorem step13896 : Forces 15 137 12 [1,3,0,0,9,11,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13897 : Forces 15 137 12 [1,3,0,0,9,0,10,11,6,8,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xeba72d4396918b40b59ca94629134618830c2),(406,p 0x75d396a18b48b5a0990628d2c518828c2),(675,p 0x1d5cb5a878c628b24318818c2),(135,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step13898 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,8,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step24760 : Forces 15 137 13 [1,3,0,0,9,0,10,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24761 : Forces 15 137 13 [1,3,12,0,9,0,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32855 : Forces 15 137 14 [1,3,0,12,9,0,10,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32856 : Forces 15 137 14 [1,3,13,12,9,0,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32857 : Forces 15 137 14 [1,3,0,12,9,13,10,0,6,8,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32858 : Forces 15 137 14 [1,3,0,12,9,0,10,13,6,8,0,11,5,2] [] Required := by
  refine priced 10003 [(488,p 0xe9cb50e5a45ad0549314398834518828c2),(244,p 0xe9cb50c5a45ad04c831439882c518828c2),(975,p 0x2d6b1a318a1c318818c2)] ?_
  decide +kernel

theorem step32859 : Forces 15 137 14 [1,3,0,12,9,0,10,0,6,8,13,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step24762 : Forces 15 137 13 [1,3,0,12,9,0,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step32855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32856⟩, True.intro⟩, True.intro⟩, step32857⟩, True.intro⟩, step32858⟩, True.intro⟩, True.intro⟩, step32859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24763 : Forces 15 137 13 [1,3,0,0,9,12,10,0,6,8,0,11,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step24764 : Forces 15 137 13 [1,3,0,0,9,0,10,12,6,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24765 : Forces 15 137 13 [1,3,0,0,9,0,10,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13899 : Forces 15 137 12 [1,3,0,0,9,0,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step24760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24761⟩, step24762⟩, True.intro⟩, step24763⟩, True.intro⟩, step24764⟩, True.intro⟩, True.intro⟩, step24765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6014 : Forces 15 137 11 [1,3,0,0,9,0,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13894⟩, step13895⟩, True.intro⟩, step13896⟩, True.intro⟩, step13897⟩, True.intro⟩, True.intro⟩, step13898⟩, step13899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6015 : Forces 15 137 11 [1,3,0,0,9,0,0,10,6,8,0,0,5,2] [] Required := by
  refine priced 9999 [(98,p 0x1d74e5a872d235682ea94629134618830c2),(294,p 0x1d74e5a872d231682ea92628f34618830c2),(98,p 0x1d74e5a862d22d682a990628d2c518828c2),(294,p 0x1d74c5a85ad22d682a990628d2c518828c2),(589,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6016 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,8,10,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1d398b1cc50e624baea92628f34618830c2),(416,p 0x1d398b1cc50e624baa990628f34518828c2)] ?_
  decide +kernel

theorem step6017 : Forces 15 137 11 [1,3,0,0,9,0,0,0,6,8,0,10,5,2] [] Required := by
  refine priced 9999 [(357,p 0xe9cb50e5a4baaa92628f34618830c2),(357,p 0xe9cb50e5a4baaa92628f34518828c2),(715,p 0x2d6b2678c630b1c318818c2)] ?_
  decide +kernel

theorem step2547 : Forces 15 137 10 [1,3,0,0,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6011⟩, step6012⟩, True.intro⟩, step6013⟩, step6014⟩, step6015⟩, True.intro⟩, True.intro⟩, step6016⟩, step6017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6018 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa49cc44f34518828c2),(2,p 0x3ae96b50b5a4aa641cc3cd24418820c2),(2,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6019 : Forces 15 137 11 [1,3,10,0,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step13900 : Forces 15 137 12 [1,3,0,10,0,9,0,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step13901 : Forces 15 137 12 [1,3,11,10,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step13902 : Forces 15 137 12 [1,3,0,10,11,9,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step24766 : Forces 15 137 13 [1,3,0,10,0,9,11,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24767 : Forces 15 137 13 [1,3,12,10,0,9,11,0,6,8,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x75d396a1cb497290714830f1ca40c51862883142),(555,p 0xeae5ad42d692a4a0e21061a2948),(556,p 0xeae5ad425081a2948)] ?_
  decide +kernel

theorem step24768 : Forces 15 137 13 [1,3,0,10,12,9,11,0,6,8,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24769 : Forces 15 137 13 [1,3,0,10,0,9,11,12,6,8,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24770 : Forces 15 137 13 [1,3,0,10,0,9,11,0,6,8,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step32860 : Forces 15 137 14 [1,3,0,10,0,9,11,0,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32861 : Forces 15 137 14 [1,3,13,10,0,9,11,0,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32862 : Forces 15 137 14 [1,3,0,10,13,9,11,0,6,8,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32863 : Forces 15 137 14 [1,3,0,10,0,9,11,13,6,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32864 : Forces 15 137 14 [1,3,0,10,0,9,11,0,6,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24771 : Forces 15 137 13 [1,3,0,10,0,9,11,0,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step32860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32861⟩, True.intro⟩, step32862⟩, True.intro⟩, True.intro⟩, step32863⟩, True.intro⟩, True.intro⟩, step32864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13903 : Forces 15 137 12 [1,3,0,10,0,9,11,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step24766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24767⟩, True.intro⟩, step24768⟩, True.intro⟩, True.intro⟩, step24769⟩, True.intro⟩, True.intro⟩, step24770⟩, step24771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13904 : Forces 15 137 12 [1,3,0,10,0,9,0,11,6,8,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(3,p 0xeba72d4396918b41528e626394834618830c2),(4,p 0x3ac96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step13905 : Forces 15 137 12 [1,3,0,10,0,9,0,0,6,8,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step13906 : Forces 15 137 12 [1,3,0,10,0,9,0,0,6,8,0,11,5,2] [] Required := by
  refine priced 10001 [(482,p 0x74e5a872d25d528e626394834618830c2),(241,p 0x74e5a872d25d528e622394834518828c2),(602,p 0x16b5933c7398294a1c318818c2),(362,p 0x2239ce)] ?_
  decide +kernel

theorem step6020 : Forces 15 137 11 [1,3,0,10,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13901⟩, True.intro⟩, step13902⟩, True.intro⟩, step13903⟩, step13904⟩, True.intro⟩, True.intro⟩, step13905⟩, step13906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6021 : Forces 15 137 11 [1,3,0,0,10,9,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step13907 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step13908 : Forces 15 137 12 [1,3,11,0,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step24772 : Forces 15 137 13 [1,3,0,11,0,9,10,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24773 : Forces 15 137 13 [1,3,12,11,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step24774 : Forces 15 137 13 [1,3,0,11,12,9,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24775 : Forces 15 137 13 [1,3,0,11,0,9,10,12,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step24776 : Forces 15 137 13 [1,3,0,11,0,9,10,0,6,8,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24777 : Forces 15 137 13 [1,3,0,11,0,9,10,0,6,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13909 : Forces 15 137 12 [1,3,0,11,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step24772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24773⟩, True.intro⟩, step24774⟩, True.intro⟩, True.intro⟩, step24775⟩, True.intro⟩, True.intro⟩, step24776⟩, step24777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13910 : Forces 15 137 12 [1,3,0,0,11,9,10,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13911 : Forces 15 137 12 [1,3,0,0,0,9,10,11,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step13912 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,8,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step13913 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,8,0,11,5,2] [] Required := by
  refine priced 10004 [(541,p 0x74e5a872d25ca41c520c4cf34618830c2),(180,p 0x74e5a872d25ca41c520c44f2c518828c2),(270,p 0x2d6b26420e2c91c318818c2),(360,p 0xb5ac4a102c91c318818c2)] ?_
  decide +kernel

theorem step6022 : Forces 15 137 11 [1,3,0,0,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13908⟩, step13909⟩, step13910⟩, True.intro⟩, True.intro⟩, step13911⟩, True.intro⟩, True.intro⟩, step13912⟩, step13913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6023 : Forces 15 137 11 [1,3,0,0,0,9,0,10,6,8,0,0,5,2] [] Required := by
  refine priced 10004 [(290,p 0x1d74e5a872d235682e51cc4d134618830c2),(290,p 0x1d74e5a872d22d682a51cc4cf34618830c2),(290,p 0xeb25ad42d692641cc34b24418820c2),(289,p 0x1d2d6b2239cc3491c318818c2),(145,p 0x74b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step6024 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,8,10,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step6025 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,8,0,10,5,2] [] Required := by
  refine priced 10004 [(541,p 0xe9cb50e5a4baa51cc4cf34618830c2),(180,p 0xe9cb50e5a4baa51cc44f2c518828c2),(630,p 0xb5ac99e39cc2c91c318818c2),(271,p 0x44739c2108)] ?_
  decide +kernel

theorem step2548 : Forces 15 137 10 [1,3,0,0,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6019⟩, step6020⟩, step6021⟩, True.intro⟩, step6022⟩, step6023⟩, True.intro⟩, True.intro⟩, step6024⟩, step6025⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
