import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6026 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step6027 : Forces 15 137 11 [1,3,10,0,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step13914 : Forces 15 137 12 [1,3,0,10,0,0,9,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13915 : Forces 15 137 12 [1,3,11,10,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step24778 : Forces 15 137 13 [1,3,0,10,11,0,9,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c8314398834518828c2),(2,p 0xeba5ad42d692a4a0e447314318824418820c2),(2,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24779 : Forces 15 137 13 [1,3,12,10,11,0,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step24780 : Forces 15 137 13 [1,3,0,10,11,12,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step24781 : Forces 15 137 13 [1,3,0,10,11,0,9,12,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step24782 : Forces 15 137 13 [1,3,0,10,11,0,9,0,6,8,12,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0x74e62c731431892e520e4c8314398834518828c2),(434,p 0x1cc61321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32865 : Forces 15 137 14 [1,3,0,10,11,0,9,0,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32866 : Forces 15 137 14 [1,3,13,10,11,0,9,0,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32867 : Forces 15 137 14 [1,3,0,10,11,13,9,0,6,8,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32868 : Forces 15 137 14 [1,3,0,10,11,0,9,13,6,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32869 : Forces 15 137 14 [1,3,0,10,11,0,9,0,6,8,13,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step24783 : Forces 15 137 13 [1,3,0,10,11,0,9,0,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step32865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32866⟩, True.intro⟩, True.intro⟩, step32867⟩, True.intro⟩, step32868⟩, True.intro⟩, True.intro⟩, step32869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13916 : Forces 15 137 12 [1,3,0,10,11,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step24778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24779⟩, True.intro⟩, True.intro⟩, step24780⟩, True.intro⟩, step24781⟩, True.intro⟩, True.intro⟩, step24782⟩, step24783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24784 : Forces 15 137 13 [1,3,0,10,0,11,9,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24785 : Forces 15 137 13 [1,3,12,10,0,11,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step24786 : Forces 15 137 13 [1,3,0,10,12,11,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24787 : Forces 15 137 13 [1,3,0,10,0,11,9,12,6,8,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24788 : Forces 15 137 13 [1,3,0,10,0,11,9,0,6,8,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step32870 : Forces 15 137 14 [1,3,0,10,0,11,9,0,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32871 : Forces 15 137 14 [1,3,13,10,0,11,9,0,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32872 : Forces 15 137 14 [1,3,0,10,13,11,9,0,6,8,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32873 : Forces 15 137 14 [1,3,0,10,0,11,9,13,6,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32874 : Forces 15 137 14 [1,3,0,10,0,11,9,0,6,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24789 : Forces 15 137 13 [1,3,0,10,0,11,9,0,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step32870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32871⟩, True.intro⟩, step32872⟩, True.intro⟩, True.intro⟩, step32873⟩, True.intro⟩, True.intro⟩, step32874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13917 : Forces 15 137 12 [1,3,0,10,0,11,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step24784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24785⟩, True.intro⟩, step24786⟩, True.intro⟩, True.intro⟩, step24787⟩, True.intro⟩, True.intro⟩, step24788⟩, step24789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13918 : Forces 15 137 12 [1,3,0,10,0,0,9,11,6,8,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13919 : Forces 15 137 12 [1,3,0,10,0,0,9,0,6,8,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step24790 : Forces 15 137 13 [1,3,0,10,0,0,9,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24791 : Forces 15 137 13 [1,3,12,10,0,0,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32875 : Forces 15 137 14 [1,3,0,10,12,0,9,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32876 : Forces 15 137 14 [1,3,13,10,12,0,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32877 : Forces 15 137 14 [1,3,0,10,12,13,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step32878 : Forces 15 137 14 [1,3,0,10,12,0,9,13,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step32879 : Forces 15 137 14 [1,3,0,10,12,0,9,0,6,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24792 : Forces 15 137 13 [1,3,0,10,12,0,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step32875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32876⟩, True.intro⟩, True.intro⟩, step32877⟩, True.intro⟩, step32878⟩, True.intro⟩, True.intro⟩, step32879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32880 : Forces 15 137 14 [1,3,0,10,0,12,9,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32881 : Forces 15 137 14 [1,3,13,10,0,12,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32882 : Forces 15 137 14 [1,3,0,10,13,12,9,0,6,8,0,11,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39819 : Forces 15 137 16 [1,3,0,10,0,12,9,13,6,8,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39820 : Forces 15 137 16 [1,3,15,10,0,12,9,13,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 14 18 ?_
  decide +kernel

theorem step39821 : Forces 15 137 16 [1,3,0,10,15,12,9,13,6,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step39822 : Forces 15 137 16 [1,3,0,10,0,12,9,13,6,8,15,11,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step37217 : Forces 15 137 15 [1,3,0,10,0,12,9,13,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step39819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39820⟩, True.intro⟩, step39821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32883 : Forces 15 137 14 [1,3,0,10,0,12,9,13,6,8,0,11,5,2] [] Required := by
  refine advance 8 10 ?_ step37217
  decide +kernel

theorem step32884 : Forces 15 137 14 [1,3,0,10,0,12,9,0,6,8,13,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step24793 : Forces 15 137 13 [1,3,0,10,0,12,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step32880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32881⟩, True.intro⟩, step32882⟩, True.intro⟩, True.intro⟩, step32883⟩, True.intro⟩, True.intro⟩, step32884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24794 : Forces 15 137 13 [1,3,0,10,0,0,9,12,6,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24795 : Forces 15 137 13 [1,3,0,10,0,0,9,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13920 : Forces 15 137 12 [1,3,0,10,0,0,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step24790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24791⟩, True.intro⟩, step24792⟩, step24793⟩, True.intro⟩, step24794⟩, True.intro⟩, True.intro⟩, step24795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6028 : Forces 15 137 11 [1,3,0,10,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13915⟩, True.intro⟩, step13916⟩, step13917⟩, True.intro⟩, step13918⟩, True.intro⟩, True.intro⟩, step13919⟩, step13920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13921 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13922 : Forces 15 137 12 [1,3,11,0,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step24796 : Forces 15 137 13 [1,3,0,11,10,0,9,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c8314398834518828c2),(2,p 0xeba5ad42d692a4a0e447314318824418820c2),(2,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24797 : Forces 15 137 13 [1,3,12,11,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step24798 : Forces 15 137 13 [1,3,0,11,10,12,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step24799 : Forces 15 137 13 [1,3,0,11,10,0,9,12,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step24800 : Forces 15 137 13 [1,3,0,11,10,0,9,0,6,8,12,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0x74e62c731431892e520e4c8314398834518828c2),(434,p 0x1cc61321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32885 : Forces 15 137 14 [1,3,0,11,10,0,9,0,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32886 : Forces 15 137 14 [1,3,13,11,10,0,9,0,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32887 : Forces 15 137 14 [1,3,0,11,10,13,9,0,6,8,0,12,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step32888 : Forces 15 137 14 [1,3,0,11,10,0,9,13,6,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32889 : Forces 15 137 14 [1,3,0,11,10,0,9,0,6,8,13,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step24801 : Forces 15 137 13 [1,3,0,11,10,0,9,0,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step32885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32886⟩, True.intro⟩, True.intro⟩, step32887⟩, True.intro⟩, step32888⟩, True.intro⟩, True.intro⟩, step32889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13923 : Forces 15 137 12 [1,3,0,11,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step24796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24797⟩, True.intro⟩, True.intro⟩, step24798⟩, True.intro⟩, step24799⟩, True.intro⟩, True.intro⟩, step24800⟩, step24801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13924 : Forces 15 137 12 [1,3,0,0,10,11,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13925 : Forces 15 137 12 [1,3,0,0,10,0,9,11,6,8,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xeba72d4396918b40b59ca94629134618830c2),(406,p 0x75d396a18b48b5a0990628d2c518828c2),(675,p 0x1d5cb5a878c628b24318818c2),(135,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step13926 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,8,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step24802 : Forces 15 137 13 [1,3,0,0,10,0,9,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24803 : Forces 15 137 13 [1,3,12,0,10,0,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32890 : Forces 15 137 14 [1,3,0,12,10,0,9,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32891 : Forces 15 137 14 [1,3,13,12,10,0,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32892 : Forces 15 137 14 [1,3,0,12,10,13,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step32893 : Forces 15 137 14 [1,3,0,12,10,0,9,13,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step32894 : Forces 15 137 14 [1,3,0,12,10,0,9,0,6,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24804 : Forces 15 137 13 [1,3,0,12,10,0,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step32890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32891⟩, True.intro⟩, True.intro⟩, step32892⟩, True.intro⟩, step32893⟩, True.intro⟩, True.intro⟩, step32894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24805 : Forces 15 137 13 [1,3,0,0,10,12,9,0,6,8,0,11,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step24806 : Forces 15 137 13 [1,3,0,0,10,0,9,12,6,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24807 : Forces 15 137 13 [1,3,0,0,10,0,9,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13927 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step24802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24803⟩, step24804⟩, True.intro⟩, step24805⟩, True.intro⟩, step24806⟩, True.intro⟩, True.intro⟩, step24807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6029 : Forces 15 137 11 [1,3,0,0,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13922⟩, step13923⟩, True.intro⟩, step13924⟩, True.intro⟩, step13925⟩, True.intro⟩, True.intro⟩, step13926⟩, step13927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13928 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step13929 : Forces 15 137 12 [1,3,11,0,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step24808 : Forces 15 137 13 [1,3,0,11,0,10,9,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24809 : Forces 15 137 13 [1,3,12,11,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step24810 : Forces 15 137 13 [1,3,0,11,12,10,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24811 : Forces 15 137 13 [1,3,0,11,0,10,9,12,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step24812 : Forces 15 137 13 [1,3,0,11,0,10,9,0,6,8,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24813 : Forces 15 137 13 [1,3,0,11,0,10,9,0,6,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13930 : Forces 15 137 12 [1,3,0,11,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step24808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24809⟩, True.intro⟩, step24810⟩, True.intro⟩, True.intro⟩, step24811⟩, True.intro⟩, True.intro⟩, step24812⟩, step24813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13931 : Forces 15 137 12 [1,3,0,0,11,10,9,0,6,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13932 : Forces 15 137 12 [1,3,0,0,0,10,9,11,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step13933 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,8,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step13934 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,8,0,11,5,2] [] Required := by
  refine priced 10004 [(541,p 0x74e5a872d25ca41c520c4cf34618830c2),(180,p 0x74e5a872d25ca41c520c44f2c518828c2),(270,p 0x2d6b26420e2c91c318818c2),(360,p 0xb5ac4a102c91c318818c2)] ?_
  decide +kernel

theorem step6030 : Forces 15 137 11 [1,3,0,0,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13929⟩, step13930⟩, step13931⟩, True.intro⟩, True.intro⟩, step13932⟩, True.intro⟩, True.intro⟩, step13933⟩, step13934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6031 : Forces 15 137 11 [1,3,0,0,0,0,9,10,6,8,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step6032 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,8,10,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step13935 : Forces 15 137 12 [1,3,0,0,0,0,9,0,6,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b94839344f34518828c2),(2,p 0xe96b50b5a4a9283913cd24418820c2),(2,p 0xb5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step13936 : Forces 15 137 12 [1,3,11,0,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step24814 : Forces 15 137 13 [1,3,0,11,0,0,9,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24815 : Forces 15 137 13 [1,3,12,11,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step24816 : Forces 15 137 13 [1,3,0,11,12,0,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 10005 [(435,p 0x3a72d439692e520e548314398834518828c2),(435,p 0x3a72d431692a520e4c731439882c518828c2),(1739,p 0x10840631818c6)] ?_
  decide +kernel

theorem step32895 : Forces 15 137 14 [1,3,0,11,0,12,9,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32896 : Forces 15 137 14 [1,3,13,11,0,12,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32897 : Forces 15 137 14 [1,3,0,11,13,12,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step32898 : Forces 15 137 14 [1,3,0,11,0,12,9,13,6,8,0,10,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0x2d6b1629481c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step32899 : Forces 15 137 14 [1,3,0,11,0,12,9,0,6,8,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step24817 : Forces 15 137 13 [1,3,0,11,0,12,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step32895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32896⟩, True.intro⟩, step32897⟩, True.intro⟩, True.intro⟩, step32898⟩, True.intro⟩, True.intro⟩, step32899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24818 : Forces 15 137 13 [1,3,0,11,0,0,9,12,6,8,0,10,5,2] [] Required := by
  refine priced 10004 [(460,p 0x1d396a1ab48b5a0aa639482c518828c2),(230,p 0x1d396a1ab48b5a09a239482c518828c2),(115,p 0xe96b50b5a499e314824418820c2),(1034,p 0xb5ac79629481c318818c2)] ?_
  decide +kernel

theorem step24819 : Forces 15 137 13 [1,3,0,11,0,0,9,0,6,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13937 : Forces 15 137 12 [1,3,0,11,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step24814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24815⟩, True.intro⟩, step24816⟩, step24817⟩, True.intro⟩, step24818⟩, True.intro⟩, True.intro⟩, step24819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24820 : Forces 15 137 13 [1,3,0,0,11,0,9,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24821 : Forces 15 137 13 [1,3,12,0,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32900 : Forces 15 137 14 [1,3,0,12,11,0,9,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32901 : Forces 15 137 14 [1,3,13,12,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32902 : Forces 15 137 14 [1,3,0,12,11,13,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step32903 : Forces 15 137 14 [1,3,0,12,11,0,9,13,6,8,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0xe9cb50e5a45ad054931439882c518828c2),(1333,p 0xb5ac398c1c318818c2)] ?_
  decide +kernel

theorem step32904 : Forces 15 137 14 [1,3,0,12,11,0,9,0,6,8,13,10,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step24822 : Forces 15 137 13 [1,3,0,12,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step32900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32901⟩, True.intro⟩, True.intro⟩, step32902⟩, True.intro⟩, step32903⟩, True.intro⟩, True.intro⟩, step32904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24823 : Forces 15 137 13 [1,3,0,0,11,12,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step24824 : Forces 15 137 13 [1,3,0,0,11,0,9,12,6,8,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0a92628f2c518828c2),(666,p 0xb5ac78c628b1c318818c2),(667,p 0x2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step24825 : Forces 15 137 13 [1,3,0,0,11,0,9,0,6,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13938 : Forces 15 137 12 [1,3,0,0,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step24820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24821⟩, step24822⟩, True.intro⟩, step24823⟩, True.intro⟩, step24824⟩, True.intro⟩, True.intro⟩, step24825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13939 : Forces 15 137 12 [1,3,0,0,0,11,9,0,6,8,0,10,5,2] [] Required := by
  refine priced 10004 [(541,p 0x74e5a872d25ca41c520c4cf34618830c2),(180,p 0x74e5a872d25ca41c520c44f2c518828c2),(270,p 0x2d6b26420e2c91c318818c2),(360,p 0xb5ac4a102c91c318818c2)] ?_
  decide +kernel

theorem step13940 : Forces 15 137 12 [1,3,0,0,0,0,9,11,6,8,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step13941 : Forces 15 137 12 [1,3,0,0,0,0,9,0,6,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step6033 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step13935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13936⟩, step13937⟩, step13938⟩, step13939⟩, True.intro⟩, step13940⟩, True.intro⟩, True.intro⟩, step13941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2549 : Forces 15 137 10 [1,3,0,0,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6027⟩, step6028⟩, step6029⟩, step6030⟩, True.intro⟩, step6031⟩, True.intro⟩, True.intro⟩, step6032⟩, step6033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2550 : Forces 15 137 10 [1,3,0,0,0,0,0,9,6,8,0,0,5,2] [] Required := by
  refine priced 10000 [(42,p 0x3ae9cb50e5a472d05d54d134618830c2),(464,p 0x3ae9cb50e5a462d05d54d134618830c2),(85,p 0x3ae9cb50c5a45ad055344d2c518828c2),(337,p 0xeb25ad44cf34b24418820c2),(85,p 0x3a5ad644f34b1c318818c2),(84,p 0x3a5ad644f3491c318818c2),(84,p 0x3a5ad644d2c91c318818c2),(127,p 0x3a5ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step2551 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,8,9,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x3a7316398a1cc4975d544f34518828c2),(606,p 0x3a7316398a18c49755344f34518828c2),(151,p 0x3a7316398a18c4975533cd2c518828c2),(152,p 0x1cc61344f3491c318818c2),(151,p 0x18c6113cf2c91c318818c2),(152,p 0x3c631818c6)] ?_
  decide +kernel

theorem step2552 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,8,0,9,5,2] [] Required := by
  refine collision 8 10 11 13 14 ?_
  decide +kernel

theorem step2553 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ce98a49755344f34518828c2),(2,p 0x74e62cb96a4954d13cd24418820c2),(2,p 0xe630a94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step6034 : Forces 15 137 11 [1,3,9,0,0,0,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa9a278c41852082902),(2,p 0x3a73165cb524aa689e68841842082102),(2,p 0x731854a5249a279a2108)] ?_
  decide +kernel

theorem step6035 : Forces 15 137 11 [1,3,9,10,0,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d54d11ca40c51852882942),(1,p 0x3a73165cb524aa689e3148)] ?_
  decide +kernel

theorem step6036 : Forces 15 137 11 [1,3,9,0,10,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x1d398b3a72925d54c931478c41862083102),(2,p 0x1d398b2e5a925533c731458a41842082102),(1,p 0x18c60a52889e318c),(1,p 0xa52889e318c),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step13942 : Forces 15 137 12 [1,3,9,0,0,10,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step13943 : Forces 15 137 12 [1,3,9,11,0,10,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d31492ea92730f18a40c51862883142),(1,p 0xe9cc5992d492e992730f18a40c51852882942),(2,p 0x1d398b2e5a9255320e61e3148),(1,p 0x1d318b2e5a925511ce61a2948)] ?_
  decide +kernel

theorem step13944 : Forces 15 137 12 [1,3,9,0,11,10,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d39492ea92730939478c41862083102),(769,p 0x318c2239ce),(770,p 0x2239ce)] ?_
  decide +kernel

theorem step13945 : Forces 15 137 12 [1,3,9,0,0,10,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xe9cc59d39492e5a0e29062678c41862083102),(555,p 0xe9cc5972d492a4a0e21061e58841842082102),(556,p 0x74e62cb96a49325071e58841842082102),(833,p 0x52942108162108),(834,p 0x294a)] ?_
  decide +kernel

theorem step13946 : Forces 15 137 12 [1,3,9,0,0,10,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(143,p 0xe9cc59d394918a41728e62678c41862083102),(428,p 0xe9cc5992d4916a41320e61e68a41852082902),(858,p 0xe9cc5972d4914a41320e61e58841842082102),(428,p 0x14a50739c294a),(714,p 0x294a)] ?_
  decide +kernel

theorem step13947 : Forces 15 137 12 [1,3,9,0,0,10,0,0,6,11,8,0,5,2] [] Required := by
  refine priced 10002 [(526,p 0xe9cc58e62873125d728e62678c41862083102),(176,p 0xe9cc58e62873125d524e61e68c41852082902),(263,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step13948 : Forces 15 137 12 [1,3,9,0,0,10,0,0,6,0,8,11,5,2] [] Required := by
  refine priced 10000 [(1739,p 0x2e5a924d11ce61e58841842082102),(435,p 0x2e52924d11ce61a2108),(435,p 0x2a52924d11ce61a2108),(434,p 0xa94a4931ce71a2108)] ?_
  decide +kernel

theorem step6037 : Forces 15 137 11 [1,3,9,0,0,10,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13943⟩, step13944⟩, True.intro⟩, step13945⟩, step13946⟩, True.intro⟩, step13947⟩, True.intro⟩, step13948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6038 : Forces 15 137 11 [1,3,9,0,0,0,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9254941c89e58a41842082102),(1666,p 0x294a1a294a)] ?_
  decide +kernel

theorem step6039 : Forces 15 137 11 [1,3,9,0,0,0,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x6318294a1e6962108)] ?_
  decide +kernel

theorem step6040 : Forces 15 137 11 [1,3,9,0,0,0,0,0,6,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63089e6962108)] ?_
  decide +kernel

theorem step6041 : Forces 15 137 11 [1,3,9,0,0,0,0,0,6,0,8,10,5,2] [] Required := by
  refine priced 10001 [(98,p 0x74e524baeaa678e41862083102),(20,p 0x74e524baa9a678e41862083102),(98,p 0x74d524baa9a678e41862083102),(19,p 0x74d524baa9a268c41862083102),(196,p 0x74b524baa9a268c41852082902),(157,p 0x74b524aaa9a268c41852082902),(373,p 0x5cb524aa689e58a41842082102),(490,p 0x1729492689e6922106),(157,p 0x294a2279a294a)] ?_
  decide +kernel

theorem step2554 : Forces 15 137 10 [1,3,9,0,0,0,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step6034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6035⟩, step6036⟩, step6037⟩, step6038⟩, step6039⟩, True.intro⟩, step6040⟩, True.intro⟩, step6041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2555 : Forces 15 137 10 [1,3,0,9,0,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a731674c524baa9a2394834518828c2),(1,p 0x3a73165cb524aa689e314824418820c2)] ?_
  decide +kernel

end Pure15L137
