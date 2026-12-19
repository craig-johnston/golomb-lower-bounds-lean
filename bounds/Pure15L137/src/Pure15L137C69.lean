import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4514 : Forces 15 137 11 [1,3,0,6,0,0,0,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa9a2394834518828c2),(2,p 0x3ae96b50b5a4aa689e314824418820c2),(2,p 0x1d2d6b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step4515 : Forces 15 137 11 [1,3,10,6,0,0,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d54d11ca40c51852882942),(2,p 0x3ae96b50b5a4aa689e3148),(2,p 0x1d2d6b2689e314a)] ?_
  decide +kernel

theorem step4516 : Forces 15 137 11 [1,3,0,6,10,0,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 9996 [(121,p 0x1d74e5a86ad25d5549314418834618830c2),(727,p 0x1d74e5a862d25d54c8314398834518828c2),(182,p 0xeb25ad45533c731431882c418820c2),(243,p 0x318c2239ce)] ?_
  decide +kernel

theorem step9889 : Forces 15 137 12 [1,3,0,6,0,10,0,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step9890 : Forces 15 137 12 [1,3,11,6,0,10,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step9891 : Forces 15 137 12 [1,3,0,6,11,10,0,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step18874 : Forces 15 137 13 [1,3,0,6,0,10,11,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18875 : Forces 15 137 13 [1,3,12,6,0,10,11,0,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step18876 : Forces 15 137 13 [1,3,0,6,12,10,11,0,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step29362 : Forces 15 137 14 [1,3,0,6,0,10,11,12,8,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step29363 : Forces 15 137 14 [1,3,13,6,0,10,11,12,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step29364 : Forces 15 137 14 [1,3,0,6,13,10,11,12,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step29365 : Forces 15 137 14 [1,3,0,6,0,10,11,12,8,9,13,0,5,2] [] Required := by
  refine priced 9998 [(107,p 0xe9cc58e628731231882641483c618830c2),(214,p 0x74e62c731439892239483c618830c2),(107,p 0x74e62c7314398922394834618830c2),(53,p 0x74e62c731435892239482c418820c2),(695,p 0x1d398b1e314824418820c2)] ?_
  decide +kernel

theorem step29366 : Forces 15 137 14 [1,3,0,6,0,10,11,12,8,9,0,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step18877 : Forces 15 137 13 [1,3,0,6,0,10,11,12,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29363⟩, True.intro⟩, step29364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29365⟩, step29366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18878 : Forces 15 137 13 [1,3,0,6,0,10,11,0,8,9,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18879 : Forces 15 137 13 [1,3,0,6,0,10,11,0,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step9892 : Forces 15 137 12 [1,3,0,6,0,10,11,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18875⟩, True.intro⟩, step18876⟩, True.intro⟩, True.intro⟩, step18877⟩, True.intro⟩, True.intro⟩, step18878⟩, step18879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18880 : Forces 15 137 13 [1,3,0,6,0,10,0,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18881 : Forces 15 137 13 [1,3,12,6,0,10,0,11,8,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step18882 : Forces 15 137 13 [1,3,0,6,12,10,0,11,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step18883 : Forces 15 137 13 [1,3,0,6,0,10,12,11,8,9,0,0,5,2] [] Required := by
  refine priced 84 [(4,p 0x3ae9cb50e5a462d02d6726414834618830c2),(3,p 0xeb65ad42d691a314824418820c2),(3,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step18884 : Forces 15 137 13 [1,3,0,6,0,10,0,11,8,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18885 : Forces 15 137 13 [1,3,0,6,0,10,0,11,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9893 : Forces 15 137 12 [1,3,0,6,0,10,0,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18881⟩, True.intro⟩, step18882⟩, True.intro⟩, step18883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18884⟩, step18885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9894 : Forces 15 137 12 [1,3,0,6,0,10,0,0,8,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125d524e622394834518828c2),(1,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step18886 : Forces 15 137 13 [1,3,0,6,0,10,0,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18887 : Forces 15 137 13 [1,3,12,6,0,10,0,0,8,9,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18888 : Forces 15 137 13 [1,3,0,6,12,10,0,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29367 : Forces 15 137 14 [1,3,0,6,0,10,12,0,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29368 : Forces 15 137 14 [1,3,13,6,0,10,12,0,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29369 : Forces 15 137 14 [1,3,0,6,13,10,12,0,8,9,0,11,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step35729 : Forces 15 137 15 [1,3,0,6,0,10,12,13,8,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35730 : Forces 15 137 15 [1,3,14,6,0,10,12,13,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35731 : Forces 15 137 15 [1,3,0,6,14,10,12,13,8,9,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step35732 : Forces 15 137 15 [1,3,0,6,0,10,12,13,8,9,14,11,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step29370 : Forces 15 137 14 [1,3,0,6,0,10,12,13,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step35729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35730⟩, True.intro⟩, step35731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29371 : Forces 15 137 14 [1,3,0,6,0,10,12,0,8,9,13,11,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step18889 : Forces 15 137 13 [1,3,0,6,0,10,12,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29368⟩, True.intro⟩, step29369⟩, True.intro⟩, True.intro⟩, step29370⟩, True.intro⟩, True.intro⟩, step29371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29372 : Forces 15 137 14 [1,3,0,6,0,10,0,12,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29373 : Forces 15 137 14 [1,3,13,6,0,10,0,12,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29374 : Forces 15 137 14 [1,3,0,6,13,10,0,12,8,9,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step35733 : Forces 15 137 15 [1,3,0,6,0,10,13,12,8,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35734 : Forces 15 137 15 [1,3,14,6,0,10,13,12,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35735 : Forces 15 137 15 [1,3,0,6,14,10,13,12,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step35736 : Forces 15 137 15 [1,3,0,6,0,10,13,12,8,9,14,11,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step29375 : Forces 15 137 14 [1,3,0,6,0,10,13,12,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step35733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35734⟩, True.intro⟩, step35735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29376 : Forces 15 137 14 [1,3,0,6,0,10,0,12,8,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step18890 : Forces 15 137 13 [1,3,0,6,0,10,0,12,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29373⟩, True.intro⟩, step29374⟩, True.intro⟩, step29375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18891 : Forces 15 137 13 [1,3,0,6,0,10,0,0,8,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9895 : Forces 15 137 12 [1,3,0,6,0,10,0,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step18886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18887⟩, True.intro⟩, step18888⟩, True.intro⟩, step18889⟩, step18890⟩, True.intro⟩, True.intro⟩, step18891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4517 : Forces 15 137 11 [1,3,0,6,0,10,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9890⟩, True.intro⟩, step9891⟩, True.intro⟩, step9892⟩, step9893⟩, True.intro⟩, True.intro⟩, step9894⟩, step9895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9896 : Forces 15 137 12 [1,3,0,6,0,0,10,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9897 : Forces 15 137 12 [1,3,11,6,0,0,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step9898 : Forces 15 137 12 [1,3,0,6,11,0,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step18892 : Forces 15 137 13 [1,3,0,6,0,11,10,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18893 : Forces 15 137 13 [1,3,12,6,0,11,10,0,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step18894 : Forces 15 137 13 [1,3,0,6,12,11,10,0,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step29377 : Forces 15 137 14 [1,3,0,6,0,11,10,12,8,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step29378 : Forces 15 137 14 [1,3,13,6,0,11,10,12,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step29379 : Forces 15 137 14 [1,3,0,6,13,11,10,12,8,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step29380 : Forces 15 137 14 [1,3,0,6,0,11,10,12,8,9,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step29381 : Forces 15 137 14 [1,3,0,6,0,11,10,12,8,9,0,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step18895 : Forces 15 137 13 [1,3,0,6,0,11,10,12,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29378⟩, True.intro⟩, step29379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29380⟩, step29381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18896 : Forces 15 137 13 [1,3,0,6,0,11,10,0,8,9,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18897 : Forces 15 137 13 [1,3,0,6,0,11,10,0,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step9899 : Forces 15 137 12 [1,3,0,6,0,11,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18893⟩, True.intro⟩, step18894⟩, True.intro⟩, True.intro⟩, step18895⟩, True.intro⟩, True.intro⟩, step18896⟩, step18897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18898 : Forces 15 137 13 [1,3,0,6,0,0,10,11,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a09a2394834518828c2),(2,p 0x3ae96b50b5a489e314824418820c2),(2,p 0x1d2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step18899 : Forces 15 137 13 [1,3,12,6,0,0,10,11,8,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step18900 : Forces 15 137 13 [1,3,0,6,12,0,10,11,8,9,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x3ae9cb50c5a45ad04c8314398834518828c2),(172,p 0x1d74c5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step18901 : Forces 15 137 13 [1,3,0,6,0,12,10,11,8,9,0,0,5,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(618,p 0x1d74e5a862d22d682239482c518828c2),(494,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step18902 : Forces 15 137 13 [1,3,0,6,0,0,10,11,8,9,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step18903 : Forces 15 137 13 [1,3,0,6,0,0,10,11,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9900 : Forces 15 137 12 [1,3,0,6,0,0,10,11,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18899⟩, True.intro⟩, step18900⟩, step18901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18902⟩, step18903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9901 : Forces 15 137 12 [1,3,0,6,0,0,10,0,8,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125ca41c9a2394834518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step18904 : Forces 15 137 13 [1,3,0,6,0,0,10,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step18905 : Forces 15 137 13 [1,3,12,6,0,0,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18906 : Forces 15 137 13 [1,3,0,6,12,0,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29382 : Forces 15 137 14 [1,3,0,6,0,12,10,0,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29383 : Forces 15 137 14 [1,3,13,6,0,12,10,0,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29384 : Forces 15 137 14 [1,3,0,6,13,12,10,0,8,9,0,11,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step35737 : Forces 15 137 15 [1,3,0,6,0,12,10,13,8,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35738 : Forces 15 137 15 [1,3,14,6,0,12,10,13,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35739 : Forces 15 137 15 [1,3,0,6,14,12,10,13,8,9,0,11,5,2] [] Required := by
  refine priced 51 [(2,p 0xe9cb50e5a45ad034618830c2),(2,p 0xe9cb50d5a45ad034618830c2),(1,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step35740 : Forces 15 137 15 [1,3,0,6,0,12,10,13,8,9,14,11,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step29385 : Forces 15 137 14 [1,3,0,6,0,12,10,13,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step35737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35738⟩, True.intro⟩, step35739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29386 : Forces 15 137 14 [1,3,0,6,0,12,10,0,8,9,13,11,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step18907 : Forces 15 137 13 [1,3,0,6,0,12,10,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29383⟩, True.intro⟩, step29384⟩, True.intro⟩, True.intro⟩, step29385⟩, True.intro⟩, True.intro⟩, step29386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29387 : Forces 15 137 14 [1,3,0,6,0,0,10,12,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29388 : Forces 15 137 14 [1,3,13,6,0,0,10,12,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29389 : Forces 15 137 14 [1,3,0,6,13,0,10,12,8,9,0,11,5,2] [] Required := by
  refine priced 10003 [(208,p 0xe9cb50e5a45ad0549314418834618830c2),(209,p 0xe9cb50c5a45ad04c831439882c518828c2),(625,p 0x74d5a85ad24c731439882c518828c2)] ?_
  decide +kernel

theorem step35741 : Forces 15 137 15 [1,3,0,6,0,13,10,12,8,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35742 : Forces 15 137 15 [1,3,14,6,0,13,10,12,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35743 : Forces 15 137 15 [1,3,0,6,14,13,10,12,8,9,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step35744 : Forces 15 137 15 [1,3,0,6,0,13,10,12,8,9,14,11,5,2] [] Required := by
  refine collision 6 9 10 13 30 ?_
  decide +kernel

theorem step29390 : Forces 15 137 14 [1,3,0,6,0,13,10,12,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step35741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35742⟩, True.intro⟩, step35743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29391 : Forces 15 137 14 [1,3,0,6,0,0,10,12,8,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step18908 : Forces 15 137 13 [1,3,0,6,0,0,10,12,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29388⟩, True.intro⟩, step29389⟩, step29390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18909 : Forces 15 137 13 [1,3,0,6,0,0,10,0,8,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9902 : Forces 15 137 12 [1,3,0,6,0,0,10,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step18904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18905⟩, True.intro⟩, step18906⟩, step18907⟩, True.intro⟩, step18908⟩, True.intro⟩, True.intro⟩, step18909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4518 : Forces 15 137 11 [1,3,0,6,0,0,10,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9897⟩, True.intro⟩, step9898⟩, step9899⟩, True.intro⟩, step9900⟩, True.intro⟩, True.intro⟩, step9901⟩, step9902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9903 : Forces 15 137 12 [1,3,0,6,0,0,0,10,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a9a2394834518828c2),(2,p 0xeba5ad42d692689e314824418820c2),(2,p 0x74b5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step9904 : Forces 15 137 12 [1,3,11,6,0,0,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step9905 : Forces 15 137 12 [1,3,0,6,11,0,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step18910 : Forces 15 137 13 [1,3,0,6,0,11,0,10,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18911 : Forces 15 137 13 [1,3,12,6,0,11,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step18912 : Forces 15 137 13 [1,3,0,6,12,11,0,10,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step18913 : Forces 15 137 13 [1,3,0,6,0,11,12,10,8,9,0,0,5,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(618,p 0x1d74e5a862d22d682239482c518828c2),(494,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step18914 : Forces 15 137 13 [1,3,0,6,0,11,0,10,8,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18915 : Forces 15 137 13 [1,3,0,6,0,11,0,10,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step9906 : Forces 15 137 12 [1,3,0,6,0,11,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18911⟩, True.intro⟩, step18912⟩, True.intro⟩, step18913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18914⟩, step18915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9907 : Forces 15 137 12 [1,3,0,6,0,0,11,10,8,9,0,0,5,2] [] Required := by
  refine priced 10003 [(290,p 0xeba72d4396918b40b59caa6414834618830c2),(435,p 0x75d396a18b48b5a0aa239482c518828c2),(434,p 0x1d5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step9908 : Forces 15 137 12 [1,3,0,6,0,0,0,10,8,9,11,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x74e62c731439892aaa6414834618830c2),(164,p 0x74e62c731431892a9a2394834518828c2),(164,p 0x74e62c731431892a99e394834518828c2),(164,p 0x3a7316398a2a99e39482c518828c2),(109,p 0x3a7316318a2a99e39482c518828c2),(55,p 0x3a7316318a2a99e394824418820c2),(328,p 0x1d398b2689a314824418820c2),(163,p 0x318c1e318c)] ?_
  decide +kernel

theorem step9909 : Forces 15 137 12 [1,3,0,6,0,0,0,10,8,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4519 : Forces 15 137 11 [1,3,0,6,0,0,0,10,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9904⟩, True.intro⟩, step9905⟩, step9906⟩, step9907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9908⟩, step9909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4520 : Forces 15 137 11 [1,3,0,6,0,0,0,0,8,9,10,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x1d398b1cc50e624baaaa6414834618830c2),(164,p 0x1d398b1cc50c624baa9a2394834518828c2),(164,p 0x1d398b1cc50c624baa99e394834518828c2),(164,p 0xe9cc58e628aaa99e39482c518828c2),(109,p 0xe9cc58c628aaa99e39482c518828c2),(55,p 0xe9cc58c628aaa99e394824418820c2),(328,p 0x74e62caa689a314824418820c2),(163,p 0xc63089e318c)] ?_
  decide +kernel

theorem step4521 : Forces 15 137 11 [1,3,0,6,0,0,0,0,8,9,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step2217 : Forces 15 137 10 [1,3,0,6,0,0,0,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4515⟩, True.intro⟩, step4516⟩, step4517⟩, step4518⟩, step4519⟩, True.intro⟩, True.intro⟩, step4520⟩, step4521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2218 : Forces 15 137 10 [1,3,0,6,0,0,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a731674c524baa9a2394834518828c2),(1,p 0x3a73165cb524aa689e314824418820c2)] ?_
  decide +kernel

theorem step4522 : Forces 15 137 11 [1,3,0,6,0,0,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa9a2394834518828c2),(2,p 0x1d5cb524aa689e314824418820c2),(2,p 0x5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step4523 : Forces 15 137 11 [1,3,10,6,0,0,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 2 4 11 14 16 ?_
  decide +kernel

theorem step4524 : Forces 15 137 11 [1,3,0,6,10,0,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 11 14 16 ?_
  decide +kernel

theorem step9910 : Forces 15 137 12 [1,3,0,6,0,10,0,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step9911 : Forces 15 137 12 [1,3,11,6,0,10,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9912 : Forces 15 137 12 [1,3,0,6,11,10,0,0,8,0,0,9,5,2] [] Required := by
  refine priced 10006 [(313,p 0x75d31492ea92730939441c834618830c2),(312,p 0x75d31492ea92730839439c834518828c2),(313,p 0x75d31492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step18916 : Forces 15 137 13 [1,3,0,6,0,10,11,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18917 : Forces 15 137 13 [1,3,12,6,0,10,11,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18918 : Forces 15 137 13 [1,3,0,6,12,10,11,0,8,0,0,9,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step29392 : Forces 15 137 14 [1,3,0,6,0,10,11,12,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29393 : Forces 15 137 14 [1,3,13,6,0,10,11,12,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29394 : Forces 15 137 14 [1,3,0,6,13,10,11,12,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step29395 : Forces 15 137 14 [1,3,0,6,0,10,11,12,8,13,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29396 : Forces 15 137 14 [1,3,0,6,0,10,11,12,8,0,13,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step18919 : Forces 15 137 13 [1,3,0,6,0,10,11,12,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step29392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29393⟩, True.intro⟩, step29394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29395⟩, step29396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29397 : Forces 15 137 14 [1,3,0,6,0,10,11,0,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29398 : Forces 15 137 14 [1,3,13,6,0,10,11,0,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29399 : Forces 15 137 14 [1,3,0,6,13,10,11,0,8,12,0,9,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step29400 : Forces 15 137 14 [1,3,0,6,0,10,11,13,8,12,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29401 : Forces 15 137 14 [1,3,0,6,0,10,11,0,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18920 : Forces 15 137 13 [1,3,0,6,0,10,11,0,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29398⟩, True.intro⟩, step29399⟩, True.intro⟩, True.intro⟩, step29400⟩, True.intro⟩, True.intro⟩, step29401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18921 : Forces 15 137 13 [1,3,0,6,0,10,11,0,8,0,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step9913 : Forces 15 137 12 [1,3,0,6,0,10,11,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18917⟩, True.intro⟩, step18918⟩, True.intro⟩, True.intro⟩, step18919⟩, True.intro⟩, step18920⟩, step18921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18922 : Forces 15 137 13 [1,3,0,6,0,10,0,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18923 : Forces 15 137 13 [1,3,12,6,0,10,0,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18924 : Forces 15 137 13 [1,3,0,6,12,10,0,11,8,0,0,9,5,2] [] Required := by
  refine priced 99 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(2,p 0x3ae98a48b520a92730939441c834618830c2),(1,p 0x1d64a52452904c839839ca2c518828c2),(2,p 0x1d5ca52452904c839839ca24418820c2),(1,p 0xeae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step29402 : Forces 15 137 14 [1,3,0,6,0,10,12,11,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29403 : Forces 15 137 14 [1,3,13,6,0,10,12,11,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29404 : Forces 15 137 14 [1,3,0,6,13,10,12,11,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step38635 : Forces 15 137 16 [1,3,0,6,0,10,12,11,8,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38636 : Forces 15 137 16 [1,3,15,6,0,10,12,11,8,13,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step38637 : Forces 15 137 16 [1,3,0,6,15,10,12,11,8,13,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38638 : Forces 15 137 16 [1,3,0,6,0,10,12,11,8,13,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35745 : Forces 15 137 15 [1,3,0,6,0,10,12,11,8,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step38635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38636⟩, True.intro⟩, step38637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29405 : Forces 15 137 14 [1,3,0,6,0,10,12,11,8,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35745
  decide +kernel

theorem step29406 : Forces 15 137 14 [1,3,0,6,0,10,12,11,8,0,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step18925 : Forces 15 137 13 [1,3,0,6,0,10,12,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step29402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29403⟩, True.intro⟩, step29404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29405⟩, step29406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29407 : Forces 15 137 14 [1,3,0,6,0,10,0,11,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29408 : Forces 15 137 14 [1,3,13,6,0,10,0,11,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29409 : Forces 15 137 14 [1,3,0,6,13,10,0,11,8,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step38639 : Forces 15 137 16 [1,3,0,6,0,10,13,11,8,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38640 : Forces 15 137 16 [1,3,15,6,0,10,13,11,8,12,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step38641 : Forces 15 137 16 [1,3,0,6,15,10,13,11,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step38642 : Forces 15 137 16 [1,3,0,6,0,10,13,11,8,12,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step35746 : Forces 15 137 15 [1,3,0,6,0,10,13,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step38639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38640⟩, True.intro⟩, step38641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29410 : Forces 15 137 14 [1,3,0,6,0,10,13,11,8,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35746
  decide +kernel

theorem step29411 : Forces 15 137 14 [1,3,0,6,0,10,0,11,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18926 : Forces 15 137 13 [1,3,0,6,0,10,0,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29408⟩, True.intro⟩, step29409⟩, True.intro⟩, step29410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18927 : Forces 15 137 13 [1,3,0,6,0,10,0,11,8,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9914 : Forces 15 137 12 [1,3,0,6,0,10,0,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18923⟩, True.intro⟩, step18924⟩, True.intro⟩, step18925⟩, True.intro⟩, True.intro⟩, step18926⟩, step18927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18928 : Forces 15 137 13 [1,3,0,6,0,10,0,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18929 : Forces 15 137 13 [1,3,12,6,0,10,0,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18930 : Forces 15 137 13 [1,3,0,6,12,10,0,0,8,11,0,9,5,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step29412 : Forces 15 137 14 [1,3,0,6,0,10,12,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29413 : Forces 15 137 14 [1,3,13,6,0,10,12,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29414 : Forces 15 137 14 [1,3,0,6,13,10,12,0,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38643 : Forces 15 137 16 [1,3,0,6,0,10,12,13,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38644 : Forces 15 137 16 [1,3,15,6,0,10,12,13,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step38645 : Forces 15 137 16 [1,3,0,6,15,10,12,13,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38646 : Forces 15 137 16 [1,3,0,6,0,10,12,13,8,11,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step35747 : Forces 15 137 15 [1,3,0,6,0,10,12,13,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38644⟩, True.intro⟩, step38645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29415 : Forces 15 137 14 [1,3,0,6,0,10,12,13,8,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35747
  decide +kernel

theorem step29416 : Forces 15 137 14 [1,3,0,6,0,10,12,0,8,11,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step18931 : Forces 15 137 13 [1,3,0,6,0,10,12,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29413⟩, True.intro⟩, step29414⟩, True.intro⟩, True.intro⟩, step29415⟩, True.intro⟩, True.intro⟩, step29416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29417 : Forces 15 137 14 [1,3,0,6,0,10,0,12,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29418 : Forces 15 137 14 [1,3,13,6,0,10,0,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29419 : Forces 15 137 14 [1,3,0,6,13,10,0,12,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38647 : Forces 15 137 16 [1,3,0,6,0,10,13,12,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38648 : Forces 15 137 16 [1,3,15,6,0,10,13,12,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step38649 : Forces 15 137 16 [1,3,0,6,15,10,13,12,8,11,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step38650 : Forces 15 137 16 [1,3,0,6,0,10,13,12,8,11,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step35748 : Forces 15 137 15 [1,3,0,6,0,10,13,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38648⟩, True.intro⟩, step38649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29420 : Forces 15 137 14 [1,3,0,6,0,10,13,12,8,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35748
  decide +kernel

theorem step29421 : Forces 15 137 14 [1,3,0,6,0,10,0,12,8,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18932 : Forces 15 137 13 [1,3,0,6,0,10,0,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29418⟩, True.intro⟩, step29419⟩, True.intro⟩, step29420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18933 : Forces 15 137 13 [1,3,0,6,0,10,0,0,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9915 : Forces 15 137 12 [1,3,0,6,0,10,0,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18929⟩, True.intro⟩, step18930⟩, True.intro⟩, step18931⟩, step18932⟩, True.intro⟩, True.intro⟩, step18933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9916 : Forces 15 137 12 [1,3,0,6,0,10,0,0,8,0,11,9,5,2] [] Required := by
  refine priced 9997 [(222,p 0x3a72925d524e626394834618830c2),(222,p 0x3a72925d324e62239482c518828c2),(889,p 0x2e5a9255320e61e314824418820c2),(223,p 0x44739c294a)] ?_
  decide +kernel

theorem step4525 : Forces 15 137 11 [1,3,0,6,0,10,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9911⟩, True.intro⟩, step9912⟩, True.intro⟩, step9913⟩, step9914⟩, True.intro⟩, step9915⟩, step9916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9917 : Forces 15 137 12 [1,3,0,6,0,0,10,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9918 : Forces 15 137 12 [1,3,11,6,0,0,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9919 : Forces 15 137 12 [1,3,0,6,11,0,10,0,8,0,0,9,5,2] [] Required := by
  refine priced 61 [(4,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2),(1,p 0x7592d492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step18934 : Forces 15 137 13 [1,3,0,6,0,11,10,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18935 : Forces 15 137 13 [1,3,12,6,0,11,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18936 : Forces 15 137 13 [1,3,0,6,12,11,10,0,8,0,0,9,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step29422 : Forces 15 137 14 [1,3,0,6,0,11,10,12,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29423 : Forces 15 137 14 [1,3,13,6,0,11,10,12,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29424 : Forces 15 137 14 [1,3,0,6,13,11,10,12,8,0,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step29425 : Forces 15 137 14 [1,3,0,6,0,11,10,12,8,13,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29426 : Forces 15 137 14 [1,3,0,6,0,11,10,12,8,0,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step18937 : Forces 15 137 13 [1,3,0,6,0,11,10,12,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step29422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29423⟩, True.intro⟩, step29424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29425⟩, step29426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29427 : Forces 15 137 14 [1,3,0,6,0,11,10,0,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29428 : Forces 15 137 14 [1,3,13,6,0,11,10,0,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29429 : Forces 15 137 14 [1,3,0,6,13,11,10,0,8,12,0,9,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step29430 : Forces 15 137 14 [1,3,0,6,0,11,10,13,8,12,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29431 : Forces 15 137 14 [1,3,0,6,0,11,10,0,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18938 : Forces 15 137 13 [1,3,0,6,0,11,10,0,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29428⟩, True.intro⟩, step29429⟩, True.intro⟩, True.intro⟩, step29430⟩, True.intro⟩, True.intro⟩, step29431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18939 : Forces 15 137 13 [1,3,0,6,0,11,10,0,8,0,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step9920 : Forces 15 137 12 [1,3,0,6,0,11,10,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18935⟩, True.intro⟩, step18936⟩, True.intro⟩, True.intro⟩, step18937⟩, True.intro⟩, step18938⟩, step18939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18940 : Forces 15 137 13 [1,3,0,6,0,0,10,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step18941 : Forces 15 137 13 [1,3,12,6,0,0,10,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18942 : Forces 15 137 13 [1,3,0,6,12,0,10,11,8,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step29432 : Forces 15 137 14 [1,3,0,6,0,12,10,11,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29433 : Forces 15 137 14 [1,3,13,6,0,12,10,11,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29434 : Forces 15 137 14 [1,3,0,6,13,12,10,11,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29435 : Forces 15 137 14 [1,3,0,6,0,12,10,11,8,13,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29436 : Forces 15 137 14 [1,3,0,6,0,12,10,11,8,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step18943 : Forces 15 137 13 [1,3,0,6,0,12,10,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step29432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29433⟩, True.intro⟩, step29434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29435⟩, step29436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29437 : Forces 15 137 14 [1,3,0,6,0,0,10,11,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29438 : Forces 15 137 14 [1,3,13,6,0,0,10,11,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29439 : Forces 15 137 14 [1,3,0,6,13,0,10,11,8,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step38651 : Forces 15 137 16 [1,3,0,6,0,13,10,11,8,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38652 : Forces 15 137 16 [1,3,15,6,0,13,10,11,8,12,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step38653 : Forces 15 137 16 [1,3,0,6,15,13,10,11,8,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step38654 : Forces 15 137 16 [1,3,0,6,0,13,10,11,8,12,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step35749 : Forces 15 137 15 [1,3,0,6,0,13,10,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step38651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38652⟩, True.intro⟩, step38653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29440 : Forces 15 137 14 [1,3,0,6,0,13,10,11,8,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35749
  decide +kernel

theorem step29441 : Forces 15 137 14 [1,3,0,6,0,0,10,11,8,12,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step18944 : Forces 15 137 13 [1,3,0,6,0,0,10,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29438⟩, True.intro⟩, step29439⟩, step29440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18945 : Forces 15 137 13 [1,3,0,6,0,0,10,11,8,0,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step9921 : Forces 15 137 12 [1,3,0,6,0,0,10,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18941⟩, True.intro⟩, step18942⟩, step18943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18944⟩, step18945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18946 : Forces 15 137 13 [1,3,0,6,0,0,10,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step18947 : Forces 15 137 13 [1,3,12,6,0,0,10,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18948 : Forces 15 137 13 [1,3,0,6,12,0,10,0,8,11,0,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x3a72d431692a520e4c831439882c518828c2),(370,p 0x3a62d42d692a520e4c731439882c518828c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step29442 : Forces 15 137 14 [1,3,0,6,0,12,10,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29443 : Forces 15 137 14 [1,3,13,6,0,12,10,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29444 : Forces 15 137 14 [1,3,0,6,13,12,10,0,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38655 : Forces 15 137 16 [1,3,0,6,0,12,10,13,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38656 : Forces 15 137 16 [1,3,15,6,0,12,10,13,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step38657 : Forces 15 137 16 [1,3,0,6,15,12,10,13,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38658 : Forces 15 137 16 [1,3,0,6,0,12,10,13,8,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35750 : Forces 15 137 15 [1,3,0,6,0,12,10,13,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38656⟩, True.intro⟩, step38657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29445 : Forces 15 137 14 [1,3,0,6,0,12,10,13,8,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35750
  decide +kernel

theorem step29446 : Forces 15 137 14 [1,3,0,6,0,12,10,0,8,11,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step18949 : Forces 15 137 13 [1,3,0,6,0,12,10,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29443⟩, True.intro⟩, step29444⟩, True.intro⟩, True.intro⟩, step29445⟩, True.intro⟩, True.intro⟩, step29446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29447 : Forces 15 137 14 [1,3,0,6,0,0,10,12,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29448 : Forces 15 137 14 [1,3,13,6,0,0,10,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29449 : Forces 15 137 14 [1,3,0,6,13,0,10,12,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38659 : Forces 15 137 16 [1,3,0,6,0,13,10,12,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38660 : Forces 15 137 16 [1,3,15,6,0,13,10,12,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42088 : Forces 15 137 18 [1,3,0,6,15,13,10,12,8,11,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42089 : Forces 15 137 18 [1,3,17,6,15,13,10,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step42090 : Forces 15 137 18 [1,3,0,6,15,13,10,12,8,11,17,9,5,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step40550 : Forces 15 137 17 [1,3,0,6,15,13,10,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step42088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38661 : Forces 15 137 16 [1,3,0,6,15,13,10,12,8,11,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40550
  decide +kernel

theorem step38662 : Forces 15 137 16 [1,3,0,6,0,13,10,12,8,11,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step35751 : Forces 15 137 15 [1,3,0,6,0,13,10,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38660⟩, True.intro⟩, step38661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29450 : Forces 15 137 14 [1,3,0,6,0,13,10,12,8,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35751
  decide +kernel

theorem step29451 : Forces 15 137 14 [1,3,0,6,0,0,10,12,8,11,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step18950 : Forces 15 137 13 [1,3,0,6,0,0,10,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29448⟩, True.intro⟩, step29449⟩, step29450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18951 : Forces 15 137 13 [1,3,0,6,0,0,10,0,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9922 : Forces 15 137 12 [1,3,0,6,0,0,10,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18947⟩, True.intro⟩, step18948⟩, step18949⟩, True.intro⟩, step18950⟩, True.intro⟩, True.intro⟩, step18951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9923 : Forces 15 137 12 [1,3,0,6,0,0,10,0,8,0,11,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a62925ca41c9a2394834518828c2),(1,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step4526 : Forces 15 137 11 [1,3,0,6,0,0,10,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9918⟩, True.intro⟩, step9919⟩, step9920⟩, True.intro⟩, step9921⟩, True.intro⟩, step9922⟩, step9923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
