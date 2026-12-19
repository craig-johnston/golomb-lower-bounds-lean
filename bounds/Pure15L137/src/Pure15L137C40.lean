import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4021 : Forces 15 137 11 [1,3,0,9,0,0,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a2394834518828c2),(2,p 0x3aeae5a9254941c89e314824418820c2),(2,p 0xeaea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step4022 : Forces 15 137 11 [1,3,10,9,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(361,p 0x1d75d31492e520e4d11ca40c51852882942),(241,p 0x1d7592d492e520e4cf18a40a51852882942),(121,p 0x1d7592d492a4a0e3cf18a40a51852882942),(241,p 0x1d7572d492a4a0e3cf18a40a51852882942),(602,p 0x3acae52924c941c7962948)] ?_
  decide +kernel

theorem step4023 : Forces 15 137 11 [1,3,0,9,10,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x1d75d31492e520e4c8314398834518828c2),(527,p 0x1d75931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8964 : Forces 15 137 12 [1,3,0,9,0,10,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step8965 : Forces 15 137 12 [1,3,11,9,0,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step8966 : Forces 15 137 12 [1,3,0,9,11,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10005 [(400,p 0xebae9ca4992d0714830a4144a083c718838c2),(267,p 0xebae9aa495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step8967 : Forces 15 137 12 [1,3,0,9,0,10,7,11,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0xebae9ca48c5205a8e29462a51483c718838c2),(1177,p 0x3aeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step17856 : Forces 15 137 13 [1,3,0,9,0,10,7,0,5,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17857 : Forces 15 137 13 [1,3,12,9,0,10,7,0,5,11,0,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step17858 : Forces 15 137 13 [1,3,0,9,12,10,7,0,5,11,0,0,6,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17859 : Forces 15 137 13 [1,3,0,9,0,10,7,12,5,11,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step17860 : Forces 15 137 13 [1,3,0,9,0,10,7,0,5,11,12,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x74e62c731439892e5a0e29062239483c618830c2),(80,p 0x74e62c731439892e5a0e290622394824418820c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28776 : Forces 15 137 14 [1,3,0,9,0,10,7,0,5,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28777 : Forces 15 137 14 [1,3,13,9,0,10,7,0,5,11,0,12,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step28778 : Forces 15 137 14 [1,3,0,9,13,10,7,0,5,11,0,12,6,2] [] Required := by
  refine priced 9999 [(208,p 0x1d396a1cb4992d0714830a4144a083c718838c2),(209,p 0x1d396a1cb497290714830941442083c718838c2),(416,p 0xe9cb50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step28779 : Forces 15 137 14 [1,3,0,9,0,10,7,13,5,11,0,12,6,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step28780 : Forces 15 137 14 [1,3,0,9,0,10,7,0,5,11,13,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17861 : Forces 15 137 13 [1,3,0,9,0,10,7,0,5,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step28776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28777⟩, True.intro⟩, step28778⟩, True.intro⟩, True.intro⟩, step28779⟩, True.intro⟩, True.intro⟩, step28780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8968 : Forces 15 137 12 [1,3,0,9,0,10,7,0,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step17856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17857⟩, True.intro⟩, step17858⟩, True.intro⟩, True.intro⟩, step17859⟩, True.intro⟩, True.intro⟩, step17860⟩, step17861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8969 : Forces 15 137 12 [1,3,0,9,0,10,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8970 : Forces 15 137 12 [1,3,0,9,0,10,7,0,5,0,0,11,6,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step4024 : Forces 15 137 11 [1,3,0,9,0,10,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8965⟩, True.intro⟩, step8966⟩, True.intro⟩, True.intro⟩, step8967⟩, True.intro⟩, step8968⟩, step8969⟩, step8970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4025 : Forces 15 137 11 [1,3,0,9,0,0,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(573,p 0x1d75b314916a40a51c9a239482c518828c2),(52,p 0x1d7592d4914a40a51c9a239482c518828c2),(156,p 0x1d7592d4914a40a51c99e31482c518828c2),(52,p 0x1d7572d4914a40a51c99e31482c518828c2),(417,p 0x1d7572d4914a40a51c99e314824418820c2)] ?_
  decide +kernel

theorem step8971 : Forces 15 137 12 [1,3,0,9,0,0,7,0,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8972 : Forces 15 137 12 [1,3,11,9,0,0,7,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step8973 : Forces 15 137 12 [1,3,0,9,11,0,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step17862 : Forces 15 137 13 [1,3,0,9,0,11,7,0,5,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17863 : Forces 15 137 13 [1,3,12,9,0,11,7,0,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step17864 : Forces 15 137 13 [1,3,0,9,12,11,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17865 : Forces 15 137 13 [1,3,0,9,0,11,7,12,5,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step17866 : Forces 15 137 13 [1,3,0,9,0,11,7,0,5,10,12,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x74e62c731439892e5a0e29062239483c618830c2),(80,p 0x74e62c731439892e5a0e290622394824418820c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step17867 : Forces 15 137 13 [1,3,0,9,0,11,7,0,5,10,0,12,6,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step8974 : Forces 15 137 12 [1,3,0,9,0,11,7,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step17862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17863⟩, True.intro⟩, step17864⟩, True.intro⟩, True.intro⟩, step17865⟩, True.intro⟩, True.intro⟩, step17866⟩, step17867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8975 : Forces 15 137 12 [1,3,0,9,0,0,7,11,5,10,0,0,6,2] [] Required := by
  refine priced 10004 [(227,p 0xeba72d4396918b40b59caaa49483c618830c2),(368,p 0xeba72d4396916b40b59caa639482c518828c2),(340,p 0x1d64b5a879a294824418820c2),(425,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step8976 : Forces 15 137 12 [1,3,0,9,0,0,7,0,5,10,11,0,6,2] [] Required := by
  refine priced 49 [(1,p 0xe9cc58e628731264b41cba641483c718838c2),(2,p 0xe9cc58e62873125cb41caa2394834518828c2),(1,p 0xe9cc58e62873125ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step17868 : Forces 15 137 13 [1,3,0,9,0,0,7,0,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17869 : Forces 15 137 13 [1,3,12,9,0,0,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step17870 : Forces 15 137 13 [1,3,0,9,12,0,7,0,5,10,0,11,6,2] [] Required := by
  refine priced 10003 [(25,p 0x3a72d439692e5a0e54931441883c718838c2),(98,p 0x3a72d439692e5a0e549314418834518828c2),(24,p 0x3a72d439692e520e549314418834518828c2),(443,p 0x3a72d431692e520e4c8314398834518828c2),(442,p 0x3a62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17871 : Forces 15 137 13 [1,3,0,9,0,12,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step17872 : Forces 15 137 13 [1,3,0,9,0,0,7,12,5,10,0,11,6,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step17873 : Forces 15 137 13 [1,3,0,9,0,0,7,0,5,10,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8977 : Forces 15 137 12 [1,3,0,9,0,0,7,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step17868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17869⟩, True.intro⟩, step17870⟩, step17871⟩, True.intro⟩, step17872⟩, True.intro⟩, True.intro⟩, step17873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4026 : Forces 15 137 11 [1,3,0,9,0,0,7,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8972⟩, True.intro⟩, step8973⟩, step8974⟩, True.intro⟩, step8975⟩, True.intro⟩, True.intro⟩, step8976⟩, step8977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4027 : Forces 15 137 11 [1,3,0,9,0,0,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925ca41c9a2394834518828c2),(1,p 0x1d398b2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step8978 : Forces 15 137 12 [1,3,0,9,0,0,7,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8979 : Forces 15 137 12 [1,3,11,9,0,0,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 10001 [(484,p 0x7572d492a4a0e3cf18a40a51852882942),(161,p 0xeae5a9254941c79a2948),(484,p 0xeae5a924c941c79a2948),(968,p 0xcaa52924c841c79a2948),(645,p 0xcaa52924c841c7962948)] ?_
  decide +kernel

theorem step8980 : Forces 15 137 12 [1,3,0,9,11,0,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 28 [(1,p 0x75d31492e520e4c9314398834518828c2),(1,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step8981 : Forces 15 137 12 [1,3,0,9,0,11,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step8982 : Forces 15 137 12 [1,3,0,9,0,0,7,11,5,0,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step8983 : Forces 15 137 12 [1,3,0,9,0,0,7,0,5,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step8984 : Forces 15 137 12 [1,3,0,9,0,0,7,0,5,0,11,10,6,2] [] Required := by
  refine priced 10002 [(408,p 0x3a6a925ca41c9a239482c518828c2),(204,p 0x325a9254941c89e39482c418820c2),(612,p 0x2e5a9254941c89e314824418820c2),(205,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step4028 : Forces 15 137 11 [1,3,0,9,0,0,7,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8979⟩, True.intro⟩, step8980⟩, step8981⟩, True.intro⟩, step8982⟩, True.intro⟩, step8983⟩, step8984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2009 : Forces 15 137 10 [1,3,0,9,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step4021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4022⟩, True.intro⟩, step4023⟩, step4024⟩, True.intro⟩, step4025⟩, True.intro⟩, step4026⟩, step4027⟩, step4028⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
