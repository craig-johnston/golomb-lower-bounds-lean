import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4874 : Forces 15 137 11 [1,3,0,8,0,6,0,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4875 : Forces 15 137 11 [1,3,10,8,0,6,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(595,p 0x1d74e5a8caea92730f18a40c51862883142),(238,p 0x3ae96b51755120e61a3148),(119,p 0x3ac96b51755120e61a2948),(596,p 0x3ab96b5154d120e61a2948),(119,p 0x3ab96b5154d11ce61a2948),(119,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step4876 : Forces 15 137 11 [1,3,0,8,10,6,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1d74e5a8caea94730939441c83c618830c2),(606,p 0x1d74e5a8caea92730839439c834518828c2),(151,p 0x1d74e5a8caaa92730839439c834518828c2),(152,p 0x1d2d6b2a89e39cc1c318818c2)] ?_
  decide +kernel

theorem step10862 : Forces 15 137 12 [1,3,0,8,0,6,10,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step10863 : Forces 15 137 12 [1,3,11,8,0,6,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(189,p 0xeba72d475729071483111ca40e51872883942),(188,p 0xeba72d45d729071283111ca40c51862883142),(1510,p 0x1d64b5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step10864 : Forces 15 137 12 [1,3,0,8,11,6,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step20386 : Forces 15 137 13 [1,3,0,8,0,6,10,11,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20387 : Forces 15 137 13 [1,3,12,8,0,6,10,11,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step20388 : Forces 15 137 13 [1,3,0,8,12,6,10,11,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c34518828c2),(2,p 0xeba5ad45ca4a04a4e24418820c2),(2,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step20389 : Forces 15 137 13 [1,3,0,8,0,6,10,11,12,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20390 : Forces 15 137 13 [1,3,0,8,0,6,10,11,0,9,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30296 : Forces 15 137 14 [1,3,0,8,0,6,10,11,0,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30297 : Forces 15 137 14 [1,3,13,8,0,6,10,11,0,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30298 : Forces 15 137 14 [1,3,0,8,13,6,10,11,0,9,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step36099 : Forces 15 137 15 [1,3,0,8,0,6,10,11,13,9,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36100 : Forces 15 137 15 [1,3,14,8,0,6,10,11,13,9,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step36101 : Forces 15 137 15 [1,3,0,8,14,6,10,11,13,9,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step36102 : Forces 15 137 15 [1,3,0,8,0,6,10,11,13,9,14,12,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step30299 : Forces 15 137 14 [1,3,0,8,0,6,10,11,13,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step36099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36100⟩, True.intro⟩, step36101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30300 : Forces 15 137 14 [1,3,0,8,0,6,10,11,0,9,13,12,5,2] [] Required := by
  refine priced 9999 [(661,p 0x64b4a0524e252622394834518828c2),(23,p 0x5ca4a0524e25261e39482c418820c2),(392,p 0x2e525025271e314824418820c2),(23,p 0x2a525025271e314824418820c2),(44,p 0x2a525025271a314824418820c2),(57,p 0x1529281a314824418820c2),(22,p 0x15252816294824418820c2),(22,p 0x152528162948),(68,p 0x5252)] ?_
  decide +kernel

theorem step20391 : Forces 15 137 13 [1,3,0,8,0,6,10,11,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step30296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30297⟩, True.intro⟩, step30298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30299⟩, True.intro⟩, step30300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10865 : Forces 15 137 12 [1,3,0,8,0,6,10,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20387⟩, True.intro⟩, step20388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20389⟩, True.intro⟩, step20390⟩, step20391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20392 : Forces 15 137 13 [1,3,0,8,0,6,10,0,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20393 : Forces 15 137 13 [1,3,12,8,0,6,10,0,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step20394 : Forces 15 137 13 [1,3,0,8,12,6,10,0,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step30301 : Forces 15 137 14 [1,3,0,8,0,6,10,12,11,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30302 : Forces 15 137 14 [1,3,13,8,0,6,10,12,11,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step30303 : Forces 15 137 14 [1,3,0,8,13,6,10,12,11,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad034518828c2),(2,p 0x1d74b5a85ad224418820c2),(2,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step30304 : Forces 15 137 14 [1,3,0,8,0,6,10,12,11,9,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step30305 : Forces 15 137 14 [1,3,0,8,0,6,10,12,11,9,0,13,5,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step20395 : Forces 15 137 13 [1,3,0,8,0,6,10,12,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step30301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30302⟩, True.intro⟩, step30303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30304⟩, step30305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20396 : Forces 15 137 13 [1,3,0,8,0,6,10,0,11,9,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30306 : Forces 15 137 14 [1,3,0,8,0,6,10,0,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30307 : Forces 15 137 14 [1,3,13,8,0,6,10,0,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30308 : Forces 15 137 14 [1,3,0,8,13,6,10,0,11,9,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step36103 : Forces 15 137 15 [1,3,0,8,0,6,10,13,11,9,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36104 : Forces 15 137 15 [1,3,14,8,0,6,10,13,11,9,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step36105 : Forces 15 137 15 [1,3,0,8,14,6,10,13,11,9,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36106 : Forces 15 137 15 [1,3,0,8,0,6,10,13,11,9,14,12,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step30309 : Forces 15 137 14 [1,3,0,8,0,6,10,13,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step36103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36104⟩, True.intro⟩, step36105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30310 : Forces 15 137 14 [1,3,0,8,0,6,10,0,11,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20397 : Forces 15 137 13 [1,3,0,8,0,6,10,0,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step30306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30307⟩, True.intro⟩, step30308⟩, True.intro⟩, True.intro⟩, step30309⟩, True.intro⟩, True.intro⟩, step30310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10866 : Forces 15 137 12 [1,3,0,8,0,6,10,0,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20393⟩, True.intro⟩, step20394⟩, True.intro⟩, True.intro⟩, step20395⟩, True.intro⟩, True.intro⟩, step20396⟩, step20397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10867 : Forces 15 137 12 [1,3,0,8,0,6,10,0,0,9,11,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10868 : Forces 15 137 12 [1,3,0,8,0,6,10,0,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step4877 : Forces 15 137 11 [1,3,0,8,0,6,10,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10863⟩, True.intro⟩, step10864⟩, True.intro⟩, True.intro⟩, step10865⟩, step10866⟩, True.intro⟩, step10867⟩, step10868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10869 : Forces 15 137 12 [1,3,0,8,0,6,0,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10870 : Forces 15 137 12 [1,3,11,8,0,6,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1d64b5a8a92941120e61a3148)] ?_
  decide +kernel

theorem step10871 : Forces 15 137 12 [1,3,0,8,11,6,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20398 : Forces 15 137 13 [1,3,0,8,0,6,11,10,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step20399 : Forces 15 137 13 [1,3,12,8,0,6,11,10,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51525281a2948)] ?_
  decide +kernel

theorem step20400 : Forces 15 137 13 [1,3,0,8,12,6,11,10,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c34518828c2),(2,p 0xeba5ad45ca4a04a4e24418820c2),(2,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step20401 : Forces 15 137 13 [1,3,0,8,0,6,11,10,12,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20402 : Forces 15 137 13 [1,3,0,8,0,6,11,10,0,9,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step20403 : Forces 15 137 13 [1,3,0,8,0,6,11,10,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step10872 : Forces 15 137 12 [1,3,0,8,0,6,11,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20399⟩, True.intro⟩, step20400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20401⟩, True.intro⟩, step20402⟩, step20403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20404 : Forces 15 137 13 [1,3,0,8,0,6,0,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20405 : Forces 15 137 13 [1,3,12,8,0,6,0,10,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step20406 : Forces 15 137 13 [1,3,0,8,12,6,0,10,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step30311 : Forces 15 137 14 [1,3,0,8,0,6,12,10,11,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30312 : Forces 15 137 14 [1,3,13,8,0,6,12,10,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step30313 : Forces 15 137 14 [1,3,0,8,13,6,12,10,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step30314 : Forces 15 137 14 [1,3,0,8,0,6,12,10,11,9,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step30315 : Forces 15 137 14 [1,3,0,8,0,6,12,10,11,9,0,13,5,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step20407 : Forces 15 137 13 [1,3,0,8,0,6,12,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step30311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30312⟩, True.intro⟩, step30313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30314⟩, step30315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20408 : Forces 15 137 13 [1,3,0,8,0,6,0,10,11,9,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30316 : Forces 15 137 14 [1,3,0,8,0,6,0,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30317 : Forces 15 137 14 [1,3,13,8,0,6,0,10,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30318 : Forces 15 137 14 [1,3,0,8,13,6,0,10,11,9,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30319 : Forces 15 137 14 [1,3,0,8,0,6,13,10,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step30320 : Forces 15 137 14 [1,3,0,8,0,6,0,10,11,9,13,12,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step20409 : Forces 15 137 13 [1,3,0,8,0,6,0,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step30316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30317⟩, True.intro⟩, step30318⟩, True.intro⟩, step30319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10873 : Forces 15 137 12 [1,3,0,8,0,6,0,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20405⟩, True.intro⟩, step20406⟩, True.intro⟩, step20407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20408⟩, step20409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10874 : Forces 15 137 12 [1,3,0,8,0,6,0,10,0,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step20410 : Forces 15 137 13 [1,3,0,8,0,6,0,10,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20411 : Forces 15 137 13 [1,3,12,8,0,6,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20412 : Forces 15 137 13 [1,3,0,8,12,6,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20413 : Forces 15 137 13 [1,3,0,8,0,6,12,10,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30321 : Forces 15 137 14 [1,3,0,8,0,6,0,10,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30322 : Forces 15 137 14 [1,3,13,8,0,6,0,10,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30323 : Forces 15 137 14 [1,3,0,8,13,6,0,10,12,9,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step36107 : Forces 15 137 15 [1,3,0,8,0,6,13,10,12,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36108 : Forces 15 137 15 [1,3,14,8,0,6,13,10,12,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step36109 : Forces 15 137 15 [1,3,0,8,14,6,13,10,12,9,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step36110 : Forces 15 137 15 [1,3,0,8,0,6,13,10,12,9,14,11,5,2] [] Required := by
  refine collision 5 9 9 14 41 ?_
  decide +kernel

theorem step30324 : Forces 15 137 14 [1,3,0,8,0,6,13,10,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step36107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36108⟩, True.intro⟩, step36109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30325 : Forces 15 137 14 [1,3,0,8,0,6,0,10,12,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step20414 : Forces 15 137 13 [1,3,0,8,0,6,0,10,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step30321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30322⟩, True.intro⟩, step30323⟩, True.intro⟩, step30324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20415 : Forces 15 137 13 [1,3,0,8,0,6,0,10,0,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10875 : Forces 15 137 12 [1,3,0,8,0,6,0,10,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step20410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20411⟩, True.intro⟩, step20412⟩, True.intro⟩, step20413⟩, True.intro⟩, step20414⟩, True.intro⟩, step20415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4878 : Forces 15 137 11 [1,3,0,8,0,6,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10870⟩, True.intro⟩, step10871⟩, True.intro⟩, step10872⟩, True.intro⟩, step10873⟩, True.intro⟩, step10874⟩, step10875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10876 : Forces 15 137 12 [1,3,0,8,0,6,0,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step10877 : Forces 15 137 12 [1,3,11,8,0,6,0,0,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step10878 : Forces 15 137 12 [1,3,0,8,11,6,0,0,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step20416 : Forces 15 137 13 [1,3,0,8,0,6,11,0,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20417 : Forces 15 137 13 [1,3,12,8,0,6,11,0,10,9,0,0,5,2] [] Required := by
  refine priced 4998 [(128,p 0x75d396a1cb49729071483111ca40e51872883942),(513,p 0xeba5ad42d692a4a0e21061e3148),(128,p 0x7572d6a26420e21061a2948)] ?_
  decide +kernel

theorem step20418 : Forces 15 137 13 [1,3,0,8,12,6,11,0,10,9,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0x75d396a18b497290714830941442083c718838c2),(615,p 0x3ae9cb50c5a4b948389418420a34518828c2),(154,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step30326 : Forces 15 137 14 [1,3,0,8,0,6,11,12,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30327 : Forces 15 137 14 [1,3,13,8,0,6,11,12,10,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step30328 : Forces 15 137 14 [1,3,0,8,13,6,11,12,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30329 : Forces 15 137 14 [1,3,0,8,0,6,11,12,10,9,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step36111 : Forces 15 137 15 [1,3,0,8,0,6,11,12,10,9,0,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36112 : Forces 15 137 15 [1,3,14,8,0,6,11,12,10,9,0,13,5,2] [] Required := by
  refine collision 0 3 11 13 18 ?_
  decide +kernel

theorem step36113 : Forces 15 137 15 [1,3,0,8,14,6,11,12,10,9,0,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step36114 : Forces 15 137 15 [1,3,0,8,0,6,11,12,10,9,14,13,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step30330 : Forces 15 137 14 [1,3,0,8,0,6,11,12,10,9,0,13,5,2] [] Required := by
  refine splitGap ?_ step36111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36112⟩, True.intro⟩, step36113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20419 : Forces 15 137 13 [1,3,0,8,0,6,11,12,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step30326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30327⟩, True.intro⟩, step30328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30329⟩, step30330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20420 : Forces 15 137 13 [1,3,0,8,0,6,11,0,10,9,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20421 : Forces 15 137 13 [1,3,0,8,0,6,11,0,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10879 : Forces 15 137 12 [1,3,0,8,0,6,11,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20417⟩, True.intro⟩, step20418⟩, True.intro⟩, True.intro⟩, step20419⟩, True.intro⟩, True.intro⟩, step20420⟩, step20421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20422 : Forces 15 137 13 [1,3,0,8,0,6,0,11,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20423 : Forces 15 137 13 [1,3,12,8,0,6,0,11,10,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step20424 : Forces 15 137 13 [1,3,0,8,12,6,0,11,10,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x75d396a18b48b5a0a94730939441c834618830c2),(2,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step30331 : Forces 15 137 14 [1,3,0,8,0,6,12,11,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30332 : Forces 15 137 14 [1,3,13,8,0,6,12,11,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step30333 : Forces 15 137 14 [1,3,0,8,13,6,12,11,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30334 : Forces 15 137 14 [1,3,0,8,0,6,12,11,10,9,13,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c7314318922394834518828c2),(1,p 0x1d398b1e314824418820c2)] ?_
  decide +kernel

theorem step30335 : Forces 15 137 14 [1,3,0,8,0,6,12,11,10,9,0,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step20425 : Forces 15 137 13 [1,3,0,8,0,6,12,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step30331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30332⟩, True.intro⟩, step30333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30334⟩, step30335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20426 : Forces 15 137 13 [1,3,0,8,0,6,0,11,10,9,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step20427 : Forces 15 137 13 [1,3,0,8,0,6,0,11,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10880 : Forces 15 137 12 [1,3,0,8,0,6,0,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step20422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20423⟩, True.intro⟩, step20424⟩, True.intro⟩, step20425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20426⟩, step20427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10881 : Forces 15 137 12 [1,3,0,8,0,6,0,0,10,9,11,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xe9cc58e62873125d528e622394834618830c2),(555,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step20428 : Forces 15 137 13 [1,3,0,8,0,6,0,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step20429 : Forces 15 137 13 [1,3,12,8,0,6,0,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20430 : Forces 15 137 13 [1,3,0,8,12,6,0,0,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20431 : Forces 15 137 13 [1,3,0,8,0,6,12,0,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30336 : Forces 15 137 14 [1,3,0,8,0,6,0,12,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30337 : Forces 15 137 14 [1,3,13,8,0,6,0,12,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30338 : Forces 15 137 14 [1,3,0,8,13,6,0,12,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30339 : Forces 15 137 14 [1,3,0,8,0,6,13,12,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30340 : Forces 15 137 14 [1,3,0,8,0,6,0,12,10,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step20432 : Forces 15 137 13 [1,3,0,8,0,6,0,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step30336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30337⟩, True.intro⟩, step30338⟩, True.intro⟩, step30339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20433 : Forces 15 137 13 [1,3,0,8,0,6,0,0,10,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10882 : Forces 15 137 12 [1,3,0,8,0,6,0,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step20428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20429⟩, True.intro⟩, step20430⟩, True.intro⟩, step20431⟩, step20432⟩, True.intro⟩, True.intro⟩, step20433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4879 : Forces 15 137 11 [1,3,0,8,0,6,0,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10877⟩, True.intro⟩, step10878⟩, True.intro⟩, step10879⟩, step10880⟩, True.intro⟩, True.intro⟩, step10881⟩, step10882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4880 : Forces 15 137 11 [1,3,0,8,0,6,0,0,0,9,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5195d524e622394834518828c2),(1,p 0xe9cc59755320e61e314824418820c2)] ?_
  decide +kernel

theorem step10883 : Forces 15 137 12 [1,3,0,8,0,6,0,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step10884 : Forces 15 137 12 [1,3,11,8,0,6,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10885 : Forces 15 137 12 [1,3,0,8,11,6,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step10886 : Forces 15 137 12 [1,3,0,8,0,6,11,0,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step20434 : Forces 15 137 13 [1,3,0,8,0,6,0,11,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20435 : Forces 15 137 13 [1,3,12,8,0,6,0,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20436 : Forces 15 137 13 [1,3,0,8,12,6,0,11,0,9,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d464b4a0a94730939441c834618830c2),(2,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step30341 : Forces 15 137 14 [1,3,0,8,0,6,12,11,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30342 : Forces 15 137 14 [1,3,13,8,0,6,12,11,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30343 : Forces 15 137 14 [1,3,0,8,13,6,12,11,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step36115 : Forces 15 137 15 [1,3,0,8,0,6,12,11,13,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36116 : Forces 15 137 15 [1,3,14,8,0,6,12,11,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36117 : Forces 15 137 15 [1,3,0,8,14,6,12,11,13,9,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step36118 : Forces 15 137 15 [1,3,0,8,0,6,12,11,13,9,14,10,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step30344 : Forces 15 137 14 [1,3,0,8,0,6,12,11,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step36115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36116⟩, True.intro⟩, step36117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30345 : Forces 15 137 14 [1,3,0,8,0,6,12,11,0,9,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step20437 : Forces 15 137 13 [1,3,0,8,0,6,12,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30342⟩, True.intro⟩, step30343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30344⟩, True.intro⟩, step30345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30346 : Forces 15 137 14 [1,3,0,8,0,6,0,11,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30347 : Forces 15 137 14 [1,3,13,8,0,6,0,11,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30348 : Forces 15 137 14 [1,3,0,8,13,6,0,11,12,9,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step36119 : Forces 15 137 15 [1,3,0,8,0,6,13,11,12,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36120 : Forces 15 137 15 [1,3,14,8,0,6,13,11,12,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36121 : Forces 15 137 15 [1,3,0,8,14,6,13,11,12,9,0,10,5,2] [] Required := by
  refine priced 9998 [(556,p 0xe9cb50e5a45ad034618830c2),(277,p 0x74e5a862d234618830c2)] ?_
  decide +kernel

theorem step36122 : Forces 15 137 15 [1,3,0,8,0,6,13,11,12,9,14,10,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step30349 : Forces 15 137 14 [1,3,0,8,0,6,13,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step36119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36120⟩, True.intro⟩, step36121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30350 : Forces 15 137 14 [1,3,0,8,0,6,0,11,12,9,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step20438 : Forces 15 137 13 [1,3,0,8,0,6,0,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30347⟩, True.intro⟩, step30348⟩, True.intro⟩, step30349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20439 : Forces 15 137 13 [1,3,0,8,0,6,0,11,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10887 : Forces 15 137 12 [1,3,0,8,0,6,0,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step20434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20435⟩, True.intro⟩, step20436⟩, True.intro⟩, step20437⟩, True.intro⟩, step20438⟩, True.intro⟩, step20439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20440 : Forces 15 137 13 [1,3,0,8,0,6,0,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step20441 : Forces 15 137 13 [1,3,12,8,0,6,0,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20442 : Forces 15 137 13 [1,3,0,8,12,6,0,0,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step30351 : Forces 15 137 14 [1,3,0,8,0,6,12,0,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30352 : Forces 15 137 14 [1,3,13,8,0,6,12,0,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30353 : Forces 15 137 14 [1,3,0,8,13,6,12,0,11,9,0,10,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step36123 : Forces 15 137 15 [1,3,0,8,0,6,12,13,11,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36124 : Forces 15 137 15 [1,3,14,8,0,6,12,13,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36125 : Forces 15 137 15 [1,3,0,8,14,6,12,13,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36126 : Forces 15 137 15 [1,3,0,8,0,6,12,13,11,9,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step30354 : Forces 15 137 14 [1,3,0,8,0,6,12,13,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step36123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36124⟩, True.intro⟩, step36125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30355 : Forces 15 137 14 [1,3,0,8,0,6,12,0,11,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20443 : Forces 15 137 13 [1,3,0,8,0,6,12,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30352⟩, True.intro⟩, step30353⟩, True.intro⟩, True.intro⟩, step30354⟩, True.intro⟩, True.intro⟩, step30355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30356 : Forces 15 137 14 [1,3,0,8,0,6,0,12,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30357 : Forces 15 137 14 [1,3,13,8,0,6,0,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30358 : Forces 15 137 14 [1,3,0,8,13,6,0,12,11,9,0,10,5,2] [] Required := by
  refine priced 9997 [(714,p 0x1d396a1cb48b5a0a94730839441c834618830c2),(238,p 0x192d6a2239cc24418820c2),(715,p 0x39ce)] ?_
  decide +kernel

theorem step36127 : Forces 15 137 15 [1,3,0,8,0,6,13,12,11,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36128 : Forces 15 137 15 [1,3,14,8,0,6,13,12,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36129 : Forces 15 137 15 [1,3,0,8,14,6,13,12,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36130 : Forces 15 137 15 [1,3,0,8,0,6,13,12,11,9,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step30359 : Forces 15 137 14 [1,3,0,8,0,6,13,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step36127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36128⟩, True.intro⟩, step36129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30360 : Forces 15 137 14 [1,3,0,8,0,6,0,12,11,9,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step20444 : Forces 15 137 13 [1,3,0,8,0,6,0,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step30356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30357⟩, True.intro⟩, step30358⟩, True.intro⟩, step30359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20445 : Forces 15 137 13 [1,3,0,8,0,6,0,0,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10888 : Forces 15 137 12 [1,3,0,8,0,6,0,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step20440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20441⟩, True.intro⟩, step20442⟩, True.intro⟩, step20443⟩, step20444⟩, True.intro⟩, True.intro⟩, step20445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10889 : Forces 15 137 12 [1,3,0,8,0,6,0,0,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4881 : Forces 15 137 11 [1,3,0,8,0,6,0,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step10883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10884⟩, True.intro⟩, step10885⟩, True.intro⟩, step10886⟩, step10887⟩, step10888⟩, True.intro⟩, step10889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2307 : Forces 15 137 10 [1,3,0,8,0,6,0,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4875⟩, True.intro⟩, step4876⟩, True.intro⟩, step4877⟩, step4878⟩, step4879⟩, True.intro⟩, step4880⟩, step4881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2308 : Forces 15 137 10 [1,3,0,8,0,6,0,0,0,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595d524e622394834518828c2),(1,p 0x3a73165d755320e61e314824418820c2)] ?_
  decide +kernel

end Pure15L137
