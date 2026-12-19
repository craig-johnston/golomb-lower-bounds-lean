import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5090 : Forces 15 137 11 [1,3,0,9,0,6,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step5091 : Forces 15 137 11 [1,3,10,9,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(595,p 0x1d74e5a8caea92730f18a40c51862883142),(238,p 0x3ae96b51755120e61a3148),(119,p 0x3ac96b51755120e61a2948),(596,p 0x3ab96b5154d120e61a2948),(119,p 0x3ab96b5154d11ce61a2948),(119,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step5092 : Forces 15 137 11 [1,3,0,9,10,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1d74e5a8caea94730939441c83c618830c2),(606,p 0x1d74e5a8caea92730839439c834518828c2),(151,p 0x1d74e5a8caaa92730839439c834518828c2),(152,p 0x1d2d6b2a89e39cc1c318818c2)] ?_
  decide +kernel

theorem step11464 : Forces 15 137 12 [1,3,0,9,0,6,10,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11465 : Forces 15 137 12 [1,3,11,9,0,6,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(189,p 0xeba72d475729071483111ca40e51872883942),(188,p 0xeba72d45d729071283111ca40c51862883142),(1510,p 0x1d64b5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step11466 : Forces 15 137 12 [1,3,0,9,11,6,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step21248 : Forces 15 137 13 [1,3,0,9,0,6,10,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step21249 : Forces 15 137 13 [1,3,12,9,0,6,10,11,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step21250 : Forces 15 137 13 [1,3,0,9,12,6,10,11,0,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step30744 : Forces 15 137 14 [1,3,0,9,0,6,10,11,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30745 : Forces 15 137 14 [1,3,13,9,0,6,10,11,12,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step30746 : Forces 15 137 14 [1,3,0,9,13,6,10,11,12,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad034518828c2),(2,p 0x1d74b5a85ad224418820c2),(2,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step30747 : Forces 15 137 14 [1,3,0,9,0,6,10,11,12,8,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30748 : Forces 15 137 14 [1,3,0,9,0,6,10,11,12,8,0,13,5,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step21251 : Forces 15 137 13 [1,3,0,9,0,6,10,11,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30745⟩, True.intro⟩, step30746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30747⟩, step30748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21252 : Forces 15 137 13 [1,3,0,9,0,6,10,11,0,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step30749 : Forces 15 137 14 [1,3,0,9,0,6,10,11,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30750 : Forces 15 137 14 [1,3,13,9,0,6,10,11,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30751 : Forces 15 137 14 [1,3,0,9,13,6,10,11,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30752 : Forces 15 137 14 [1,3,0,9,0,6,10,11,13,8,0,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30753 : Forces 15 137 14 [1,3,0,9,0,6,10,11,0,8,13,12,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step21253 : Forces 15 137 13 [1,3,0,9,0,6,10,11,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step30749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30750⟩, True.intro⟩, step30751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30752⟩, True.intro⟩, step30753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11467 : Forces 15 137 12 [1,3,0,9,0,6,10,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21249⟩, True.intro⟩, step21250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21251⟩, True.intro⟩, step21252⟩, step21253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21254 : Forces 15 137 13 [1,3,0,9,0,6,10,0,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21255 : Forces 15 137 13 [1,3,12,9,0,6,10,0,11,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step21256 : Forces 15 137 13 [1,3,0,9,12,6,10,0,11,8,0,0,5,2] [] Required := by
  refine priced 10005 [(333,p 0x75d396a1cb4992d0716830a4144a083c718838c2),(334,p 0x75d396a1cb495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step30754 : Forces 15 137 14 [1,3,0,9,0,6,10,12,11,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30755 : Forces 15 137 14 [1,3,13,9,0,6,10,12,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step30756 : Forces 15 137 14 [1,3,0,9,13,6,10,12,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30757 : Forces 15 137 14 [1,3,0,9,0,6,10,12,11,8,13,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c7314318922394834518828c2),(1,p 0x1d398b1e314824418820c2)] ?_
  decide +kernel

theorem step36226 : Forces 15 137 15 [1,3,0,9,0,6,10,12,11,8,0,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36227 : Forces 15 137 15 [1,3,14,9,0,6,10,12,11,8,0,13,5,2] [] Required := by
  refine collision 0 3 11 13 18 ?_
  decide +kernel

theorem step36228 : Forces 15 137 15 [1,3,0,9,14,6,10,12,11,8,0,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step36229 : Forces 15 137 15 [1,3,0,9,0,6,10,12,11,8,14,13,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step30758 : Forces 15 137 14 [1,3,0,9,0,6,10,12,11,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step36226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36227⟩, True.intro⟩, step36228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21257 : Forces 15 137 13 [1,3,0,9,0,6,10,12,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30755⟩, True.intro⟩, step30756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30757⟩, step30758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21258 : Forces 15 137 13 [1,3,0,9,0,6,10,0,11,8,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21259 : Forces 15 137 13 [1,3,0,9,0,6,10,0,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11468 : Forces 15 137 12 [1,3,0,9,0,6,10,0,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21255⟩, True.intro⟩, step21256⟩, True.intro⟩, True.intro⟩, step21257⟩, True.intro⟩, True.intro⟩, step21258⟩, step21259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11469 : Forces 15 137 12 [1,3,0,9,0,6,10,0,0,8,11,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11470 : Forces 15 137 12 [1,3,0,9,0,6,10,0,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5093 : Forces 15 137 11 [1,3,0,9,0,6,10,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11465⟩, True.intro⟩, step11466⟩, True.intro⟩, True.intro⟩, step11467⟩, step11468⟩, True.intro⟩, step11469⟩, step11470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11471 : Forces 15 137 12 [1,3,0,9,0,6,0,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11472 : Forces 15 137 12 [1,3,11,9,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(513,p 0xeba72d464b4a0a9473111ca40c51862883142),(256,p 0x1d74c5a8b94941120e61a3148),(769,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step11473 : Forces 15 137 12 [1,3,0,9,11,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step21260 : Forces 15 137 13 [1,3,0,9,0,6,11,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step21261 : Forces 15 137 13 [1,3,12,9,0,6,11,10,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step21262 : Forces 15 137 13 [1,3,0,9,12,6,11,10,0,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step30759 : Forces 15 137 14 [1,3,0,9,0,6,11,10,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30760 : Forces 15 137 14 [1,3,13,9,0,6,11,10,12,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step30761 : Forces 15 137 14 [1,3,0,9,13,6,11,10,12,8,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step30762 : Forces 15 137 14 [1,3,0,9,0,6,11,10,12,8,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30763 : Forces 15 137 14 [1,3,0,9,0,6,11,10,12,8,0,13,5,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step21263 : Forces 15 137 13 [1,3,0,9,0,6,11,10,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30760⟩, True.intro⟩, step30761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30762⟩, step30763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21264 : Forces 15 137 13 [1,3,0,9,0,6,11,10,0,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21265 : Forces 15 137 13 [1,3,0,9,0,6,11,10,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11474 : Forces 15 137 12 [1,3,0,9,0,6,11,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21261⟩, True.intro⟩, step21262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21263⟩, True.intro⟩, step21264⟩, step21265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21266 : Forces 15 137 13 [1,3,0,9,0,6,0,10,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21267 : Forces 15 137 13 [1,3,12,9,0,6,0,10,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step21268 : Forces 15 137 13 [1,3,0,9,12,6,0,10,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step30764 : Forces 15 137 14 [1,3,0,9,0,6,12,10,11,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30765 : Forces 15 137 14 [1,3,13,9,0,6,12,10,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step30766 : Forces 15 137 14 [1,3,0,9,13,6,12,10,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30767 : Forces 15 137 14 [1,3,0,9,0,6,12,10,11,8,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30768 : Forces 15 137 14 [1,3,0,9,0,6,12,10,11,8,0,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step21269 : Forces 15 137 13 [1,3,0,9,0,6,12,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30765⟩, True.intro⟩, step30766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30767⟩, step30768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21270 : Forces 15 137 13 [1,3,0,9,0,6,0,10,11,8,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step21271 : Forces 15 137 13 [1,3,0,9,0,6,0,10,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11475 : Forces 15 137 12 [1,3,0,9,0,6,0,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21267⟩, True.intro⟩, step21268⟩, True.intro⟩, step21269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21270⟩, step21271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11476 : Forces 15 137 12 [1,3,0,9,0,6,0,10,0,8,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step21272 : Forces 15 137 13 [1,3,0,9,0,6,0,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21273 : Forces 15 137 13 [1,3,12,9,0,6,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step21274 : Forces 15 137 13 [1,3,0,9,12,6,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step21275 : Forces 15 137 13 [1,3,0,9,0,6,12,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30769 : Forces 15 137 14 [1,3,0,9,0,6,0,10,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30770 : Forces 15 137 14 [1,3,13,9,0,6,0,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30771 : Forces 15 137 14 [1,3,0,9,13,6,0,10,12,8,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step36230 : Forces 15 137 15 [1,3,0,9,0,6,13,10,12,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36231 : Forces 15 137 15 [1,3,14,9,0,6,13,10,12,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step36232 : Forces 15 137 15 [1,3,0,9,14,6,13,10,12,8,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36233 : Forces 15 137 15 [1,3,0,9,0,6,13,10,12,8,14,11,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step30772 : Forces 15 137 14 [1,3,0,9,0,6,13,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step36230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36231⟩, True.intro⟩, step36232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30773 : Forces 15 137 14 [1,3,0,9,0,6,0,10,12,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step21276 : Forces 15 137 13 [1,3,0,9,0,6,0,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step30769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30770⟩, True.intro⟩, step30771⟩, True.intro⟩, step30772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21277 : Forces 15 137 13 [1,3,0,9,0,6,0,10,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11477 : Forces 15 137 12 [1,3,0,9,0,6,0,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step21272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21273⟩, True.intro⟩, step21274⟩, True.intro⟩, step21275⟩, True.intro⟩, step21276⟩, True.intro⟩, step21277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5094 : Forces 15 137 11 [1,3,0,9,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11472⟩, True.intro⟩, step11473⟩, True.intro⟩, step11474⟩, True.intro⟩, step11475⟩, True.intro⟩, step11476⟩, step11477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11478 : Forces 15 137 12 [1,3,0,9,0,6,0,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step11479 : Forces 15 137 12 [1,3,11,9,0,6,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0xeba72d439692ea9473111ca40c51862883142),(527,p 0x1d64b5a85ad255320e61a3148),(526,p 0x3ab96b5133c7398314a)] ?_
  decide +kernel

theorem step11480 : Forces 15 137 12 [1,3,0,9,11,6,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 9996 [(694,p 0xeba72d439692ea94730939441c834618830c2),(139,p 0xeba62d42d692a990730739439c834618830c2),(139,p 0xc6304210)] ?_
  decide +kernel

theorem step21278 : Forces 15 137 13 [1,3,0,9,0,6,11,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21279 : Forces 15 137 13 [1,3,12,9,0,6,11,0,10,8,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d396a1cb4972d071483111ca40e51862883142),(1111,p 0xeae5ad44c841c314a)] ?_
  decide +kernel

theorem step21280 : Forces 15 137 13 [1,3,0,9,12,6,11,0,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step30774 : Forces 15 137 14 [1,3,0,9,0,6,11,12,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30775 : Forces 15 137 14 [1,3,13,9,0,6,11,12,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step30776 : Forces 15 137 14 [1,3,0,9,13,6,11,12,10,8,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step30777 : Forces 15 137 14 [1,3,0,9,0,6,11,12,10,8,13,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c7314318922394834518828c2),(1,p 0x1d398b1e314824418820c2)] ?_
  decide +kernel

theorem step30778 : Forces 15 137 14 [1,3,0,9,0,6,11,12,10,8,0,13,5,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step21281 : Forces 15 137 13 [1,3,0,9,0,6,11,12,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30775⟩, True.intro⟩, step30776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30777⟩, step30778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21282 : Forces 15 137 13 [1,3,0,9,0,6,11,0,10,8,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21283 : Forces 15 137 13 [1,3,0,9,0,6,11,0,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11481 : Forces 15 137 12 [1,3,0,9,0,6,11,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21279⟩, True.intro⟩, step21280⟩, True.intro⟩, True.intro⟩, step21281⟩, True.intro⟩, True.intro⟩, step21282⟩, step21283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21284 : Forces 15 137 13 [1,3,0,9,0,6,0,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21285 : Forces 15 137 13 [1,3,12,9,0,6,0,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step21286 : Forces 15 137 13 [1,3,0,9,12,6,0,11,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21287 : Forces 15 137 13 [1,3,0,9,0,6,12,11,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step21288 : Forces 15 137 13 [1,3,0,9,0,6,0,11,10,8,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step30779 : Forces 15 137 14 [1,3,0,9,0,6,0,11,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30780 : Forces 15 137 14 [1,3,13,9,0,6,0,11,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30781 : Forces 15 137 14 [1,3,0,9,13,6,0,11,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30782 : Forces 15 137 14 [1,3,0,9,0,6,13,11,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step30783 : Forces 15 137 14 [1,3,0,9,0,6,0,11,10,8,13,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step21289 : Forces 15 137 13 [1,3,0,9,0,6,0,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step30779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30780⟩, True.intro⟩, step30781⟩, True.intro⟩, step30782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11482 : Forces 15 137 12 [1,3,0,9,0,6,0,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21285⟩, True.intro⟩, step21286⟩, True.intro⟩, step21287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21288⟩, step21289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11483 : Forces 15 137 12 [1,3,0,9,0,6,0,0,10,8,11,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xe9cc58e62873125d528e622394834618830c2),(555,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step11484 : Forces 15 137 12 [1,3,0,9,0,6,0,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5095 : Forces 15 137 11 [1,3,0,9,0,6,0,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11479⟩, True.intro⟩, step11480⟩, True.intro⟩, step11481⟩, step11482⟩, True.intro⟩, True.intro⟩, step11483⟩, step11484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5096 : Forces 15 137 11 [1,3,0,9,0,6,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x1d398b1cc5195d524e622394834518828c2),(370,p 0x1d398b18c51755320e61e314824418820c2),(370,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step11485 : Forces 15 137 12 [1,3,0,9,0,6,0,0,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step11486 : Forces 15 137 12 [1,3,11,9,0,6,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step11487 : Forces 15 137 12 [1,3,0,9,11,6,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step11488 : Forces 15 137 12 [1,3,0,9,0,6,11,0,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step21290 : Forces 15 137 13 [1,3,0,9,0,6,0,11,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21291 : Forces 15 137 13 [1,3,12,9,0,6,0,11,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step21292 : Forces 15 137 13 [1,3,0,9,12,6,0,11,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step30784 : Forces 15 137 14 [1,3,0,9,0,6,12,11,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30785 : Forces 15 137 14 [1,3,13,9,0,6,12,11,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30786 : Forces 15 137 14 [1,3,0,9,13,6,12,11,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step36234 : Forces 15 137 15 [1,3,0,9,0,6,12,11,13,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36235 : Forces 15 137 15 [1,3,14,9,0,6,12,11,13,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36236 : Forces 15 137 15 [1,3,0,9,14,6,12,11,13,8,0,10,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step36237 : Forces 15 137 15 [1,3,0,9,0,6,12,11,13,8,14,10,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step30787 : Forces 15 137 14 [1,3,0,9,0,6,12,11,13,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36235⟩, True.intro⟩, step36236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30788 : Forces 15 137 14 [1,3,0,9,0,6,12,11,0,8,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step21293 : Forces 15 137 13 [1,3,0,9,0,6,12,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step30784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30785⟩, True.intro⟩, step30786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30787⟩, True.intro⟩, step30788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30789 : Forces 15 137 14 [1,3,0,9,0,6,0,11,12,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30790 : Forces 15 137 14 [1,3,13,9,0,6,0,11,12,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30791 : Forces 15 137 14 [1,3,0,9,13,6,0,11,12,8,0,10,5,2] [] Required := by
  refine priced 9997 [(64,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(577,p 0x1d396a1ab48b5a0a94730939441c834618830c2),(64,p 0x1d396a1ab48b5a0a92730839439c834618830c2),(128,p 0xe9cb50c5a45ad04c939841ca34618830c2)] ?_
  decide +kernel

theorem step36238 : Forces 15 137 15 [1,3,0,9,0,6,13,11,12,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36239 : Forces 15 137 15 [1,3,14,9,0,6,13,11,12,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36240 : Forces 15 137 15 [1,3,0,9,14,6,13,11,12,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36241 : Forces 15 137 15 [1,3,0,9,0,6,13,11,12,8,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step30792 : Forces 15 137 14 [1,3,0,9,0,6,13,11,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36239⟩, True.intro⟩, step36240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30793 : Forces 15 137 14 [1,3,0,9,0,6,0,11,12,8,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step21294 : Forces 15 137 13 [1,3,0,9,0,6,0,11,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step30789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30790⟩, True.intro⟩, step30791⟩, True.intro⟩, step30792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21295 : Forces 15 137 13 [1,3,0,9,0,6,0,11,0,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11489 : Forces 15 137 12 [1,3,0,9,0,6,0,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step21290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21291⟩, True.intro⟩, step21292⟩, True.intro⟩, step21293⟩, True.intro⟩, step21294⟩, True.intro⟩, step21295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21296 : Forces 15 137 13 [1,3,0,9,0,6,0,0,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21297 : Forces 15 137 13 [1,3,12,9,0,6,0,0,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step21298 : Forces 15 137 13 [1,3,0,9,12,6,0,0,11,8,0,10,5,2] [] Required := by
  refine priced 10002 [(426,p 0x3a72d439692ea94730939441c83c618830c2),(106,p 0x3a72d431692ea92730839439c834618830c2),(213,p 0x3a72d431692ea92730839439c834518828c2),(106,p 0x3a72d42d692a992730739439c834518828c2)] ?_
  decide +kernel

theorem step30794 : Forces 15 137 14 [1,3,0,9,0,6,12,0,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30795 : Forces 15 137 14 [1,3,13,9,0,6,12,0,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30796 : Forces 15 137 14 [1,3,0,9,13,6,12,0,11,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step36242 : Forces 15 137 15 [1,3,0,9,0,6,12,13,11,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36243 : Forces 15 137 15 [1,3,14,9,0,6,12,13,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36244 : Forces 15 137 15 [1,3,0,9,14,6,12,13,11,8,0,10,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step36245 : Forces 15 137 15 [1,3,0,9,0,6,12,13,11,8,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step30797 : Forces 15 137 14 [1,3,0,9,0,6,12,13,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36243⟩, True.intro⟩, step36244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30798 : Forces 15 137 14 [1,3,0,9,0,6,12,0,11,8,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21299 : Forces 15 137 13 [1,3,0,9,0,6,12,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step30794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30795⟩, True.intro⟩, step30796⟩, True.intro⟩, True.intro⟩, step30797⟩, True.intro⟩, True.intro⟩, step30798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30799 : Forces 15 137 14 [1,3,0,9,0,6,0,12,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30800 : Forces 15 137 14 [1,3,13,9,0,6,0,12,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30801 : Forces 15 137 14 [1,3,0,9,13,6,0,12,11,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30802 : Forces 15 137 14 [1,3,0,9,0,6,13,12,11,8,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30803 : Forces 15 137 14 [1,3,0,9,0,6,0,12,11,8,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step21300 : Forces 15 137 13 [1,3,0,9,0,6,0,12,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step30799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30800⟩, True.intro⟩, step30801⟩, True.intro⟩, step30802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21301 : Forces 15 137 13 [1,3,0,9,0,6,0,0,11,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11490 : Forces 15 137 12 [1,3,0,9,0,6,0,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step21296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21297⟩, True.intro⟩, step21298⟩, True.intro⟩, step21299⟩, step21300⟩, True.intro⟩, True.intro⟩, step21301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11491 : Forces 15 137 12 [1,3,0,9,0,6,0,0,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step5097 : Forces 15 137 11 [1,3,0,9,0,6,0,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step11485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11486⟩, True.intro⟩, step11487⟩, True.intro⟩, step11488⟩, step11489⟩, step11490⟩, True.intro⟩, step11491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2348 : Forces 15 137 10 [1,3,0,9,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5091⟩, True.intro⟩, step5092⟩, True.intro⟩, step5093⟩, step5094⟩, step5095⟩, True.intro⟩, step5096⟩, step5097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5098 : Forces 15 137 11 [1,3,0,0,9,6,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e610728f34518828c2),(2,p 0x3ae96b51755320e60e728d24418820c2),(2,p 0x74b5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step5099 : Forces 15 137 11 [1,3,10,0,9,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1d74e5a8caea92730839478c41862083102),(370,p 0x3a5ad65534473982108),(1482,p 0x64b5ac9a239ce)] ?_
  decide +kernel

theorem step5100 : Forces 15 137 11 [1,3,0,10,9,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1d74e5a8caea94730939441c83c618830c2),(606,p 0x1d74e5a8caea92730839439c834518828c2),(151,p 0x1d74e5a8caaa92730839439c834518828c2),(152,p 0x1d2d6b2a89e39cc1c318818c2)] ?_
  decide +kernel

theorem step5101 : Forces 15 137 11 [1,3,0,0,9,6,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(126,p 0x1d74e5a8eae520e29061282913c618830c2),(188,p 0x1d74e5a8eae520e290612829134618830c2),(126,p 0x1d74e5a8cae520e290612829134618830c2),(189,p 0x1d74e5a8cae520e290612828f34618830c2),(63,p 0x1d74e5a8baa4a0e250610828f2c418820c2),(126,p 0xeb25ad4553210710830b1c318818c2),(503,p 0x7592d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step11492 : Forces 15 137 12 [1,3,0,0,9,6,0,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11493 : Forces 15 137 12 [1,3,11,0,9,6,0,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step11494 : Forces 15 137 12 [1,3,0,11,9,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step11495 : Forces 15 137 12 [1,3,0,0,9,6,11,10,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step11496 : Forces 15 137 12 [1,3,0,0,9,6,0,10,11,8,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0xeba72d4396918b41728e612728f34618830c2),(371,p 0xeba72d4316916b41524e612728f34618830c2),(370,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step21302 : Forces 15 137 13 [1,3,0,0,9,6,0,10,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21303 : Forces 15 137 13 [1,3,12,0,9,6,0,10,0,8,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step21304 : Forces 15 137 13 [1,3,0,12,9,6,0,10,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step21305 : Forces 15 137 13 [1,3,0,0,9,6,12,10,0,8,11,0,5,2] [] Required := by
  refine priced 10002 [(377,p 0x74e62c731474b4a05a4e292612929134618830c2),(378,p 0x3a7316398a325a50292712930f34518828c2),(566,p 0x398c1294891c318818c2)] ?_
  decide +kernel

theorem step21306 : Forces 15 137 13 [1,3,0,0,9,6,0,10,12,8,11,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21307 : Forces 15 137 13 [1,3,0,0,9,6,0,10,0,8,11,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11497 : Forces 15 137 12 [1,3,0,0,9,6,0,10,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step21302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21303⟩, step21304⟩, True.intro⟩, True.intro⟩, step21305⟩, True.intro⟩, step21306⟩, True.intro⟩, True.intro⟩, step21307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21308 : Forces 15 137 13 [1,3,0,0,9,6,0,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21309 : Forces 15 137 13 [1,3,12,0,9,6,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step21310 : Forces 15 137 13 [1,3,0,12,9,6,0,10,0,8,0,11,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step21311 : Forces 15 137 13 [1,3,0,0,9,6,12,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step21312 : Forces 15 137 13 [1,3,0,0,9,6,0,10,12,8,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21313 : Forces 15 137 13 [1,3,0,0,9,6,0,10,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11498 : Forces 15 137 12 [1,3,0,0,9,6,0,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step21308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21309⟩, step21310⟩, True.intro⟩, True.intro⟩, step21311⟩, True.intro⟩, step21312⟩, True.intro⟩, step21313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5102 : Forces 15 137 11 [1,3,0,0,9,6,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11493⟩, step11494⟩, True.intro⟩, True.intro⟩, step11495⟩, True.intro⟩, step11496⟩, True.intro⟩, step11497⟩, step11498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5103 : Forces 15 137 11 [1,3,0,0,9,6,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 10006 [(240,p 0x1d74e5a872d25d528e614729134618830c2),(479,p 0x1d74e5a872d25d524e612728f34618830c2),(119,p 0xeb25ad44d11ce60e72891c318818c2),(300,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step5104 : Forces 15 137 11 [1,3,0,0,9,6,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 9996 [(254,p 0x1d398b1cc51d5d528e612728f34618830c2),(593,p 0x1d398b1cc5195d524e610728f34518828c2),(170,p 0xe98c5954511ce60e72891c318818c2),(169,p 0x358c2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step5105 : Forces 15 137 11 [1,3,0,0,9,6,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 11 13 15 ?_
  decide +kernel

theorem step2349 : Forces 15 137 10 [1,3,0,0,9,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5099⟩, step5100⟩, True.intro⟩, True.intro⟩, step5101⟩, step5102⟩, step5103⟩, True.intro⟩, step5104⟩, step5105⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
