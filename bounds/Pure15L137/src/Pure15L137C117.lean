import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5106 : Forces 15 137 11 [1,3,0,0,0,6,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5107 : Forces 15 137 11 [1,3,10,0,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5932108162108)] ?_
  decide +kernel

theorem step11499 : Forces 15 137 12 [1,3,0,10,0,6,9,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11500 : Forces 15 137 12 [1,3,11,10,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step11501 : Forces 15 137 12 [1,3,0,10,11,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step21314 : Forces 15 137 13 [1,3,0,10,0,6,9,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step21315 : Forces 15 137 13 [1,3,12,10,0,6,9,11,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step21316 : Forces 15 137 13 [1,3,0,10,12,6,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(84,p 0x3ae9cb51d2d2814938a4984a4a34618830c2),(436,p 0x1d74e5a8e96940a49c524c34618830c2),(84,p 0x1d74e5a8c96940a49c524c34618830c2),(150,p 0x1d74e5a8b94940a49c524c2c418820c2),(48,p 0x7592d6a2a525024418820c2),(239,p 0x1d64b5a8525224318818c2),(105,p 0x74b5ac525224318818c2),(36,p 0xe63018c6)] ?_
  decide +kernel

theorem step21317 : Forces 15 137 13 [1,3,0,10,0,6,9,11,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step21318 : Forces 15 137 13 [1,3,0,10,0,6,9,11,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step30804 : Forces 15 137 14 [1,3,0,10,0,6,9,11,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30805 : Forces 15 137 14 [1,3,13,10,0,6,9,11,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30806 : Forces 15 137 14 [1,3,0,10,13,6,9,11,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step36246 : Forces 15 137 15 [1,3,0,10,0,6,9,11,13,8,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36247 : Forces 15 137 15 [1,3,14,10,0,6,9,11,13,8,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step36248 : Forces 15 137 15 [1,3,0,10,14,6,9,11,13,8,0,12,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step36249 : Forces 15 137 15 [1,3,0,10,0,6,9,11,13,8,14,12,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step30807 : Forces 15 137 14 [1,3,0,10,0,6,9,11,13,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step36246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36247⟩, True.intro⟩, step36248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30808 : Forces 15 137 14 [1,3,0,10,0,6,9,11,0,8,13,12,5,2] [] Required := by
  refine priced 10001 [(611,p 0x64b4a0524e252622394834518828c2),(534,p 0x2e525025271e314824418820c2),(76,p 0xb92940949c394a1c318818c2),(153,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step21319 : Forces 15 137 13 [1,3,0,10,0,6,9,11,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step30804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30805⟩, True.intro⟩, step30806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30807⟩, True.intro⟩, step30808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11502 : Forces 15 137 12 [1,3,0,10,0,6,9,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21315⟩, True.intro⟩, step21316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21317⟩, True.intro⟩, step21318⟩, step21319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21320 : Forces 15 137 13 [1,3,0,10,0,6,9,0,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21321 : Forces 15 137 13 [1,3,12,10,0,6,9,0,11,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21322 : Forces 15 137 13 [1,3,0,10,12,6,9,0,11,8,0,0,5,2] [] Required := by
  refine priced 10005 [(333,p 0x75d396a1cb4992d0716830a4144a083c718838c2),(334,p 0x75d396a1cb495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step21323 : Forces 15 137 13 [1,3,0,10,0,6,9,12,11,8,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(750,p 0xeba62d42d691e314824418820c2),(250,p 0x7592d6a1e314824418820c2)] ?_
  decide +kernel

theorem step21324 : Forces 15 137 13 [1,3,0,10,0,6,9,0,11,8,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21325 : Forces 15 137 13 [1,3,0,10,0,6,9,0,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11503 : Forces 15 137 12 [1,3,0,10,0,6,9,0,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21321⟩, True.intro⟩, step21322⟩, True.intro⟩, True.intro⟩, step21323⟩, True.intro⟩, True.intro⟩, step21324⟩, step21325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11504 : Forces 15 137 12 [1,3,0,10,0,6,9,0,0,8,11,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21326 : Forces 15 137 13 [1,3,0,10,0,6,9,0,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21327 : Forces 15 137 13 [1,3,12,10,0,6,9,0,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step21328 : Forces 15 137 13 [1,3,0,10,12,6,9,0,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step30809 : Forces 15 137 14 [1,3,0,10,0,6,9,12,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30810 : Forces 15 137 14 [1,3,13,10,0,6,9,12,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30811 : Forces 15 137 14 [1,3,0,10,13,6,9,12,0,8,0,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step30812 : Forces 15 137 14 [1,3,0,10,0,6,9,12,13,8,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30813 : Forces 15 137 14 [1,3,0,10,0,6,9,12,0,8,13,11,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step21329 : Forces 15 137 13 [1,3,0,10,0,6,9,12,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step30809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30810⟩, True.intro⟩, step30811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30812⟩, True.intro⟩, step30813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30814 : Forces 15 137 14 [1,3,0,10,0,6,9,0,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30815 : Forces 15 137 14 [1,3,13,10,0,6,9,0,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30816 : Forces 15 137 14 [1,3,0,10,13,6,9,0,12,8,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step36250 : Forces 15 137 15 [1,3,0,10,0,6,9,13,12,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36251 : Forces 15 137 15 [1,3,14,10,0,6,9,13,12,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step36252 : Forces 15 137 15 [1,3,0,10,14,6,9,13,12,8,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36253 : Forces 15 137 15 [1,3,0,10,0,6,9,13,12,8,14,11,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step30817 : Forces 15 137 14 [1,3,0,10,0,6,9,13,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step36250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36251⟩, True.intro⟩, step36252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30818 : Forces 15 137 14 [1,3,0,10,0,6,9,0,12,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21330 : Forces 15 137 13 [1,3,0,10,0,6,9,0,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step30814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30815⟩, True.intro⟩, step30816⟩, True.intro⟩, True.intro⟩, step30817⟩, True.intro⟩, True.intro⟩, step30818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21331 : Forces 15 137 13 [1,3,0,10,0,6,9,0,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11505 : Forces 15 137 12 [1,3,0,10,0,6,9,0,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step21326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21327⟩, True.intro⟩, step21328⟩, True.intro⟩, True.intro⟩, step21329⟩, step21330⟩, True.intro⟩, step21331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5108 : Forces 15 137 11 [1,3,0,10,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11500⟩, True.intro⟩, step11501⟩, True.intro⟩, True.intro⟩, step11502⟩, step11503⟩, True.intro⟩, step11504⟩, step11505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5109 : Forces 15 137 11 [1,3,0,0,10,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(126,p 0x1d74e5a8eae520e29061282913c618830c2),(188,p 0x1d74e5a8eae520e290612829134618830c2),(126,p 0x1d74e5a8cae520e290612829134618830c2),(189,p 0x1d74e5a8cae520e290612828f34618830c2),(63,p 0x1d74e5a8baa4a0e250610828f2c418820c2),(126,p 0xeb25ad4553210710830b1c318818c2),(503,p 0x7592d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step11506 : Forces 15 137 12 [1,3,0,0,0,6,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11507 : Forces 15 137 12 [1,3,11,0,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step21332 : Forces 15 137 13 [1,3,0,11,0,6,9,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step21333 : Forces 15 137 13 [1,3,12,11,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21334 : Forces 15 137 13 [1,3,0,11,12,6,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(84,p 0x3ae9cb51d2d2814938a4984a4a34618830c2),(436,p 0x1d74e5a8e96940a49c524c34618830c2),(84,p 0x1d74e5a8c96940a49c524c34618830c2),(150,p 0x1d74e5a8b94940a49c524c2c418820c2),(48,p 0x7592d6a2a525024418820c2),(239,p 0x1d64b5a8525224318818c2),(105,p 0x74b5ac525224318818c2),(36,p 0xe63018c6)] ?_
  decide +kernel

theorem step21335 : Forces 15 137 13 [1,3,0,11,0,6,9,10,12,8,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(750,p 0xeba62d42d691e314824418820c2),(250,p 0x7592d6a1e314824418820c2)] ?_
  decide +kernel

theorem step21336 : Forces 15 137 13 [1,3,0,11,0,6,9,10,0,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21337 : Forces 15 137 13 [1,3,0,11,0,6,9,10,0,8,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step11508 : Forces 15 137 12 [1,3,0,11,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21333⟩, True.intro⟩, step21334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21335⟩, True.intro⟩, step21336⟩, step21337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11509 : Forces 15 137 12 [1,3,0,0,11,6,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step11510 : Forces 15 137 12 [1,3,0,0,0,6,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step11511 : Forces 15 137 12 [1,3,0,0,0,6,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step21338 : Forces 15 137 13 [1,3,0,0,0,6,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21339 : Forces 15 137 13 [1,3,12,0,0,6,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step30819 : Forces 15 137 14 [1,3,0,12,0,6,9,10,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30820 : Forces 15 137 14 [1,3,13,12,0,6,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30821 : Forces 15 137 14 [1,3,0,12,13,6,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step30822 : Forces 15 137 14 [1,3,0,12,0,6,9,10,13,8,0,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d42d692239482c418820c2),(1,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step30823 : Forces 15 137 14 [1,3,0,12,0,6,9,10,0,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step21340 : Forces 15 137 13 [1,3,0,12,0,6,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step30819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30820⟩, True.intro⟩, step30821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30822⟩, True.intro⟩, step30823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21341 : Forces 15 137 13 [1,3,0,0,12,6,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step21342 : Forces 15 137 13 [1,3,0,0,0,6,9,10,12,8,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x74d5a85ad244f24418820c2),(1,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21343 : Forces 15 137 13 [1,3,0,0,0,6,9,10,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c4a4c44f34518828c2),(2,p 0x5ca4a04a4e3cd24418820c2),(2,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11512 : Forces 15 137 12 [1,3,0,0,0,6,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step21338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21339⟩, step21340⟩, step21341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21342⟩, True.intro⟩, step21343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5110 : Forces 15 137 11 [1,3,0,0,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11507⟩, step11508⟩, step11509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11510⟩, True.intro⟩, step11511⟩, step11512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11513 : Forces 15 137 12 [1,3,0,0,0,6,9,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step11514 : Forces 15 137 12 [1,3,11,0,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step21344 : Forces 15 137 13 [1,3,0,11,0,6,9,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21345 : Forces 15 137 13 [1,3,12,11,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21346 : Forces 15 137 13 [1,3,0,11,12,6,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21347 : Forces 15 137 13 [1,3,0,11,0,6,9,12,10,8,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(750,p 0xeba62d42d691e314824418820c2),(250,p 0x7592d6a1e314824418820c2)] ?_
  decide +kernel

theorem step21348 : Forces 15 137 13 [1,3,0,11,0,6,9,0,10,8,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30824 : Forces 15 137 14 [1,3,0,11,0,6,9,0,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30825 : Forces 15 137 14 [1,3,13,11,0,6,9,0,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30826 : Forces 15 137 14 [1,3,0,11,13,6,9,0,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step36254 : Forces 15 137 15 [1,3,0,11,0,6,9,13,10,8,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36255 : Forces 15 137 15 [1,3,14,11,0,6,9,13,10,8,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step36256 : Forces 15 137 15 [1,3,0,11,14,6,9,13,10,8,0,12,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36257 : Forces 15 137 15 [1,3,0,11,0,6,9,13,10,8,14,12,5,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step30827 : Forces 15 137 14 [1,3,0,11,0,6,9,13,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step36254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36255⟩, True.intro⟩, step36256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30828 : Forces 15 137 14 [1,3,0,11,0,6,9,0,10,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21349 : Forces 15 137 13 [1,3,0,11,0,6,9,0,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step30824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30825⟩, True.intro⟩, step30826⟩, True.intro⟩, True.intro⟩, step30827⟩, True.intro⟩, True.intro⟩, step30828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11515 : Forces 15 137 12 [1,3,0,11,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21345⟩, True.intro⟩, step21346⟩, True.intro⟩, True.intro⟩, step21347⟩, True.intro⟩, True.intro⟩, step21348⟩, step21349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11516 : Forces 15 137 12 [1,3,0,0,11,6,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 102 [(1,p 0xeba72d439692e5a0e29061282913c718838c2),(5,p 0xeba72d439692e5a0e290612828f34618830c2),(1,p 0xeba72d439692e520e290612828f34618830c2),(2,p 0x74b5ac990838b1c318818c2),(1,p 0x74b5ac99083891c318818c2),(2,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step11517 : Forces 15 137 12 [1,3,0,0,0,6,9,11,10,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step11518 : Forces 15 137 12 [1,3,0,0,0,6,9,0,10,8,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11519 : Forces 15 137 12 [1,3,0,0,0,6,9,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5111 : Forces 15 137 11 [1,3,0,0,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11514⟩, step11515⟩, step11516⟩, True.intro⟩, True.intro⟩, step11517⟩, True.intro⟩, True.intro⟩, step11518⟩, step11519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11520 : Forces 15 137 12 [1,3,0,0,0,6,9,0,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step11521 : Forces 15 137 12 [1,3,11,0,0,6,9,0,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step11522 : Forces 15 137 12 [1,3,0,11,0,6,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11523 : Forces 15 137 12 [1,3,0,0,11,6,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 9999 [(196,p 0xe9cc58e628eae5a0e2d061282913c718838c2),(196,p 0xe9cc58e628eae5a0e29061282913c618830c2),(392,p 0xe9cc58e628baa4a0e250610828f2c418820c2),(589,p 0x398c2a89083891c318818c2)] ?_
  decide +kernel

theorem step21350 : Forces 15 137 13 [1,3,0,0,0,6,9,11,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21351 : Forces 15 137 13 [1,3,12,0,0,6,9,11,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21352 : Forces 15 137 13 [1,3,0,12,0,6,9,11,0,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21353 : Forces 15 137 13 [1,3,0,0,12,6,9,11,0,8,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step21354 : Forces 15 137 13 [1,3,0,0,0,6,9,11,12,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step21355 : Forces 15 137 13 [1,3,0,0,0,6,9,11,0,8,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c4a4c44f34518828c2),(2,p 0x5ca4a04a4e3cd24418820c2),(2,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11524 : Forces 15 137 12 [1,3,0,0,0,6,9,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step21350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21351⟩, step21352⟩, step21353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21354⟩, True.intro⟩, True.intro⟩, step21355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11525 : Forces 15 137 12 [1,3,0,0,0,6,9,0,11,8,10,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11526 : Forces 15 137 12 [1,3,0,0,0,6,9,0,0,8,10,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step5112 : Forces 15 137 11 [1,3,0,0,0,6,9,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step11520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11521⟩, step11522⟩, step11523⟩, True.intro⟩, True.intro⟩, step11524⟩, step11525⟩, True.intro⟩, True.intro⟩, step11526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5113 : Forces 15 137 11 [1,3,0,0,0,6,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step2350 : Forces 15 137 10 [1,3,0,0,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5107⟩, step5108⟩, step5109⟩, True.intro⟩, True.intro⟩, step5110⟩, step5111⟩, True.intro⟩, step5112⟩, step5113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5114 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11527 : Forces 15 137 12 [1,3,10,0,0,6,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step11528 : Forces 15 137 12 [1,3,10,11,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(513,p 0xeba72d464b4a0a9473111ca40c51862883142),(256,p 0x1d74c5a8b94941120e61a3148),(769,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step11529 : Forces 15 137 12 [1,3,10,0,11,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(370,p 0xeba72d464b4a0a92730839478c41862083102),(371,p 0xeba72d45cb4a0a92730839468c41862083102),(740,p 0x7572d6a2a4a504473982108),(741,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step21356 : Forces 15 137 13 [1,3,10,0,0,6,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step21357 : Forces 15 137 13 [1,3,10,12,0,6,11,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step21358 : Forces 15 137 13 [1,3,10,0,12,6,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step21359 : Forces 15 137 13 [1,3,10,0,0,6,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step21360 : Forces 15 137 13 [1,3,10,0,0,6,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step21361 : Forces 15 137 13 [1,3,10,0,0,6,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11530 : Forces 15 137 12 [1,3,10,0,0,6,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21357⟩, step21358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21359⟩, True.intro⟩, step21360⟩, step21361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21362 : Forces 15 137 13 [1,3,10,0,0,6,0,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step21363 : Forces 15 137 13 [1,3,10,12,0,6,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 10003 [(472,p 0x75d396a1ab48b5a0b9473111ca40c51862883142),(94,p 0x7592d6a16b49320e61e3148),(189,p 0x7592d6a16b49320e61a2948),(849,p 0x3ac96b5111ce61a2948),(94,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step21364 : Forces 15 137 13 [1,3,10,0,12,6,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x75d396a18b48b5a0a94730839478c41862083102),(689,p 0xeae5ad44473982108),(345,p 0x3ab96b50739c2108),(345,p 0x5ad6)] ?_
  decide +kernel

theorem step21365 : Forces 15 137 13 [1,3,10,0,0,6,12,9,11,8,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xeb25ad42d691e58841842082102),(833,p 0x7572d6a1a2108),(833,p 0x192d6b1a2108)] ?_
  decide +kernel

theorem step21366 : Forces 15 137 13 [1,3,10,0,0,6,0,9,11,8,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step21367 : Forces 15 137 13 [1,3,10,0,0,6,0,9,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11531 : Forces 15 137 12 [1,3,10,0,0,6,0,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21363⟩, step21364⟩, True.intro⟩, step21365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21366⟩, step21367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21368 : Forces 15 137 13 [1,3,10,0,0,6,0,9,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step21369 : Forces 15 137 13 [1,3,10,12,0,6,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(435,p 0x74e62cb94941120e61a3148),(869,p 0x74c62ca94941120e61a2948)] ?_
  decide +kernel

theorem step39038 : Forces 15 137 16 [1,3,10,0,12,6,0,9,0,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step39039 : Forces 15 137 16 [1,3,10,15,12,6,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step40838 : Forces 15 137 17 [1,3,10,0,12,6,15,9,0,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d2814938949878c41852082902),(2,p 0x74e62cb94940949c68841842082102),(2,p 0x73185494a02108)] ?_
  decide +kernel

theorem step40839 : Forces 15 137 17 [1,3,10,16,12,6,15,9,0,8,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step40840 : Forces 15 137 17 [1,3,10,0,12,6,15,9,16,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step40841 : Forces 15 137 17 [1,3,10,0,12,6,15,9,0,8,11,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39040 : Forces 15 137 16 [1,3,10,0,12,6,15,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step40838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40840⟩, True.intro⟩, True.intro⟩, step40841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40842 : Forces 15 137 17 [1,3,10,0,12,6,0,9,15,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40843 : Forces 15 137 17 [1,3,10,16,12,6,0,9,15,8,11,0,5,2] [] Required := by
  refine collision 3 6 8 11 34 ?_
  decide +kernel

theorem step40844 : Forces 15 137 17 [1,3,10,0,12,6,16,9,15,8,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step40845 : Forces 15 137 17 [1,3,10,0,12,6,0,9,15,8,11,16,5,2] [] Required := by
  refine collision 8 10 11 14 23 ?_
  decide +kernel

theorem step39041 : Forces 15 137 16 [1,3,10,0,12,6,0,9,15,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step40842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40843⟩, True.intro⟩, True.intro⟩, step40844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39042 : Forces 15 137 16 [1,3,10,0,12,6,0,9,0,8,11,15,5,2] [] Required := by
  refine priced 10 [(1,p 0x5cb4a0990730839468a41852082902),(1,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step36258 : Forces 15 137 15 [1,3,10,0,12,6,0,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step39038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39039⟩, True.intro⟩, True.intro⟩, step39040⟩, True.intro⟩, step39041⟩, True.intro⟩, True.intro⟩, step39042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30829 : Forces 15 137 14 [1,3,10,0,12,6,0,9,0,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36258
  decide +kernel

theorem step21370 : Forces 15 137 13 [1,3,10,0,12,6,0,9,0,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30829
  decide +kernel

theorem step39043 : Forces 15 137 16 [1,3,10,0,0,6,12,9,0,8,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step39044 : Forces 15 137 16 [1,3,10,15,0,6,12,9,0,8,11,0,5,2] [] Required := by
  refine priced 10002 [(625,p 0x3a7316398a325a5029271493111ca40c51862883142),(938,p 0x3a63165494a0314a)] ?_
  decide +kernel

theorem step39045 : Forces 15 137 16 [1,3,10,0,15,6,12,9,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step40846 : Forces 15 137 17 [1,3,10,0,0,6,12,9,15,8,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step42172 : Forces 15 137 18 [1,3,10,16,0,6,12,9,15,8,11,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c4911ca40c51852882942),(2,p 0x1d398b1e3148),(2,p 0xe630314a)] ?_
  decide +kernel

theorem step42173 : Forces 15 137 18 [1,3,10,16,17,6,12,9,15,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step42174 : Forces 15 137 18 [1,3,10,16,0,6,12,9,15,8,11,17,5,2] [] Required := by
  refine collision 7 9 11 14 24 ?_
  decide +kernel

theorem step40847 : Forces 15 137 17 [1,3,10,16,0,6,12,9,15,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step42172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40848 : Forces 15 137 17 [1,3,10,0,16,6,12,9,15,8,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step40849 : Forces 15 137 17 [1,3,10,0,0,6,12,9,15,8,11,16,5,2] [] Required := by
  refine collision 8 10 11 14 23 ?_
  decide +kernel

theorem step39046 : Forces 15 137 16 [1,3,10,0,0,6,12,9,15,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step40846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40847⟩, step40848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39047 : Forces 15 137 16 [1,3,10,0,0,6,12,9,0,8,11,15,5,2] [] Required := by
  refine priced 10001 [(417,p 0x5cb4a04a4e25262268c41852082902),(833,p 0x1729281e68841842082102),(833,p 0x1525281a2108)] ?_
  decide +kernel

theorem step36259 : Forces 15 137 15 [1,3,10,0,0,6,12,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step39043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39044⟩, step39045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39046⟩, True.intro⟩, True.intro⟩, step39047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30830 : Forces 15 137 14 [1,3,10,0,0,6,12,9,0,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36259
  decide +kernel

theorem step21371 : Forces 15 137 13 [1,3,10,0,0,6,12,9,0,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30830
  decide +kernel

theorem step21372 : Forces 15 137 13 [1,3,10,0,0,6,0,9,12,8,11,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21373 : Forces 15 137 13 [1,3,10,0,0,6,0,9,0,8,11,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11532 : Forces 15 137 12 [1,3,10,0,0,6,0,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step21368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21369⟩, step21370⟩, True.intro⟩, step21371⟩, True.intro⟩, step21372⟩, True.intro⟩, True.intro⟩, step21373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11533 : Forces 15 137 12 [1,3,10,0,0,6,0,9,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step5115 : Forces 15 137 11 [1,3,10,0,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11528⟩, step11529⟩, True.intro⟩, step11530⟩, True.intro⟩, step11531⟩, True.intro⟩, step11532⟩, step11533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11534 : Forces 15 137 12 [1,3,0,10,0,6,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11535 : Forces 15 137 12 [1,3,11,10,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(513,p 0xeba72d464b4a0a9473111ca40c51862883142),(256,p 0x1d74c5a8b94941120e61a3148),(769,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step11536 : Forces 15 137 12 [1,3,0,10,11,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step21374 : Forces 15 137 13 [1,3,0,10,0,6,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step21375 : Forces 15 137 13 [1,3,12,10,0,6,11,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step21376 : Forces 15 137 13 [1,3,0,10,12,6,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(81,p 0x3ae9cb51d312814938a4984a4a34618830c2),(244,p 0x3ae9cb51b312814938a4984a4a34618830c2),(163,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(122,p 0x1d74e5a8b96940949c4a4c34418820c2),(122,p 0x1d74c5a8a94940949c4a4c24418820c2),(244,p 0x75d2d6a2a525024418820c2),(244,p 0x7592d6a2a4a5024318818c2)] ?_
  decide +kernel

theorem step21377 : Forces 15 137 13 [1,3,0,10,0,6,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step21378 : Forces 15 137 13 [1,3,0,10,0,6,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step21379 : Forces 15 137 13 [1,3,0,10,0,6,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11537 : Forces 15 137 12 [1,3,0,10,0,6,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21375⟩, True.intro⟩, step21376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21377⟩, True.intro⟩, step21378⟩, step21379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21380 : Forces 15 137 13 [1,3,0,10,0,6,0,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21381 : Forces 15 137 13 [1,3,12,10,0,6,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 10003 [(472,p 0x75d396a1ab48b5a0b9473111ca40c51862883142),(94,p 0x7592d6a16b49320e61e3148),(189,p 0x7592d6a16b49320e61a2948),(849,p 0x3ac96b5111ce61a2948),(94,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step21382 : Forces 15 137 13 [1,3,0,10,12,6,0,9,11,8,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step21383 : Forces 15 137 13 [1,3,0,10,0,6,12,9,11,8,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(750,p 0xeba62d42d691e314824418820c2),(250,p 0x7592d6a1e314824418820c2)] ?_
  decide +kernel

theorem step21384 : Forces 15 137 13 [1,3,0,10,0,6,0,9,11,8,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step21385 : Forces 15 137 13 [1,3,0,10,0,6,0,9,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step11538 : Forces 15 137 12 [1,3,0,10,0,6,0,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21381⟩, True.intro⟩, step21382⟩, True.intro⟩, step21383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21384⟩, step21385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11539 : Forces 15 137 12 [1,3,0,10,0,6,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step21386 : Forces 15 137 13 [1,3,0,10,0,6,0,9,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21387 : Forces 15 137 13 [1,3,12,10,0,6,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step21388 : Forces 15 137 13 [1,3,0,10,12,6,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step21389 : Forces 15 137 13 [1,3,0,10,0,6,12,9,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30831 : Forces 15 137 14 [1,3,0,10,0,6,0,9,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30832 : Forces 15 137 14 [1,3,13,10,0,6,0,9,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30833 : Forces 15 137 14 [1,3,0,10,13,6,0,9,12,8,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step36260 : Forces 15 137 15 [1,3,0,10,0,6,13,9,12,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36261 : Forces 15 137 15 [1,3,14,10,0,6,13,9,12,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step36262 : Forces 15 137 15 [1,3,0,10,14,6,13,9,12,8,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36263 : Forces 15 137 15 [1,3,0,10,0,6,13,9,12,8,14,11,5,2] [] Required := by
  refine collision 5 9 9 14 40 ?_
  decide +kernel

theorem step30834 : Forces 15 137 14 [1,3,0,10,0,6,13,9,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step36260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36261⟩, True.intro⟩, step36262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30835 : Forces 15 137 14 [1,3,0,10,0,6,0,9,12,8,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step21390 : Forces 15 137 13 [1,3,0,10,0,6,0,9,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step30831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30832⟩, True.intro⟩, step30833⟩, True.intro⟩, step30834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21391 : Forces 15 137 13 [1,3,0,10,0,6,0,9,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11540 : Forces 15 137 12 [1,3,0,10,0,6,0,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step21386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21387⟩, True.intro⟩, step21388⟩, True.intro⟩, step21389⟩, True.intro⟩, step21390⟩, True.intro⟩, step21391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5116 : Forces 15 137 11 [1,3,0,10,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11535⟩, True.intro⟩, step11536⟩, True.intro⟩, step11537⟩, True.intro⟩, step11538⟩, True.intro⟩, step11539⟩, step11540⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
