import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3159 : Forces 15 137 10 [1,6,0,0,0,8,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa49cc44f34518828c2),(2,p 0x75d2d6a2eaa641cc3cd24418820c2),(2,p 0x1d2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3160 : Forces 15 137 10 [1,6,9,0,0,8,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(192,p 0x3ae9cb51d5d528e62278c41862083102),(193,p 0x3ae9cb5195d528e62278c41852082902),(384,p 0x3ae9cb5175d524e62268c41852082902),(385,p 0xeae5ad45534473986922106),(384,p 0xeae5ad45514473986922106)] ?_
  decide +kernel

theorem step7746 : Forces 15 137 11 [1,6,0,9,0,8,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step7747 : Forces 15 137 11 [1,6,10,9,0,8,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1d74e5a8caea9473111ca40c51862883142),(208,p 0x75d396a2eaa641cc3c62902946),(313,p 0xeae5ad4555447398294a),(312,p 0xeae5ad4551447398294a)] ?_
  decide +kernel

theorem step7748 : Forces 15 137 11 [1,6,0,9,10,8,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8caea92730839439c834518828c2),(434,p 0x1d2d6b2a9a239cc1c318818c2)] ?_
  decide +kernel

theorem step7749 : Forces 15 137 11 [1,6,0,9,0,8,10,0,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(219,p 0x1d74e5a8eae520e290622394834618830c2),(82,p 0x1d74e5a8dae520e290622394834518828c2),(382,p 0x1d74e5a8baa520e290622394834518828c2),(273,p 0x1d74e5a8baa520e25061e31482c418820c2),(137,p 0x1d5cb5a8aaa420e21061a294824418820c2)] ?_
  decide +kernel

theorem step7750 : Forces 15 137 11 [1,6,0,9,0,8,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(182,p 0x1d74e5a8c96941528e622394834618830c2),(545,p 0x1d74e5a8c96941528e622394834518828c2),(182,p 0x1d74e5a8b94941520e61e31482c418820c2),(182,p 0x1d5cb5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step7751 : Forces 15 137 11 [1,6,0,9,0,8,0,0,10,4,0,0,3,2] [] Required := by
  refine priced 10004 [(213,p 0x1d74e5a872d25d528e622394834618830c2),(532,p 0x1d74e5a86ad25d528e622394834518828c2),(159,p 0xeae5ad45511ce61a294824418820c2),(266,p 0xeae5ad45511ce61a294824318818c2),(107,p 0x398c2278e730529418c6)] ?_
  decide +kernel

theorem step7752 : Forces 15 137 11 [1,6,0,9,0,8,0,0,0,4,10,0,3,2] [] Required := by
  refine priced 10000 [(114,p 0x1d398b1cc51b5d528e622394834618830c2),(284,p 0x1d398b1cc51b5d528e622394834518828c2),(284,p 0x1d398b1cc5175d528e622394834518828c2),(113,p 0x1d398b1cc51755520e62231482c518828c2),(114,p 0x1d398b1cc51755520e61e31482c418820c2),(114,p 0x7318553447398314a24318818c2),(113,p 0x7318553447398314a1c318818c2),(114,p 0x1cc61344739c294a1c318818c2)] ?_
  decide +kernel

theorem step7753 : Forces 15 137 11 [1,6,0,9,0,8,0,0,0,4,0,10,3,2] [] Required := by
  refine priced 9997 [(357,p 0xe9cb51d5d528e622394834618830c2),(357,p 0xe9cb51755528e622394834518828c2),(238,p 0xe9cb51755520e61e31482c418820c2),(477,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step3161 : Forces 15 137 10 [1,6,0,9,0,8,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7747⟩, True.intro⟩, step7748⟩, True.intro⟩, step7749⟩, step7750⟩, step7751⟩, True.intro⟩, step7752⟩, step7753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3162 : Forces 15 137 10 [1,6,0,0,9,8,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 80 [(2,p 0x3ae9cb51d5d528e612729134618830c2),(2,p 0x3ae9cb51d5d528e610728f34618830c2),(1,p 0x3ae9cb5195d524e610728f34518828c2),(1,p 0x3ae9cb51755524e610728f34518828c2),(4,p 0x1d5cb5a8aa288e73091c318818c2),(1,p 0xc6304210)] ?_
  decide +kernel

theorem step3163 : Forces 15 137 10 [1,6,0,0,0,8,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(513,p 0x3ae9cb5195ca41c520c44f34518828c2),(256,p 0x3ae9cb51954a41c520c44f34518828c2),(128,p 0x3ae9cb51754a41c4a0c3cd2c418820c2),(257,p 0x1d5cb5a8aa2420e34924318818c2),(128,p 0x74b5acaa2420e3491c318818c2)] ?_
  decide +kernel

theorem step7754 : Forces 15 137 11 [1,6,0,0,0,8,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16841 : Forces 15 137 12 [1,6,10,0,0,8,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step16842 : Forces 15 137 12 [1,6,10,11,0,8,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(682,p 0xeba72d464b4a0a9273111ca40c51852882942),(57,p 0x3ae9cb51729282641cc3c62902946),(56,p 0x3ae9ab51529282641cc3c62902946),(57,p 0x1d74d5a8a94941320e61a2948),(57,p 0x1d64b5a8a94941120e61a2948),(455,p 0x1d5cb5a8a94941120e61a2948),(56,p 0x7572d6a2a5250447398314a)] ?_
  decide +kernel

theorem step16843 : Forces 15 137 12 [1,6,10,0,11,8,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0xeba72d474b4a0a94730839478c41862083102),(357,p 0xeba72d464b4a0a94730839478c41862083102),(715,p 0x1d5cb5a852524473982108)] ?_
  decide +kernel

theorem step16844 : Forces 15 137 12 [1,6,10,0,0,8,11,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(702,p 0xeba72d45cb4a0524e29262278c41852082902),(175,p 0x75d396a2e525029272268a41842082102),(351,p 0xeae5ad45494a06922106),(351,p 0xeae5ad42929162108)] ?_
  decide +kernel

theorem step16845 : Forces 15 137 12 [1,6,10,0,0,8,0,9,11,4,0,0,3,2] [] Required := by
  refine priced 42 [(3,p 0xeba72d4396916b41528e62278c41862083102),(1,p 0xeae5ad44473986922106),(1,p 0xe96b5911ce6162108)] ?_
  decide +kernel

theorem step16846 : Forces 15 137 12 [1,6,10,0,0,8,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(114,p 0xe9cc58e628d96941528e62278c41862083102),(284,p 0xe9cc58e628d96941528e62278c41852082902),(284,p 0xe9cc58e628b96941528e62278c41852082902),(113,p 0xe9cc58e628b94941520e62268a41852082902),(114,p 0xe9cc58e628b94941520e61e68a41842082102),(114,p 0x398c2a4a504473986922106),(113,p 0xe630a9294111ce61a2108),(114,p 0xe6304a521ce7162108)] ?_
  decide +kernel

theorem step16847 : Forces 15 137 12 [1,6,10,0,0,8,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7755 : Forces 15 137 11 [1,6,10,0,0,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16842⟩, step16843⟩, True.intro⟩, step16844⟩, True.intro⟩, step16845⟩, True.intro⟩, step16846⟩, step16847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7756 : Forces 15 137 11 [1,6,0,10,0,8,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(163,p 0x1d74e5a8c96941528e622394834618830c2),(598,p 0x1d74e5a8c96941528e622394834518828c2),(109,p 0x1d74e5a8b94941520e61e31482c418820c2),(217,p 0x1d64b5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step16848 : Forces 15 137 12 [1,6,0,0,10,8,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16849 : Forces 15 137 12 [1,6,11,0,10,8,0,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step16850 : Forces 15 137 12 [1,6,0,11,10,8,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d464b4a0a92730839439c834518828c2),(434,p 0xe96b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step16851 : Forces 15 137 12 [1,6,0,0,10,8,11,9,0,4,0,0,3,2] [] Required := by
  refine priced 10004 [(552,p 0x75d396a325a50292714930f34518828c2),(276,p 0x75d396a2e5250292712930f34518828c2),(69,p 0x3ae9cb517292814938d2c418820c2),(413,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step16852 : Forces 15 137 12 [1,6,0,0,10,8,0,9,11,4,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d4396916b41528e612728f34618830c2),(370,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step16853 : Forces 15 137 12 [1,6,0,0,10,8,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96941524e610728f34518828c2),(172,p 0xe9cc58e628b96941524e610728d2c418820c2)] ?_
  decide +kernel

theorem step28468 : Forces 15 137 13 [1,6,0,0,10,8,0,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28469 : Forces 15 137 13 [1,6,12,0,10,8,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step28470 : Forces 15 137 13 [1,6,0,12,10,8,0,9,0,4,0,11,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3a72d474c4a0a94730939441c834618830c2),(674,p 0x3a72d45cb4a0a92730839439c834518828c2),(112,p 0x16b59529282239cc24318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step28471 : Forces 15 137 13 [1,6,0,0,10,8,12,9,0,4,0,11,3,2] [] Required := by
  refine priced 10004 [(435,p 0x1d396a325a50292714930f34518828c2),(217,p 0x1d396a2e5250292712930f34518828c2),(218,p 0xe9cb517292814938d2c418820c2),(652,p 0x5cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step28472 : Forces 15 137 13 [1,6,0,0,10,8,0,9,12,4,0,11,3,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step28473 : Forces 15 137 13 [1,6,0,0,10,8,0,9,0,4,12,11,3,2] [] Required := by
  refine collision 9 11 11 14 16 ?_
  decide +kernel

theorem step16854 : Forces 15 137 12 [1,6,0,0,10,8,0,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step28468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28469⟩, step28470⟩, True.intro⟩, True.intro⟩, step28471⟩, True.intro⟩, step28472⟩, True.intro⟩, step28473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7757 : Forces 15 137 11 [1,6,0,0,10,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16849⟩, step16850⟩, True.intro⟩, True.intro⟩, step16851⟩, True.intro⟩, step16852⟩, True.intro⟩, step16853⟩, step16854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7758 : Forces 15 137 11 [1,6,0,0,0,8,10,9,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x1d74e5a8b96940a49c524c44f34518828c2),(333,p 0x1d74e5a8b94940a49c4a4c44d2c418820c2),(333,p 0x74b5ac52522c91c318818c2)] ?_
  decide +kernel

theorem step7759 : Forces 15 137 11 [1,6,0,0,0,8,0,9,10,4,0,0,3,2] [] Required := by
  refine priced 10001 [(86,p 0x1d74e5a872d239682e59cc5513c618830c2),(288,p 0x1d74e5a872d239682e51cc4d134618830c2),(172,p 0x1d74e5a872d235682a51cc4d134618830c2),(316,p 0x7572d6a2641cc34b24418820c2),(345,p 0x74b5ac41ce34924318818c2)] ?_
  decide +kernel

theorem step7760 : Forces 15 137 11 [1,6,0,0,0,8,0,9,0,4,10,0,3,2] [] Required := by
  refine priced 10000 [(114,p 0x1d398b1cc51b2d282a51cc44f34618830c2),(284,p 0x1d398b1cc51b2d282a51cc44f34518828c2),(284,p 0x1d398b1cc5172d282a51cc44f34518828c2),(113,p 0x1d398b1cc51729282a41cc44d2c518828c2),(114,p 0x1d398b1cc51729282a41cc3cd2c418820c2),(114,p 0x1cc61525282239cc34924318818c2),(113,p 0x1cc61525282239cc3491c318818c2),(114,p 0x1cc6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step16855 : Forces 15 137 12 [1,6,0,0,0,8,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step28474 : Forces 15 137 13 [1,6,11,0,0,8,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step28475 : Forces 15 137 13 [1,6,11,12,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10000 [(278,p 0x3a72d45ca4a0a90730f18a40c51852882942),(555,p 0xe9cb51729282a41cc3c62902946),(278,p 0xe9cb51729282641cc3c62902946),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step28476 : Forces 15 137 13 [1,6,11,0,12,8,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 9999 [(833,p 0x3a72d45ca4a0a90730839468c41852082902),(834,p 0x172d6a2a4a504473982108),(833,p 0x2d6b14948739c2108)] ?_
  decide +kernel

theorem step28477 : Forces 15 137 13 [1,6,11,0,0,8,12,9,0,4,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step28478 : Forces 15 137 13 [1,6,11,0,0,8,0,9,12,4,0,10,3,2] [] Required := by
  refine priced 10000 [(323,p 0x1d396a16b49320e61e68841842082102),(967,p 0xe96b51120e61a68841842082102),(968,p 0x16b5911ce61a2108),(1290,p 0x5ad61ce71a2108)] ?_
  decide +kernel

theorem step28479 : Forces 15 137 13 [1,6,11,0,0,8,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step16856 : Forces 15 137 12 [1,6,11,0,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step28474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28475⟩, step28476⟩, True.intro⟩, step28477⟩, True.intro⟩, step28478⟩, True.intro⟩, step28479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28480 : Forces 15 137 13 [1,6,0,11,0,8,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28481 : Forces 15 137 13 [1,6,12,11,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10003 [(179,p 0x3a72d45ca4a0a9273111ca40c51852882942),(714,p 0xe9cb51529282641cc3c62902946),(178,p 0x64b5a8a94941120e61a2948),(1072,p 0x5cb5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step28482 : Forces 15 137 13 [1,6,0,11,12,8,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3a72d474c4a0a94730939441c834618830c2),(674,p 0x3a72d45cb4a0a92730839439c834518828c2),(112,p 0x16b59529282239cc24318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step38403 : Forces 15 137 15 [1,6,0,11,0,8,12,9,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step38404 : Forces 15 137 15 [1,6,14,11,0,8,12,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step38405 : Forces 15 137 15 [1,6,0,11,14,8,12,9,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(312,p 0xe9cb51b2d2814938a4984a4a34618830c2),(313,p 0x74e5a8c96940a49c524c34518828c2),(313,p 0x74e5a8b94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step38406 : Forces 15 137 15 [1,6,0,11,0,8,12,9,14,4,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a862d22d6822394834518828c2)] ?_
  decide +kernel

theorem step38407 : Forces 15 137 15 [1,6,0,11,0,8,12,9,0,4,14,10,3,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step35133 : Forces 15 137 14 [1,6,0,11,0,8,12,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step38403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38404⟩, True.intro⟩, step38405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38406⟩, True.intro⟩, step38407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28483 : Forces 15 137 13 [1,6,0,11,0,8,12,9,0,4,0,10,3,2] [] Required := by
  refine advance 11 13 ?_ step35133
  decide +kernel

theorem step28484 : Forces 15 137 13 [1,6,0,11,0,8,0,9,12,4,0,10,3,2] [] Required := by
  refine priced 9997 [(714,p 0x3a72d4396918b41528e622394834518828c2),(2143,p 0xe738529418c6)] ?_
  decide +kernel

theorem step28485 : Forces 15 137 13 [1,6,0,11,0,8,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step16857 : Forces 15 137 12 [1,6,0,11,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step28480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28481⟩, True.intro⟩, step28482⟩, True.intro⟩, step28483⟩, True.intro⟩, step28484⟩, True.intro⟩, step28485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28486 : Forces 15 137 13 [1,6,0,0,11,8,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28487 : Forces 15 137 13 [1,6,12,0,11,8,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step28488 : Forces 15 137 13 [1,6,0,12,11,8,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3a72d474c4a0a94730939441c834618830c2),(674,p 0x3a72d45cb4a0a92730839439c834518828c2),(112,p 0x16b59529282239cc24318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step28489 : Forces 15 137 13 [1,6,0,0,11,8,12,9,0,4,0,10,3,2] [] Required := by
  refine priced 5002 [(326,p 0x1d396a325a50292714930f34518828c2),(109,p 0x1d396a2e5250292714930f34518828c2),(217,p 0x172d6a1494891c318818c2)] ?_
  decide +kernel

theorem step28490 : Forces 15 137 13 [1,6,0,0,11,8,0,9,12,4,0,10,3,2] [] Required := by
  refine priced 10007 [(270,p 0x3a72d439691cb41728e61472933c618830c2),(271,p 0x3a72d439691cb41528e612728f34618830c2),(1081,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step28491 : Forces 15 137 13 [1,6,0,0,11,8,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16858 : Forces 15 137 12 [1,6,0,0,11,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step28486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28487⟩, step28488⟩, True.intro⟩, True.intro⟩, step28489⟩, True.intro⟩, step28490⟩, True.intro⟩, step28491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16859 : Forces 15 137 12 [1,6,0,0,0,8,11,9,0,4,0,10,3,2] [] Required := by
  refine priced 10003 [(465,p 0x74e5a8b94940a49c524c44f34518828c2),(582,p 0x74e5a8b94940a49c4a4c44d2c418820c2),(232,p 0x172d6a2a525034b24318818c2),(116,p 0xb5ac52522c91c318818c2)] ?_
  decide +kernel

theorem step16860 : Forces 15 137 12 [1,6,0,0,0,8,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step16861 : Forces 15 137 12 [1,6,0,0,0,8,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 9 11 11 14 15 ?_
  decide +kernel

theorem step7761 : Forces 15 137 11 [1,6,0,0,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step16855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16856⟩, step16857⟩, step16858⟩, True.intro⟩, step16859⟩, True.intro⟩, step16860⟩, True.intro⟩, step16861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3164 : Forces 15 137 10 [1,6,0,0,0,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7755⟩, step7756⟩, step7757⟩, True.intro⟩, step7758⟩, True.intro⟩, step7759⟩, True.intro⟩, step7760⟩, step7761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3165 : Forces 15 137 10 [1,6,0,0,0,8,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 10001 [(14,p 0x3ae9cb50e5a4cae59cc5513c618830c2),(128,p 0x3ae9cb50e5a4bae51cc4d13c618830c2),(311,p 0x3ae9cb50e5a4baa51cc44f34618830c2),(255,p 0x3ae9cb50e5a4baa51cc3cf34518828c2),(128,p 0x1d5cb5a8aaa41cc34b24418820c2),(368,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3166 : Forces 15 137 10 [1,6,0,0,0,8,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 10001 [(225,p 0x3a7316398a3acae59cc4d13c618830c2),(451,p 0x3a7316398a32baa49cc44f34518828c2),(270,p 0x3a7316398a2eaa641cc3cd24418820c2),(45,p 0x398c2689e39cc3491c318818c2),(180,p 0x44739c18c6)] ?_
  decide +kernel

theorem step3167 : Forces 15 137 10 [1,6,0,0,0,8,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 9998 [(317,p 0x1d396a3abaa51cc44f34618830c2),(477,p 0x1d396a2eaaa41cc44d2c418820c2),(158,p 0x1d396a2eaa641cc3cd2c418820c2),(159,p 0x2d6b2a8a239cc3491c318818c2),(1270,p 0x1344739c59218c6)] ?_
  decide +kernel

theorem step1684 : Forces 15 137 9 [1,6,0,0,0,8,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step3159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3160⟩, step3161⟩, step3162⟩, True.intro⟩, step3163⟩, step3164⟩, step3165⟩, True.intro⟩, step3166⟩, step3167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3168 : Forces 15 137 10 [1,6,0,0,0,0,8,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32b94839344f34518828c2),(2,p 0x75d2d6a2ea9283913cd24418820c2),(2,p 0x1d2d6b2a990838f3491c318818c2)] ?_
  decide +kernel

theorem step7762 : Forces 15 137 11 [1,6,9,0,0,0,8,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step7763 : Forces 15 137 11 [1,6,9,10,0,0,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 10005 [(65,p 0x1d74e5a8eae5a0e55320a40e51872883942),(129,p 0x1d74e5a8cae5a0e5511ca40c51852882942),(387,p 0x1d74e5a8cae520e4d11ca40c51852882942),(129,p 0x1d74e5a8cae520e4d11ca40a51852882942),(64,p 0x3ac96b5154c941c89e2948),(387,p 0x3ab96b5154c841c79a2948),(452,p 0xeae5ad455121071e294a)] ?_
  decide +kernel

theorem step16862 : Forces 15 137 12 [1,6,9,0,10,0,8,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16863 : Forces 15 137 12 [1,6,9,11,10,0,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16864 : Forces 15 137 12 [1,6,9,0,10,11,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(43,p 0xeba72d47572d0714830a41478e41862083102),(86,p 0xeba72d4757290714830841478e41862083102),(431,p 0xeba72d4657290712830841478c41852082902),(259,p 0xeba72d45d5290712830841478c41852082902),(603,p 0x3ab96b5154c841c2108)] ?_
  decide +kernel

theorem step16865 : Forces 15 137 12 [1,6,9,0,10,0,8,11,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(40,p 0xeba72d474b4a05a4e54831478c41852082902),(321,p 0xeba72d45cb4a0524e54831478c41852082902),(603,p 0xeba72d45ca4a0524e4c831468a41852082902),(201,p 0x7572d6a2a52503c63142908),(200,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step16866 : Forces 15 137 12 [1,6,9,0,10,0,8,0,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step16867 : Forces 15 137 12 [1,6,9,0,10,0,8,0,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step16868 : Forces 15 137 12 [1,6,9,0,10,0,8,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7764 : Forces 15 137 11 [1,6,9,0,10,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16863⟩, True.intro⟩, step16864⟩, True.intro⟩, step16865⟩, step16866⟩, True.intro⟩, step16867⟩, step16868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7765 : Forces 15 137 11 [1,6,9,0,0,10,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(149,p 0x1d74e5a8eae5a0e29062278c41852082902),(150,p 0x1d74e5a8cae520e29062278c41852082902),(298,p 0x1d74e5a8bae520e29062278c41852082902),(149,p 0x1d74e5a8bae520e25062278c41852082902),(896,p 0x3ab96b51544841c6922106)] ?_
  decide +kernel

theorem step7766 : Forces 15 137 11 [1,6,9,0,0,0,8,10,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(355,p 0x1d74e5a8b96940a49caa278c41852082902),(212,p 0x1d74e5a8b96940a49c9a268a41852082902),(355,p 0x1d74e5a8b94940a49c9a268a41852082902),(284,p 0x3ab96b51529281e6922106),(142,p 0xeae5ad429291e6922106),(141,p 0x3ab96b50a4a47962108)] ?_
  decide +kernel

theorem step7767 : Forces 15 137 11 [1,6,9,0,0,0,8,0,10,4,0,0,3,2] [] Required := by
  refine priced 10004 [(76,p 0x1d74e5a872d25cb41caa678e41862083102),(682,p 0x1d74e5a86ad25ca41caa278c41852082902),(151,p 0xeae5ad454841c79a58841842082102),(227,p 0x3ab96b51321071e6922106),(228,p 0x1ac6084206962108)] ?_
  decide +kernel

theorem step7768 : Forces 15 137 11 [1,6,9,0,0,0,8,0,0,4,10,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1d398b1cc5195ca41c9a278c41852082902),(834,p 0x1ac61544841c7962108)] ?_
  decide +kernel

theorem step7769 : Forces 15 137 11 [1,6,9,0,0,0,8,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step3169 : Forces 15 137 10 [1,6,9,0,0,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7763⟩, step7764⟩, step7765⟩, True.intro⟩, step7766⟩, step7767⟩, True.intro⟩, step7768⟩, step7769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3170 : Forces 15 137 10 [1,6,0,9,0,0,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(153,p 0x3ae9cb51d5ca41caa2394834518828c2),(267,p 0x3ae9cb5195ca41caa2394834518828c2),(267,p 0x3ae9cb51754a41caa239482c518828c2),(267,p 0x3ae9cb51754a41c99e39482c518828c2),(38,p 0x3ab96b51554841c89a294824418820c2),(191,p 0x3a5ad655121071e294a24318818c2)] ?_
  decide +kernel

theorem step7770 : Forces 15 137 11 [1,6,0,0,9,0,8,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16869 : Forces 15 137 12 [1,6,10,0,9,0,8,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16870 : Forces 15 137 12 [1,6,10,11,9,0,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16871 : Forces 15 137 12 [1,6,10,0,9,11,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(43,p 0xeba72d47572d0714830a41478e41862083102),(86,p 0xeba72d4757290714830841478e41862083102),(431,p 0xeba72d4657290712830841478c41852082902),(259,p 0xeba72d45d5290712830841478c41852082902),(603,p 0x3ab96b5154c841c2108)] ?_
  decide +kernel

theorem step16872 : Forces 15 137 12 [1,6,10,0,9,0,8,11,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(40,p 0xeba72d474b4a05a4e54831478c41852082902),(321,p 0xeba72d45cb4a0524e54831478c41852082902),(603,p 0xeba72d45ca4a0524e4c831468a41852082902),(201,p 0x7572d6a2a52503c63142908),(200,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step16873 : Forces 15 137 12 [1,6,10,0,9,0,8,0,11,4,0,0,3,2] [] Required := by
  refine priced 9999 [(96,p 0xeba72d439692e5a0e54a31478e41862083102),(385,p 0xeba72d439692e520e54831478c41852082902),(192,p 0xeba72d431692e520e4c831478c41852082902),(192,p 0x1d5cb5a8a90838f18c5162106),(577,p 0x1d5cb5a8990838f18c5162106)] ?_
  decide +kernel

theorem step16874 : Forces 15 137 12 [1,6,10,0,9,0,8,0,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16875 : Forces 15 137 12 [1,6,10,0,9,0,8,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7771 : Forces 15 137 11 [1,6,10,0,9,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16870⟩, True.intro⟩, step16871⟩, True.intro⟩, step16872⟩, step16873⟩, True.intro⟩, step16874⟩, step16875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7772 : Forces 15 137 11 [1,6,0,10,9,0,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1d74e5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7773 : Forces 15 137 11 [1,6,0,0,9,10,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(65,p 0x1d74e5a8eb65a0e29061482913c618830c2),(65,p 0x1d74e5a8eae520e29061482913c618830c2),(65,p 0x1d74e5a8eae520e290614829134618830c2),(519,p 0x1d74e5a8cae520e250610828f34518828c2),(130,p 0x7572d6a2a990838b1c318818c2),(520,p 0x7572d6a2a890838b1c318818c2),(130,p 0x7572d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step7774 : Forces 15 137 11 [1,6,0,0,9,0,8,10,0,4,0,0,3,2] [] Required := by
  refine priced 10004 [(149,p 0x1d74e5a8c96940a49ca90628f34518828c2),(150,p 0x1d74e5a8b96940a49ca90628f2c518828c2),(298,p 0x1d74e5a8b96940a49c990628f2c518828c2),(299,p 0x1d74e5a8b94940a49c990628d2c518828c2),(597,p 0xeae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step7775 : Forces 15 137 11 [1,6,0,0,9,0,8,0,10,4,0,0,3,2] [] Required := by
  refine priced 10004 [(171,p 0x1d74e5a872d25ca41ca92628f3c618830c2),(375,p 0x1d74e5a872d25ca41ca90628f34518828c2),(171,p 0x1d74e5a862d25ca41c990628f34518828c2),(512,p 0xeae5ad454841c78c628b24318818c2),(68,p 0x731821080c63091c318818c2)] ?_
  decide +kernel

theorem step7776 : Forces 15 137 11 [1,6,0,0,9,0,8,0,0,4,10,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195ca41c990628f34518828c2),(434,p 0x1cc6154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7777 : Forces 15 137 11 [1,6,0,0,9,0,8,0,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(308,p 0xe9cb51d5ca41ca90628f34518828c2),(307,p 0xe9cb51754a41c990628f2c518828c2),(308,p 0xe9cb51754a41c890628f2c518828c2),(462,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3171 : Forces 15 137 10 [1,6,0,0,9,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7771⟩, step7772⟩, True.intro⟩, step7773⟩, True.intro⟩, step7774⟩, step7775⟩, True.intro⟩, step7776⟩, step7777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3172 : Forces 15 137 10 [1,6,0,0,0,9,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(513,p 0x3ae9cb5195ca41c520c44f34518828c2),(256,p 0x3ae9cb51954a41c520c44f34518828c2),(128,p 0x3ae9cb51754a41c4a0c3cd2c418820c2),(257,p 0x1d5cb5a8aa2420e34924318818c2),(128,p 0x74b5acaa2420e3491c318818c2)] ?_
  decide +kernel

theorem step3173 : Forces 15 137 10 [1,6,0,0,0,0,8,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x3ae9cb5172d2814939544f2c518828c2),(334,p 0x3ae9cb517292814939544f2c518828c2),(333,p 0x3ae9cb517292814939344d2c518828c2),(333,p 0x1d5cb5a8a92940f2c91c318818c2)] ?_
  decide +kernel

theorem step3174 : Forces 15 137 10 [1,6,0,0,0,0,8,0,9,4,0,0,3,2] [] Required := by
  refine priced 9997 [(139,p 0x3ae9cb50e5a4b9683954cf3c618830c2),(139,p 0x3ae9cb50e5a4b9483954cf34518828c2),(416,p 0x3ae9cb50e5a4b94839544f34518828c2),(139,p 0x3ab96b50b5a4a92838f34b24418820c2),(417,p 0x74b5ac990838f34b24318818c2)] ?_
  decide +kernel

theorem step3175 : Forces 15 137 10 [1,6,0,0,0,0,8,0,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(114,p 0x3a7316398a36b94839544f34618830c2),(284,p 0x3a7316398a36b94839544f34518828c2),(284,p 0x3a7316398a2eb94839544f34518828c2),(113,p 0x3a7316398a2ea94839144d2c518828c2),(114,p 0x3a7316398a2ea9483913cd2c418820c2),(114,p 0x398c2a990838f34924318818c2),(113,p 0x398c2a990838f3491c318818c2),(114,p 0xe630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3176 : Forces 15 137 10 [1,6,0,0,0,0,8,0,0,4,0,9,3,2] [] Required := by
  refine priced 10004 [(781,p 0x1d396a32a94839344f2c518828c2),(157,p 0x1d396a32a94839344f2c418820c2),(624,p 0x2d6b2a890838f2c91c318818c2),(313,p 0x4c84206962108)] ?_
  decide +kernel

theorem step1685 : Forces 15 137 9 [1,6,0,0,0,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step3168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3169⟩, step3170⟩, step3171⟩, step3172⟩, True.intro⟩, step3173⟩, step3174⟩, True.intro⟩, step3175⟩, step3176⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
