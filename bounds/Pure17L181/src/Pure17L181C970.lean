import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88338 : Forces 17 181 15 [1,3,0,0,0,12,8,0,0,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step88339 : Forces 17 181 15 [1,3,14,0,0,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step109381 : Forces 17 181 16 [1,3,0,14,0,12,8,0,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109382 : Forces 17 181 16 [1,3,15,14,0,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step109383 : Forces 17 181 16 [1,3,0,14,15,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x2141ac4282d46592d0714830941442083c718838c2),(257,p 0x2141ac4272d46592d0714830941442083c718838c2),(256,p 0x10a0d61b316a32a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138029 : Forces 17 181 17 [1,3,0,14,0,12,8,15,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step138030 : Forces 17 181 17 [1,3,16,14,0,12,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138031 : Forces 17 181 17 [1,3,0,14,16,12,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step161970 : Forces 17 181 18 [1,3,0,14,0,12,8,15,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step161971 : Forces 17 181 18 [1,3,17,14,0,12,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step161972 : Forces 17 181 18 [1,3,0,14,17,12,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step173813 : Forces 17 181 19 [1,3,0,14,0,12,8,15,16,9,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173814 : Forces 17 181 19 [1,3,18,14,0,12,8,15,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step173815 : Forces 17 181 19 [1,3,0,14,18,12,8,15,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 52 ?_
  decide +kernel

theorem step173816 : Forces 17 181 19 [1,3,0,14,0,12,8,15,16,9,17,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161973 : Forces 17 181 18 [1,3,0,14,0,12,8,15,16,9,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173814⟩, True.intro⟩, step173815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161974 : Forces 17 181 18 [1,3,0,14,0,12,8,15,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138032 : Forces 17 181 17 [1,3,0,14,0,12,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161971⟩, True.intro⟩, step161972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161973⟩, True.intro⟩, step161974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138033 : Forces 17 181 17 [1,3,0,14,0,12,8,15,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step138034 : Forces 17 181 17 [1,3,0,14,0,12,8,15,0,9,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step109384 : Forces 17 181 16 [1,3,0,14,0,12,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138030⟩, True.intro⟩, step138031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138032⟩, True.intro⟩, step138033⟩, True.intro⟩, step138034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138035 : Forces 17 181 17 [1,3,0,14,0,12,8,0,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step138036 : Forces 17 181 17 [1,3,16,14,0,12,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138037 : Forces 17 181 17 [1,3,0,14,16,12,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138038 : Forces 17 181 17 [1,3,0,14,0,12,8,16,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step161975 : Forces 17 181 18 [1,3,0,14,0,12,8,0,15,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161976 : Forces 17 181 18 [1,3,17,14,0,12,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step173817 : Forces 17 181 19 [1,3,0,14,17,12,8,0,15,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173818 : Forces 17 181 19 [1,3,18,14,17,12,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173819 : Forces 17 181 19 [1,3,0,14,17,12,8,18,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173820 : Forces 17 181 19 [1,3,0,14,17,12,8,0,15,9,16,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step161977 : Forces 17 181 18 [1,3,0,14,17,12,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161978 : Forces 17 181 18 [1,3,0,14,0,12,8,17,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step161979 : Forces 17 181 18 [1,3,0,14,0,12,8,0,15,9,16,10,17,6,5,2] [] Required := by
  refine collision 8 11 11 16 40 ?_
  decide +kernel

theorem step138039 : Forces 17 181 17 [1,3,0,14,0,12,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161976⟩, True.intro⟩, step161977⟩, True.intro⟩, True.intro⟩, step161978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138040 : Forces 17 181 17 [1,3,0,14,0,12,8,0,15,9,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step109385 : Forces 17 181 16 [1,3,0,14,0,12,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138036⟩, True.intro⟩, step138037⟩, True.intro⟩, True.intro⟩, step138038⟩, True.intro⟩, True.intro⟩, step138039⟩, True.intro⟩, step138040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138041 : Forces 17 181 17 [1,3,0,14,0,12,8,0,0,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step138042 : Forces 17 181 17 [1,3,16,14,0,12,8,0,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step138043 : Forces 17 181 17 [1,3,0,14,16,12,8,0,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step138044 : Forces 17 181 17 [1,3,0,14,0,12,8,16,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138045 : Forces 17 181 17 [1,3,0,14,0,12,8,0,16,9,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138046 : Forces 17 181 17 [1,3,0,14,0,12,8,0,0,9,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109386 : Forces 17 181 16 [1,3,0,14,0,12,8,0,0,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138042⟩, True.intro⟩, step138043⟩, True.intro⟩, True.intro⟩, step138044⟩, step138045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109387 : Forces 17 181 16 [1,3,0,14,0,12,8,0,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step88340 : Forces 17 181 15 [1,3,0,14,0,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109382⟩, True.intro⟩, step109383⟩, True.intro⟩, True.intro⟩, step109384⟩, step109385⟩, True.intro⟩, step109386⟩, True.intro⟩, step109387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109388 : Forces 17 181 16 [1,3,0,0,14,12,8,0,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step109389 : Forces 17 181 16 [1,3,15,0,14,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step109390 : Forces 17 181 16 [1,3,0,15,14,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x2141ac4282d46592d0714830941442083c718838c2),(257,p 0x2141ac4272d46592d0714830941442083c718838c2),(256,p 0x10a0d61b316a32a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138047 : Forces 17 181 17 [1,3,0,0,14,12,8,15,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138048 : Forces 17 181 17 [1,3,16,0,14,12,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138049 : Forces 17 181 17 [1,3,0,16,14,12,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step161980 : Forces 17 181 18 [1,3,0,0,14,12,8,15,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step161981 : Forces 17 181 18 [1,3,17,0,14,12,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161982 : Forces 17 181 18 [1,3,0,17,14,12,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step161983 : Forces 17 181 18 [1,3,0,0,14,12,8,15,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step161984 : Forces 17 181 18 [1,3,0,0,14,12,8,15,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138050 : Forces 17 181 17 [1,3,0,0,14,12,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161981⟩, step161982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161983⟩, True.intro⟩, step161984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138051 : Forces 17 181 17 [1,3,0,0,14,12,8,15,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step138052 : Forces 17 181 17 [1,3,0,0,14,12,8,15,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step109391 : Forces 17 181 16 [1,3,0,0,14,12,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138048⟩, step138049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138050⟩, True.intro⟩, step138051⟩, True.intro⟩, step138052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138053 : Forces 17 181 17 [1,3,0,0,14,12,8,0,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step138054 : Forces 17 181 17 [1,3,16,0,14,12,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138055 : Forces 17 181 17 [1,3,0,16,14,12,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x10a0d621416a1ab4992d0714830a41442083c718838c2),(492,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(328,p 0x16b58842018c6),(327,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step138056 : Forces 17 181 17 [1,3,0,0,14,12,8,16,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step138057 : Forces 17 181 17 [1,3,0,0,14,12,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step138058 : Forces 17 181 17 [1,3,0,0,14,12,8,0,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step109392 : Forces 17 181 16 [1,3,0,0,14,12,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138054⟩, step138055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138056⟩, True.intro⟩, True.intro⟩, step138057⟩, True.intro⟩, step138058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109393 : Forces 17 181 16 [1,3,0,0,14,12,8,0,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step109394 : Forces 17 181 16 [1,3,0,0,14,12,8,0,0,9,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88341 : Forces 17 181 15 [1,3,0,0,14,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109389⟩, step109390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109391⟩, step109392⟩, True.intro⟩, step109393⟩, True.intro⟩, step109394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109395 : Forces 17 181 16 [1,3,0,0,0,12,8,14,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step109396 : Forces 17 181 16 [1,3,15,0,0,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step138059 : Forces 17 181 17 [1,3,0,15,0,12,8,14,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step138060 : Forces 17 181 17 [1,3,16,15,0,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step161985 : Forces 17 181 18 [1,3,0,15,16,12,8,14,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step161986 : Forces 17 181 18 [1,3,17,15,16,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161987 : Forces 17 181 18 [1,3,0,15,16,12,8,14,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step161988 : Forces 17 181 18 [1,3,0,15,16,12,8,14,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step161989 : Forces 17 181 18 [1,3,0,15,16,12,8,14,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138061 : Forces 17 181 17 [1,3,0,15,16,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161987⟩, True.intro⟩, step161988⟩, True.intro⟩, step161989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161990 : Forces 17 181 18 [1,3,0,15,0,12,8,14,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step161991 : Forces 17 181 18 [1,3,17,15,0,12,8,14,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step161992 : Forces 17 181 18 [1,3,0,15,17,12,8,14,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step173821 : Forces 17 181 19 [1,3,0,15,0,12,8,14,16,9,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173822 : Forces 17 181 19 [1,3,18,15,0,12,8,14,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step173823 : Forces 17 181 19 [1,3,0,15,18,12,8,14,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step173824 : Forces 17 181 19 [1,3,0,15,0,12,8,14,16,9,17,10,18,6,5,2] [] Required := by
  refine collision 7 10 11 15 39 ?_
  decide +kernel

theorem step161993 : Forces 17 181 18 [1,3,0,15,0,12,8,14,16,9,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173822⟩, True.intro⟩, step173823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161994 : Forces 17 181 18 [1,3,0,15,0,12,8,14,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138062 : Forces 17 181 17 [1,3,0,15,0,12,8,14,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161991⟩, True.intro⟩, step161992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161993⟩, True.intro⟩, step161994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161995 : Forces 17 181 18 [1,3,0,15,0,12,8,14,0,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161996 : Forces 17 181 18 [1,3,17,15,0,12,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173825 : Forces 17 181 19 [1,3,0,15,17,12,8,14,0,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173826 : Forces 17 181 19 [1,3,18,15,17,12,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step173827 : Forces 17 181 19 [1,3,0,15,17,12,8,14,18,9,16,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 32 ?_
  decide +kernel

theorem step173828 : Forces 17 181 19 [1,3,0,15,17,12,8,14,0,9,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step161997 : Forces 17 181 18 [1,3,0,15,17,12,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161998 : Forces 17 181 18 [1,3,0,15,0,12,8,14,17,9,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161999 : Forces 17 181 18 [1,3,0,15,0,12,8,14,0,9,16,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step138063 : Forces 17 181 17 [1,3,0,15,0,12,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161996⟩, True.intro⟩, step161997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138064 : Forces 17 181 17 [1,3,0,15,0,12,8,14,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109397 : Forces 17 181 16 [1,3,0,15,0,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138060⟩, True.intro⟩, step138061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138062⟩, True.intro⟩, step138063⟩, True.intro⟩, step138064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138065 : Forces 17 181 17 [1,3,0,0,15,12,8,14,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138066 : Forces 17 181 17 [1,3,16,0,15,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162000 : Forces 17 181 18 [1,3,0,16,15,12,8,14,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162001 : Forces 17 181 18 [1,3,17,16,15,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162002 : Forces 17 181 18 [1,3,0,16,15,12,8,14,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step162003 : Forces 17 181 18 [1,3,0,16,15,12,8,14,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step162004 : Forces 17 181 18 [1,3,0,16,15,12,8,14,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step138067 : Forces 17 181 17 [1,3,0,16,15,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162002⟩, True.intro⟩, step162003⟩, True.intro⟩, step162004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162005 : Forces 17 181 18 [1,3,0,0,15,12,8,14,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step162006 : Forces 17 181 18 [1,3,17,0,15,12,8,14,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162007 : Forces 17 181 18 [1,3,0,17,15,12,8,14,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step162008 : Forces 17 181 18 [1,3,0,0,15,12,8,14,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step162009 : Forces 17 181 18 [1,3,0,0,15,12,8,14,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138068 : Forces 17 181 17 [1,3,0,0,15,12,8,14,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162006⟩, step162007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162008⟩, True.intro⟩, step162009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138069 : Forces 17 181 17 [1,3,0,0,15,12,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step138070 : Forces 17 181 17 [1,3,0,0,15,12,8,14,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109398 : Forces 17 181 16 [1,3,0,0,15,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138066⟩, step138067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138068⟩, True.intro⟩, step138069⟩, True.intro⟩, step138070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138071 : Forces 17 181 17 [1,3,0,0,0,12,8,14,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step138072 : Forces 17 181 17 [1,3,16,0,0,12,8,14,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step138073 : Forces 17 181 17 [1,3,0,16,0,12,8,14,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835874c5a862d22d682239482c518828c2),(588,p 0x213dac3262d42d691e314824418820c2),(1177,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step162010 : Forces 17 181 18 [1,3,0,0,16,12,8,14,15,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step162011 : Forces 17 181 18 [1,3,17,0,16,12,8,14,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162012 : Forces 17 181 18 [1,3,0,17,16,12,8,14,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0e98b50c5a45ad02c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step162013 : Forces 17 181 18 [1,3,0,0,16,12,8,14,15,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step162014 : Forces 17 181 18 [1,3,0,0,16,12,8,14,15,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138074 : Forces 17 181 17 [1,3,0,0,16,12,8,14,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162011⟩, step162012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162013⟩, True.intro⟩, step162014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138075 : Forces 17 181 17 [1,3,0,0,0,12,8,14,15,9,16,10,0,6,5,2] [] Required := by
  refine priced 10000 [(452,p 0x2141ac20d5906a873525513c718838c2),(113,p 0x8506b06b563cd24418820c2),(847,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step138076 : Forces 17 181 17 [1,3,0,0,0,12,8,14,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step109399 : Forces 17 181 16 [1,3,0,0,0,12,8,14,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138072⟩, step138073⟩, step138074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138075⟩, True.intro⟩, step138076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109400 : Forces 17 181 16 [1,3,0,0,0,12,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step109401 : Forces 17 181 16 [1,3,0,0,0,12,8,14,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step88342 : Forces 17 181 15 [1,3,0,0,0,12,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109396⟩, step109397⟩, step109398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109399⟩, True.intro⟩, step109400⟩, True.intro⟩, step109401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109402 : Forces 17 181 16 [1,3,0,0,0,12,8,0,14,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step109403 : Forces 17 181 16 [1,3,15,0,0,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step138077 : Forces 17 181 17 [1,3,0,15,0,12,8,0,14,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step138078 : Forces 17 181 17 [1,3,16,15,0,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162015 : Forces 17 181 18 [1,3,0,15,16,12,8,0,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step162016 : Forces 17 181 18 [1,3,17,15,16,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162017 : Forces 17 181 18 [1,3,0,15,16,12,8,17,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step162018 : Forces 17 181 18 [1,3,0,15,16,12,8,0,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step162019 : Forces 17 181 18 [1,3,0,15,16,12,8,0,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138079 : Forces 17 181 17 [1,3,0,15,16,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162017⟩, True.intro⟩, True.intro⟩, step162018⟩, True.intro⟩, step162019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162020 : Forces 17 181 18 [1,3,0,15,0,12,8,16,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step162021 : Forces 17 181 18 [1,3,17,15,0,12,8,16,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step162022 : Forces 17 181 18 [1,3,0,15,17,12,8,16,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step162023 : Forces 17 181 18 [1,3,0,15,0,12,8,16,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step162024 : Forces 17 181 18 [1,3,0,15,0,12,8,16,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138080 : Forces 17 181 17 [1,3,0,15,0,12,8,16,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162021⟩, True.intro⟩, step162022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162023⟩, True.intro⟩, step162024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162025 : Forces 17 181 18 [1,3,0,15,0,12,8,0,14,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162026 : Forces 17 181 18 [1,3,17,15,0,12,8,0,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173829 : Forces 17 181 19 [1,3,0,15,17,12,8,0,14,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173830 : Forces 17 181 19 [1,3,18,15,17,12,8,0,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step173831 : Forces 17 181 19 [1,3,0,15,17,12,8,18,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173832 : Forces 17 181 19 [1,3,0,15,17,12,8,0,14,9,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162027 : Forces 17 181 18 [1,3,0,15,17,12,8,0,14,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162028 : Forces 17 181 18 [1,3,0,15,0,12,8,17,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step162029 : Forces 17 181 18 [1,3,0,15,0,12,8,0,14,9,16,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step138081 : Forces 17 181 17 [1,3,0,15,0,12,8,0,14,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162026⟩, True.intro⟩, step162027⟩, True.intro⟩, True.intro⟩, step162028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138082 : Forces 17 181 17 [1,3,0,15,0,12,8,0,14,9,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step109404 : Forces 17 181 16 [1,3,0,15,0,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138078⟩, True.intro⟩, step138079⟩, True.intro⟩, True.intro⟩, step138080⟩, True.intro⟩, True.intro⟩, step138081⟩, True.intro⟩, step138082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138083 : Forces 17 181 17 [1,3,0,0,15,12,8,0,14,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step138084 : Forces 17 181 17 [1,3,16,0,15,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step162030 : Forces 17 181 18 [1,3,0,16,15,12,8,0,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step162031 : Forces 17 181 18 [1,3,17,16,15,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162032 : Forces 17 181 18 [1,3,0,16,15,12,8,17,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step162033 : Forces 17 181 18 [1,3,0,16,15,12,8,0,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step162034 : Forces 17 181 18 [1,3,0,16,15,12,8,0,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step138085 : Forces 17 181 17 [1,3,0,16,15,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162032⟩, True.intro⟩, True.intro⟩, step162033⟩, True.intro⟩, step162034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162035 : Forces 17 181 18 [1,3,0,0,15,12,8,16,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step162036 : Forces 17 181 18 [1,3,17,0,15,12,8,16,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step162037 : Forces 17 181 18 [1,3,0,17,15,12,8,16,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step162038 : Forces 17 181 18 [1,3,0,0,15,12,8,16,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step162039 : Forces 17 181 18 [1,3,0,0,15,12,8,16,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138086 : Forces 17 181 17 [1,3,0,0,15,12,8,16,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162036⟩, step162037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162038⟩, True.intro⟩, step162039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138087 : Forces 17 181 17 [1,3,0,0,15,12,8,0,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step138088 : Forces 17 181 17 [1,3,0,0,15,12,8,0,14,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109405 : Forces 17 181 16 [1,3,0,0,15,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step138083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138084⟩, step138085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138086⟩, True.intro⟩, True.intro⟩, step138087⟩, True.intro⟩, step138088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109406 : Forces 17 181 16 [1,3,0,0,0,12,8,15,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step109407 : Forces 17 181 16 [1,3,0,0,0,12,8,0,14,9,15,10,0,6,5,2] [] Required := by
  refine priced 9999 [(430,p 0x2141ac20d5906a8735264c41c5a0c5513c718838c2),(215,p 0x427b5854941c420c3cd24418820c2),(215,p 0x35ad22420e2c91c318818c2),(538,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step109408 : Forces 17 181 16 [1,3,0,0,0,12,8,0,14,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step88343 : Forces 17 181 15 [1,3,0,0,0,12,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109403⟩, step109404⟩, step109405⟩, True.intro⟩, True.intro⟩, step109406⟩, True.intro⟩, True.intro⟩, step109407⟩, True.intro⟩, step109408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88344 : Forces 17 181 15 [1,3,0,0,0,12,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 5002 [(230,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(115,p 0x109ed61754941c420c3cd24418820c2),(115,p 0xd6b4aa2420e2c91c318818c2),(172,p 0x35ad2642102c91c318818c2)] ?_
  decide +kernel

theorem step88345 : Forces 17 181 15 [1,3,0,0,0,12,8,0,0,9,0,10,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71421 : Forces 17 181 14 [1,3,0,0,0,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step88338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88339⟩, step88340⟩, step88341⟩, True.intro⟩, True.intro⟩, step88342⟩, step88343⟩, True.intro⟩, step88344⟩, True.intro⟩, step88345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52734 : Forces 17 181 13 [1,3,0,0,0,12,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71421
  decide +kernel

end Pure17L181
