import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28244 : Forces 17 181 12 [1,3,0,10,0,0,0,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32caeaa6394834618830c2),(4,p 0x10a0d621356a32baeaa2394834618830c2),(12,p 0x10a0d61d356a32baa9a2394834518828c2),(8,p 0x109ad619316a2eaa689e294824418820c2),(4,p 0x6b5a64b5a8aa289e314a1c318818c2),(2,p 0x1ad68b5ac9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step28245 : Forces 17 181 12 [1,3,11,10,0,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step28246 : Forces 17 181 12 [1,3,0,10,11,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab5195d54c8314398834518828c2),(1,p 0x5ad64d13c631818c6)] ?_
  decide +kernel

theorem step51457 : Forces 17 181 13 [1,3,0,10,0,11,0,0,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step51458 : Forces 17 181 13 [1,3,12,10,0,11,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step51459 : Forces 17 181 13 [1,3,0,10,12,11,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x42835884d5a8cb2b94730939439c834618830c2),(653,p 0x42835874d5a8caea92730839439c834518828c2),(144,p 0x192d6a2a9a239cc24418820c2)] ?_
  decide +kernel

theorem step70854 : Forces 17 181 14 [1,3,0,10,0,11,12,0,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70855 : Forces 17 181 14 [1,3,13,10,0,11,12,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70856 : Forces 17 181 14 [1,3,0,10,13,11,12,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step106577 : Forces 17 181 16 [1,3,0,10,0,11,12,13,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106578 : Forces 17 181 16 [1,3,15,10,0,11,12,13,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step106579 : Forces 17 181 16 [1,3,0,10,15,11,12,13,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step106580 : Forces 17 181 16 [1,3,0,10,0,11,12,13,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step106581 : Forces 17 181 16 [1,3,0,10,0,11,12,13,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step106582 : Forces 17 181 16 [1,3,0,10,0,11,12,13,0,8,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86444 : Forces 17 181 15 [1,3,0,10,0,11,12,13,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106578⟩, True.intro⟩, step106579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106580⟩, True.intro⟩, step106581⟩, True.intro⟩, step106582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70857 : Forces 17 181 14 [1,3,0,10,0,11,12,13,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86444
  decide +kernel

theorem step70858 : Forces 17 181 14 [1,3,0,10,0,11,12,0,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 5001 [(17,p 0x2141ac4282d4356932620e2d062641483c718838c2),(117,p 0x2141ac4272d43169325a0e290622394834618830c2),(336,p 0x2141ac3662d431692e520e25061e39482c518828c2),(50,p 0xd6b4c98b51321071a294824418820c2),(17,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step70859 : Forces 17 181 14 [1,3,0,10,0,11,12,0,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10007 [(489,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(35,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(122,p 0x10a0d60d6acbaa4a0e21061e314824418820c2),(471,p 0x2642101c318818c2)] ?_
  decide +kernel

theorem step70860 : Forces 17 181 14 [1,3,0,10,0,11,12,0,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51460 : Forces 17 181 13 [1,3,0,10,0,11,12,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70855⟩, True.intro⟩, step70856⟩, True.intro⟩, True.intro⟩, step70857⟩, step70858⟩, True.intro⟩, step70859⟩, True.intro⟩, step70860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70861 : Forces 17 181 14 [1,3,0,10,0,11,0,12,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step70862 : Forces 17 181 14 [1,3,13,10,0,11,0,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70863 : Forces 17 181 14 [1,3,0,10,13,11,0,12,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10006 [(43,p 0x2141ac426ad464c4a0b94730939441c83c718838c2),(212,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(213,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(43,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(255,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(43,p 0x2141ac3662d464b4a0a92730839439c834518828c2),(85,p 0xe9ad619316a2a52504c839839ca2c518828c2)] ?_
  decide +kernel

theorem step106583 : Forces 17 181 16 [1,3,0,10,0,11,13,12,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106584 : Forces 17 181 16 [1,3,15,10,0,11,13,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step106585 : Forces 17 181 16 [1,3,0,10,15,11,13,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step106586 : Forces 17 181 16 [1,3,0,10,0,11,13,12,15,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(64,p 0x42835874d5a862d2316822414834618830c2),(637,p 0x42835874d5a862d2316822394834518828c2),(191,p 0x4283586cc5a862d22d681e31482c518828c2),(191,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step106587 : Forces 17 181 16 [1,3,0,10,0,11,13,12,0,8,15,6,0,9,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(476,p 0x4a521c318818c2),(239,p 0x4a52)] ?_
  decide +kernel

theorem step106588 : Forces 17 181 16 [1,3,0,10,0,11,13,12,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step86445 : Forces 17 181 15 [1,3,0,10,0,11,13,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106584⟩, True.intro⟩, step106585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106586⟩, True.intro⟩, step106587⟩, True.intro⟩, step106588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70864 : Forces 17 181 14 [1,3,0,10,0,11,13,12,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86445
  decide +kernel

theorem step70865 : Forces 17 181 14 [1,3,0,10,0,11,0,12,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step70866 : Forces 17 181 14 [1,3,0,10,0,11,0,12,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(139,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(185,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(139,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(185,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(232,p 0x74d6b0a92941120e61a294824418820c2),(139,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step70867 : Forces 17 181 14 [1,3,0,10,0,11,0,12,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step51461 : Forces 17 181 13 [1,3,0,10,0,11,0,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70862⟩, True.intro⟩, step70863⟩, True.intro⟩, step70864⟩, True.intro⟩, step70865⟩, True.intro⟩, step70866⟩, True.intro⟩, step70867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51462 : Forces 17 181 13 [1,3,0,10,0,11,0,0,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(119,p 0x42835884e5a86ad265728e626394834618830c2),(40,p 0x42835884e5a86ad265728e622394834618830c2),(119,p 0x42835884d5a862d265728e622394834618830c2),(674,p 0x4283586cc5a862d25d524e61e39482c518828c2),(199,p 0x18b5913c7398294a1c318818c2)] ?_
  decide +kernel

theorem step51463 : Forces 17 181 13 [1,3,0,10,0,11,0,0,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 5002 [(39,p 0x42835841ab20d51d65930e62641483c718838c2),(124,p 0x42835841ab20d51b65928e62241483c618830c2),(20,p 0x42835841ab1cd51965728e62241483c618830c2),(124,p 0x42835841ab1cd51965728e622394834618830c2),(176,p 0x1ad6954d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step51464 : Forces 17 181 13 [1,3,0,10,0,11,0,0,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step28247 : Forces 17 181 12 [1,3,0,10,0,11,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51458⟩, True.intro⟩, step51459⟩, True.intro⟩, step51460⟩, step51461⟩, step51462⟩, True.intro⟩, step51463⟩, True.intro⟩, step51464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51465 : Forces 17 181 13 [1,3,0,10,0,0,11,0,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step51466 : Forces 17 181 13 [1,3,12,10,0,0,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step51467 : Forces 17 181 13 [1,3,0,10,12,0,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(115,p 0x42835884e5a8cb2620e54931441883c718838c2),(72,p 0x42835874d5a8cb25a0e4c8314398834518828c2),(632,p 0x42835874d5a8cae520e4c8314398834518828c2),(72,p 0x4283586cc5a8cae520e4c8314398834518828c2),(86,p 0xc98b5154c841c398c24418820c2)] ?_
  decide +kernel

theorem step70868 : Forces 17 181 14 [1,3,0,10,0,12,11,0,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70869 : Forces 17 181 14 [1,3,13,10,0,12,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70870 : Forces 17 181 14 [1,3,0,10,13,12,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step106589 : Forces 17 181 16 [1,3,0,10,0,12,11,13,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106590 : Forces 17 181 16 [1,3,15,10,0,12,11,13,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cd619316a2a525025271e3148),(1,p 0x74d6b0c98b51525281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step106591 : Forces 17 181 16 [1,3,0,10,15,12,11,13,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106592 : Forces 17 181 16 [1,3,0,10,0,12,11,13,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step106593 : Forces 17 181 16 [1,3,0,10,0,12,11,13,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step106594 : Forces 17 181 16 [1,3,0,10,0,12,11,13,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step86446 : Forces 17 181 15 [1,3,0,10,0,12,11,13,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106590⟩, True.intro⟩, step106591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106592⟩, True.intro⟩, step106593⟩, True.intro⟩, step106594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70871 : Forces 17 181 14 [1,3,0,10,0,12,11,13,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86446
  decide +kernel

theorem step70872 : Forces 17 181 14 [1,3,0,10,0,12,11,0,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 5001 [(17,p 0x2141ac4282d4356932620e2d062641483c718838c2),(117,p 0x2141ac4272d43169325a0e290622394834618830c2),(336,p 0x2141ac3662d431692e520e25061e39482c518828c2),(50,p 0xd6b4c98b51321071a294824418820c2),(17,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step70873 : Forces 17 181 14 [1,3,0,10,0,12,11,0,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10007 [(489,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(35,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(122,p 0x10a0d60d6acbaa4a0e21061e314824418820c2),(471,p 0x2642101c318818c2)] ?_
  decide +kernel

theorem step70874 : Forces 17 181 14 [1,3,0,10,0,12,11,0,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51468 : Forces 17 181 13 [1,3,0,10,0,12,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70869⟩, True.intro⟩, step70870⟩, True.intro⟩, True.intro⟩, step70871⟩, step70872⟩, True.intro⟩, step70873⟩, True.intro⟩, step70874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70875 : Forces 17 181 14 [1,3,0,10,0,0,11,12,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step70876 : Forces 17 181 14 [1,3,13,10,0,0,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70877 : Forces 17 181 14 [1,3,0,10,13,0,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step106595 : Forces 17 181 16 [1,3,0,10,0,13,11,12,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106596 : Forces 17 181 16 [1,3,15,10,0,13,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cd619316a2a525025271e3148),(1,p 0x74d6b0c98b51525281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step106597 : Forces 17 181 16 [1,3,0,10,15,13,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106598 : Forces 17 181 16 [1,3,0,10,0,13,11,12,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step106599 : Forces 17 181 16 [1,3,0,10,0,13,11,12,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step106600 : Forces 17 181 16 [1,3,0,10,0,13,11,12,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step86447 : Forces 17 181 15 [1,3,0,10,0,13,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106596⟩, True.intro⟩, step106597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106598⟩, True.intro⟩, step106599⟩, True.intro⟩, step106600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70878 : Forces 17 181 14 [1,3,0,10,0,13,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86447
  decide +kernel

theorem step70879 : Forces 17 181 14 [1,3,0,10,0,0,11,12,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(320,p 0x2141ac3a6ad4316918b40b59caa239482c518828c2),(228,p 0x10a0d61b316a18b48b5a0aa239482c518828c2),(320,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(274,p 0x84d6b0c98b50b5a489e294824418820c2),(45,p 0x6cd6b0c98b50b5a489a294824418820c2),(46,p 0x366b5864c5a8796294824418820c2)] ?_
  decide +kernel

theorem step70880 : Forces 17 181 14 [1,3,0,10,0,0,11,12,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step70881 : Forces 17 181 14 [1,3,0,10,0,0,11,12,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step51469 : Forces 17 181 13 [1,3,0,10,0,0,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70876⟩, True.intro⟩, step70877⟩, step70878⟩, True.intro⟩, True.intro⟩, step70879⟩, True.intro⟩, step70880⟩, True.intro⟩, step70881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51470 : Forces 17 181 13 [1,3,0,10,0,0,11,0,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(145,p 0x4283588505a86ad264c41cba641483c718838c2),(725,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(144,p 0x4273586cc5a862d254a41c89e31482c418820c2),(290,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step51471 : Forces 17 181 13 [1,3,0,10,0,0,11,0,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(214,p 0x42835841ab20d51b64c41cba641483c718838c2),(214,p 0x42835841ab20d51b64c41caa2394834618830c2),(214,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(321,p 0x1ad6954c841c79a294824418820c2),(53,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step51472 : Forces 17 181 13 [1,3,0,10,0,0,11,0,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step28248 : Forces 17 181 12 [1,3,0,10,0,0,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51466⟩, True.intro⟩, step51467⟩, step51468⟩, True.intro⟩, step51469⟩, step51470⟩, True.intro⟩, step51471⟩, True.intro⟩, step51472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51473 : Forces 17 181 13 [1,3,0,10,0,0,0,11,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step51474 : Forces 17 181 13 [1,3,12,10,0,0,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step51475 : Forces 17 181 13 [1,3,0,10,12,0,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c9894174c8314398834618830c2),(454,p 0x42835874d5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step70882 : Forces 17 181 14 [1,3,0,10,0,12,0,11,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step70883 : Forces 17 181 14 [1,3,13,10,0,12,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70884 : Forces 17 181 14 [1,3,0,10,13,12,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10006 [(43,p 0x2141ac426ad464c4a0b94730939441c83c718838c2),(212,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(213,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(43,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(255,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(43,p 0x2141ac3662d464b4a0a92730839439c834518828c2),(85,p 0xe9ad619316a2a52504c839839ca2c518828c2)] ?_
  decide +kernel

theorem step106601 : Forces 17 181 16 [1,3,0,10,0,12,13,11,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106602 : Forces 17 181 16 [1,3,15,10,0,12,13,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step106603 : Forces 17 181 16 [1,3,0,10,15,12,13,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step106604 : Forces 17 181 16 [1,3,0,10,0,12,13,11,15,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(64,p 0x42835874d5a862d2316822414834618830c2),(637,p 0x42835874d5a862d2316822394834518828c2),(191,p 0x4283586cc5a862d22d681e31482c518828c2),(191,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step106605 : Forces 17 181 16 [1,3,0,10,0,12,13,11,0,8,15,6,0,9,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(476,p 0x4a521c318818c2),(239,p 0x4a52)] ?_
  decide +kernel

theorem step106606 : Forces 17 181 16 [1,3,0,10,0,12,13,11,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step86448 : Forces 17 181 15 [1,3,0,10,0,12,13,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106602⟩, True.intro⟩, step106603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106604⟩, True.intro⟩, step106605⟩, True.intro⟩, step106606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70885 : Forces 17 181 14 [1,3,0,10,0,12,13,11,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86448
  decide +kernel

theorem step70886 : Forces 17 181 14 [1,3,0,10,0,12,0,11,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step70887 : Forces 17 181 14 [1,3,0,10,0,12,0,11,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(139,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(185,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(139,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(185,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(232,p 0x74d6b0a92941120e61a294824418820c2),(139,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step70888 : Forces 17 181 14 [1,3,0,10,0,12,0,11,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step51476 : Forces 17 181 13 [1,3,0,10,0,12,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70883⟩, True.intro⟩, step70884⟩, True.intro⟩, step70885⟩, True.intro⟩, step70886⟩, True.intro⟩, step70887⟩, True.intro⟩, step70888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70889 : Forces 17 181 14 [1,3,0,10,0,0,12,11,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step70890 : Forces 17 181 14 [1,3,13,10,0,0,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70891 : Forces 17 181 14 [1,3,0,10,13,0,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step106607 : Forces 17 181 16 [1,3,0,10,0,13,12,11,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106608 : Forces 17 181 16 [1,3,15,10,0,13,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step106609 : Forces 17 181 16 [1,3,0,10,15,13,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step106610 : Forces 17 181 16 [1,3,0,10,0,13,12,11,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step106611 : Forces 17 181 16 [1,3,0,10,0,13,12,11,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step106612 : Forces 17 181 16 [1,3,0,10,0,13,12,11,0,8,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86449 : Forces 17 181 15 [1,3,0,10,0,13,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106608⟩, True.intro⟩, step106609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106610⟩, True.intro⟩, step106611⟩, True.intro⟩, step106612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70892 : Forces 17 181 14 [1,3,0,10,0,13,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86449
  decide +kernel

theorem step70893 : Forces 17 181 14 [1,3,0,10,0,0,12,11,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(320,p 0x2141ac3a6ad4316918b40b59caa239482c518828c2),(228,p 0x10a0d61b316a18b48b5a0aa239482c518828c2),(320,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(274,p 0x84d6b0c98b50b5a489e294824418820c2),(45,p 0x6cd6b0c98b50b5a489a294824418820c2),(46,p 0x366b5864c5a8796294824418820c2)] ?_
  decide +kernel

theorem step70894 : Forces 17 181 14 [1,3,0,10,0,0,12,11,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step70895 : Forces 17 181 14 [1,3,0,10,0,0,12,11,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step51477 : Forces 17 181 13 [1,3,0,10,0,0,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70890⟩, True.intro⟩, step70891⟩, step70892⟩, True.intro⟩, True.intro⟩, step70893⟩, True.intro⟩, step70894⟩, True.intro⟩, step70895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51478 : Forces 17 181 13 [1,3,0,10,0,0,0,11,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(158,p 0x42835884d5a862d231682eaa6394834618830c2),(114,p 0x42835874d5a862d231682aaa2394834618830c2),(58,p 0x42835874d5a862d231682aaa2394834518828c2),(100,p 0x4283586cc5a862d231682aaa2394834518828c2),(401,p 0x4283586cc5a862d231682aa9e31482c518828c2),(14,p 0x4283586cc5a862d231682a99e31482c518828c2),(144,p 0x4283586cc5a862d22d682a99e31482c518828c2),(14,p 0x4283586cc5a862d22d682a89a31482c518828c2)] ?_
  decide +kernel

theorem step51479 : Forces 17 181 13 [1,3,0,10,0,0,0,11,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10002 [(132,p 0x42835841ab20d51b312832aa641483c718838c2),(56,p 0x42835841ab20d51b312832aa6414834618830c2),(207,p 0x42835841ab20d51b312832aa2414834618830c2),(132,p 0x42835841ab20d519312832aa2414834618830c2),(57,p 0x42835841ab1ad51931282eaa2394834618830c2),(433,p 0x1ad69525282279a294824418820c2)] ?_
  decide +kernel

theorem step51480 : Forces 17 181 13 [1,3,0,10,0,0,0,11,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step28249 : Forces 17 181 12 [1,3,0,10,0,0,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51474⟩, True.intro⟩, step51475⟩, step51476⟩, step51477⟩, True.intro⟩, step51478⟩, True.intro⟩, step51479⟩, True.intro⟩, step51480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28250 : Forces 17 181 12 [1,3,0,10,0,0,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(101,p 0x8506b109cb50d5a4caeaa6394834618830c2),(34,p 0x8506b109cb50d5a4caeaa2394834618830c2),(101,p 0x8506b109ab50c5a4caeaa2394834618830c2),(740,p 0x8506b0d98b50c5a4baa99e39482c518828c2),(169,p 0x192d6a2279e294a1c318818c2),(67,p 0x1e318c)] ?_
  decide +kernel

theorem step28251 : Forces 17 181 12 [1,3,0,10,0,0,0,0,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x8506b0835641aa32cb2aa241483c618830c2),(1,p 0x9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step28252 : Forces 17 181 12 [1,3,0,10,0,0,0,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32caeaa6394834618830c2),(4,p 0x21356a32baeaa2394834618830c2),(12,p 0x1d356a32baa9a2394834518828c2),(8,p 0x19316a2eaa689e294824418820c2),(4,p 0x64b5a8aa289e314a1c318818c2),(2,p 0xb5ac9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step11325 : Forces 17 181 11 [1,3,0,10,0,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step28244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28245⟩, True.intro⟩, step28246⟩, step28247⟩, step28248⟩, step28249⟩, step28250⟩, True.intro⟩, step28251⟩, True.intro⟩, step28252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28253 : Forces 17 181 12 [1,3,0,0,10,0,0,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32caea92628f34618830c2),(4,p 0x10a0d621356a32baea90628f34618830c2),(12,p 0x10a0d61d356a32baa990628f34518828c2),(8,p 0x109ad619316a2eaa688e628b24418820c2),(4,p 0x1ad6992d6a2a8a278c62891c318818c2),(2,p 0x1ad68b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step28254 : Forces 17 181 12 [1,3,11,0,10,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step28255 : Forces 17 181 12 [1,3,0,11,10,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab5195d54c8314398834518828c2),(1,p 0x5ad64d13c631818c6)] ?_
  decide +kernel

theorem step28256 : Forces 17 181 12 [1,3,0,0,10,11,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(149,p 0x8506b10a0b51b65928e61472913c718838c2),(398,p 0x8506b109cb51965528e612728f34618830c2),(50,p 0x8506b0e9ab51965528e612728f34618830c2),(149,p 0x8506b0d98b51955524e610728f34518828c2),(299,p 0x9a239ce1c318818c2)] ?_
  decide +kernel

theorem step28257 : Forces 17 181 12 [1,3,0,0,10,0,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(273,p 0x8506b10a0b51b64c41ca9462913c718838c2),(219,p 0x8506b0e9ab5195ca41c990628f2c518828c2),(218,p 0x8506b0d98b51954a41c990628d2c518828c2),(110,p 0x8506b0d98b51954a41c890628d2c518828c2),(218,p 0x16b59321080c63091c318818c2),(110,p 0x5ad64c8420318c1c318818c2)] ?_
  decide +kernel

theorem step51481 : Forces 17 181 13 [1,3,0,0,10,0,0,11,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step51482 : Forces 17 181 13 [1,3,12,0,10,0,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step51483 : Forces 17 181 13 [1,3,0,12,10,0,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c9894174c8314398834618830c2),(454,p 0x42835874d5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step51484 : Forces 17 181 13 [1,3,0,0,10,12,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(93,p 0x4283588505a8d98941928e61472913c718838c2),(370,p 0x42835884e5a8c98941528e612729134618830c2),(93,p 0x42835884e5a8c98941528e612728f34618830c2),(92,p 0x4283587cd5a8c98941528e612728f34618830c2),(93,p 0x4283586cc5a8c94941524e610728d2c518828c2),(370,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step51485 : Forces 17 181 13 [1,3,0,0,10,0,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(323,p 0x4283588505a8d98940c49ca9462913c718838c2),(143,p 0x4283586cc5a8c96940a49c990628d2c518828c2),(358,p 0x4283586cc5a8c94940a49c890628d2c518828c2),(215,p 0x16b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step51486 : Forces 17 181 13 [1,3,0,0,10,0,0,11,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(444,p 0x42835884d5a862d231682ea92628f34618830c2),(112,p 0x4283586cc5a862d231682aa90628d2c518828c2),(111,p 0x4283586cc5a862d22d682aa90628d2c518828c2),(111,p 0x4283586cc5a862d22d682a990628d2c518828c2),(111,p 0x2141ac3662d431692a88e628d2c518828c2),(222,p 0x1ad68b5ac78c63091c318818c2)] ?_
  decide +kernel

theorem step51487 : Forces 17 181 13 [1,3,0,0,10,0,0,11,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(155,p 0x42835841ab20d519312832a92629134618830c2),(78,p 0x42835841ab1cd519312832a92628f34618830c2),(387,p 0x42835841ab1cd519312832990628f34618830c2),(78,p 0x42835841ab1ad51931282e990628f34618830c2),(542,p 0x94a488c63091c318818c2)] ?_
  decide +kernel

theorem step51488 : Forces 17 181 13 [1,3,0,0,10,0,0,11,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step28258 : Forces 17 181 12 [1,3,0,0,10,0,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51482⟩, step51483⟩, True.intro⟩, step51484⟩, step51485⟩, True.intro⟩, step51486⟩, True.intro⟩, step51487⟩, True.intro⟩, step51488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28259 : Forces 17 181 12 [1,3,0,0,10,0,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(200,p 0x8506b10a0b50e5a4cb2a9462913c718838c2),(8,p 0x8506b10a0b50d5a4cb2a9462913c718838c2),(116,p 0x8506b109cb50c5a4caaa92628f34618830c2),(33,p 0x8506b0d98b50c5a4baa990628f2c518828c2),(300,p 0x8506b0d98b50c5a4baa990628d2c518828c2),(33,p 0x8506b0d98b50c5a4aaa990628d2c518828c2),(150,p 0x8506b0d98b50c5a4aaa88e628d2c518828c2),(282,p 0xb5ac89e68c62891c318818c2)] ?_
  decide +kernel

theorem step28260 : Forces 17 181 12 [1,3,0,0,10,0,0,0,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b0835635aa32caea92628f34618830c2),(1,p 0x8506b0735635aa32baa990628f34518828c2),(1,p 0xd6b49a278c63091c318818c2)] ?_
  decide +kernel

theorem step28261 : Forces 17 181 12 [1,3,0,0,10,0,0,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32caea92628f34618830c2),(4,p 0x21356a32baea90628f34618830c2),(12,p 0x1d356a32baa990628f34518828c2),(8,p 0x19316a2eaa688e628b24418820c2),(4,p 0x192d6a2a8a278c62891c318818c2),(2,p 0xb5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step11326 : Forces 17 181 11 [1,3,0,0,10,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step28253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28254⟩, step28255⟩, True.intro⟩, step28256⟩, step28257⟩, step28258⟩, step28259⟩, True.intro⟩, step28260⟩, True.intro⟩, step28261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28262 : Forces 17 181 12 [1,3,0,0,0,10,0,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step28263 : Forces 17 181 12 [1,3,11,0,0,10,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

end Pure17L181
