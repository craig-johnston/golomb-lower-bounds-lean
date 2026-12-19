import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25232 : Forces 17 181 12 [1,3,0,10,0,9,0,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e626394834618830c2),(4,p 0x218506b109ab5195d728e622394834618830c2),(12,p 0x218506b0e9ab5195d524e622394834518828c2),(8,p 0x2184d6b0c98b51755320e61e294824418820c2),(4,p 0x2135ad325ad4551447398314a1c318818c2),(2,p 0x2135ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step25233 : Forces 17 181 12 [1,3,11,10,0,9,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step25234 : Forces 17 181 12 [1,3,0,10,11,9,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(161,p 0x10c2835884d5a8cb2b94730939439c834618830c2),(81,p 0x10c2835884d5a8caeb94730839439c834618830c2),(81,p 0x10c2835874d5a8caea92730839439c834618830c2),(483,p 0x10c2835874d5a8caea92730839439c834518828c2),(81,p 0x10c2735864c5a8caea92730839439c834518828c2),(161,p 0x109ad6992d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step46520 : Forces 17 181 13 [1,3,0,10,0,9,11,0,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e290626394834618830c2),(4,p 0x10c2835884d5a8cae5a0e290622394834618830c2),(12,p 0x10c2835874d5a8cae520e250622394834518828c2),(8,p 0x10c26b5864c5a8baa4a0e21061e294824418820c2),(4,p 0x84d6b4c96b51544841c314a1c318818c2),(2,p 0x84d6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46521 : Forces 17 181 13 [1,3,12,10,0,9,11,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step46522 : Forces 17 181 13 [1,3,0,10,12,9,11,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x86141ac4282d46d9310716830941442083c718838c2),(41,p 0x430a0d621396a32c96838a4184a0a34618830c2),(16,p 0x430a0d621396a32c96838a418420a34618830c2),(106,p 0x430a0d621396a32c94838a418420a34618830c2),(58,p 0x430a0d621356a32c94838a418420a34618830c2),(90,p 0x430a0d61f356a32c94838a418420a34618830c2),(16,p 0x430a0d61f356a32c94838a418420a34518828c2),(344,p 0x430a0d61b316a32a948389418420a2c518828c2),(24,p 0x218506b0d98b51954a41c4a0c2c418820c2),(115,p 0x10b66b5864b5a8aa6420e24318818c2),(24,p 0x109ad68c5acaa2420e24318818c2),(33,p 0x109ad68c5acaa2420e1c318818c2),(25,p 0x20e70c5ac9a2420e1c318818c2),(90,p 0x839c2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step46523 : Forces 17 181 13 [1,3,0,10,0,9,11,12,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(252,p 0x86141ac4272d464c4a05a4e292622414834618830c2),(62,p 0x86141ac3a6ad464b4a0524e292622394834618830c2),(189,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(32,p 0x86141ac3a6ad464b4a0524e252622394834518828c2),(62,p 0x86141ac366ad464b4a0524e252622394834518828c2),(189,p 0x86141ac366ad464b4a0524e25261e39482c518828c2),(283,p 0x2174d6b0c98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step46524 : Forces 17 181 13 [1,3,0,10,0,9,11,0,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(93,p 0x86141ac4282d4356932620e2d062641483c718838c2),(109,p 0x86141ac3a6ad43169325a0e29062239483c618830c2),(192,p 0x86141ac3a6ad431692e520e29061e394834618830c2),(156,p 0x86141ac3a6ad431692e520e29061e39482c518828c2),(300,p 0x86141ac366ad431692e520e29061e39482c518828c2),(130,p 0x42e9ad619316a16b49521071a294824418820c2)] ?_
  decide +kernel

theorem step46525 : Forces 17 181 13 [1,3,0,10,0,9,11,0,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step46526 : Forces 17 181 13 [1,3,0,10,0,9,11,0,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step67064 : Forces 17 181 14 [1,3,0,10,0,9,11,0,0,6,0,8,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67065 : Forces 17 181 14 [1,3,13,10,0,9,11,0,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step67066 : Forces 17 181 14 [1,3,0,10,13,9,11,0,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step67067 : Forces 17 181 14 [1,3,0,10,0,9,11,13,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 10000 [(248,p 0x2141ac4272d464c4a05a4e292622414834618830c2),(41,p 0x2141ac3a6ad464b4a0524e292622394834618830c2),(455,p 0x2141ac3a6ad464b4a0524e292622394834518828c2),(82,p 0x7cd6b0c98b51529281a294824418820c2),(248,p 0x74d6b0c98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step67068 : Forces 17 181 14 [1,3,0,10,0,9,11,0,13,6,0,8,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step67069 : Forces 17 181 14 [1,3,0,10,0,9,11,0,0,6,13,8,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step67070 : Forces 17 181 14 [1,3,0,10,0,9,11,0,0,6,0,8,13,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46527 : Forces 17 181 13 [1,3,0,10,0,9,11,0,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step67064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67065⟩, True.intro⟩, step67066⟩, True.intro⟩, True.intro⟩, step67067⟩, step67068⟩, True.intro⟩, step67069⟩, True.intro⟩, step67070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25235 : Forces 17 181 12 [1,3,0,10,0,9,11,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46521⟩, True.intro⟩, step46522⟩, True.intro⟩, True.intro⟩, step46523⟩, step46524⟩, True.intro⟩, step46525⟩, True.intro⟩, step46526⟩, step46527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25236 : Forces 17 181 12 [1,3,0,10,0,9,0,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(60,p 0x10c2835884f5a8c98941728e622414834618830c2),(238,p 0x10c2835884e5a8c98941728e622414834618830c2),(59,p 0x10c2835884e5a8c98941528e622414834618830c2),(357,p 0x10c283586cd5a8c96941528e622394834518828c2),(60,p 0x10c2835864c5a8a94941320e61a294824418820c2),(297,p 0x10ba6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step25237 : Forces 17 181 12 [1,3,0,10,0,9,0,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(67,p 0x10c283588505a882d26d930e62a41483c718838c2),(85,p 0x10c2835884e5a86ad265728e622394834618830c2),(298,p 0x10c283586cd5a862d25d528e61e394834618830c2),(410,p 0x10c283586cd5a862d25d528e61e39482c518828c2),(118,p 0x10b66b5864c5a85ad25511ce61a294824418820c2),(135,p 0xe73839ce)] ?_
  decide +kernel

theorem step25238 : Forces 17 181 12 [1,3,0,10,0,9,0,0,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 102 [(3,p 0x10c2835841ab20d51b6592ce62241483c718838c2),(2,p 0x10c2835841ab1ad5195d728e622394834618830c2),(3,p 0x10c2735835ab1ad5195d520e61e31482c518828c2),(1,p 0x426b5a553447398294a24418820c2)] ?_
  decide +kernel

theorem step25239 : Forces 17 181 12 [1,3,0,10,0,9,0,0,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 10001 [(20,p 0x10a0e6907310a0b51b65528e622394834618830c2),(118,p 0x10a0e690730e9ab5195d528e622394834518828c2),(710,p 0x10a0e690730e9ab5195d524e622394834518828c2),(53,p 0x10a0e690730d9ab5195d524e61a314824418820c2),(65,p 0x10a0e68f730d9ab5195d524e61a314824418820c2),(53,p 0x10a0e68f730d9ab5154d120e61a294824418820c2)] ?_
  decide +kernel

theorem step46528 : Forces 17 181 13 [1,3,0,10,0,9,0,0,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step46529 : Forces 17 181 13 [1,3,12,10,0,9,0,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step46530 : Forces 17 181 13 [1,3,0,10,12,9,0,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10004 [(180,p 0x42835884d5a8cb2b94730939439c834618830c2),(60,p 0x42835874d5a8caea92730839439c834618830c2),(585,p 0x42835874d5a8caea92730839439c834518828c2),(60,p 0x42735864c5a8caea92730839439c834518828c2),(15,p 0x1b35ac3262d45d544839839ca2c518828c2),(179,p 0x1ad6992d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step67071 : Forces 17 181 14 [1,3,0,10,0,9,12,0,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67072 : Forces 17 181 14 [1,3,13,10,0,9,12,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step67073 : Forces 17 181 14 [1,3,0,10,13,9,12,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step82770 : Forces 17 181 15 [1,3,0,10,0,9,12,13,0,6,0,8,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82771 : Forces 17 181 15 [1,3,14,10,0,9,12,13,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82772 : Forces 17 181 15 [1,3,0,10,14,9,12,13,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step82773 : Forces 17 181 15 [1,3,0,10,0,9,12,13,14,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82774 : Forces 17 181 15 [1,3,0,10,0,9,12,13,0,6,14,8,0,11,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(400,p 0x2139ac2e525025271e314824418820c2),(267,p 0xe9ad61525281a294824418820c2)] ?_
  decide +kernel

theorem step82775 : Forces 17 181 15 [1,3,0,10,0,9,12,13,0,6,0,8,14,11,5,2] [] Required := by
  refine collision 6 8 12 14 25 ?_
  decide +kernel

theorem step67074 : Forces 17 181 14 [1,3,0,10,0,9,12,13,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step82770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82771⟩, True.intro⟩, step82772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82773⟩, True.intro⟩, step82774⟩, True.intro⟩, step82775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67075 : Forces 17 181 14 [1,3,0,10,0,9,12,0,13,6,0,8,0,11,5,2] [] Required := by
  refine priced 10001 [(143,p 0x2141ac4282d4356932620e2d062641483c718838c2),(571,p 0x2141ac366ad431692e520e29061e394834518828c2),(143,p 0x2141ac366ad431692e520e25061e39482c518828c2),(143,p 0xe9ad619316a16b49521071a294824418820c2)] ?_
  decide +kernel

theorem step67076 : Forces 17 181 14 [1,3,0,10,0,9,12,0,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67077 : Forces 17 181 14 [1,3,0,10,0,9,12,0,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step46531 : Forces 17 181 13 [1,3,0,10,0,9,12,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67072⟩, True.intro⟩, step67073⟩, True.intro⟩, True.intro⟩, step67074⟩, step67075⟩, True.intro⟩, step67076⟩, True.intro⟩, step67077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46532 : Forces 17 181 13 [1,3,0,10,0,9,0,12,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1000002 [(28646,p 0x42835884e5a8c98941728e622414834618830c2),(33854,p 0x42835874d5a8c98941528e622394834618830c2),(31250,p 0x42735864c5a8b94941320e61a314824418820c2),(2604,p 0x42735864c5a8a94941120e61a314824418820c2),(7813,p 0x3a6b5864c5a8a92941120e61a294824418820c2)] ?_
  decide +kernel

theorem step46533 : Forces 17 181 13 [1,3,0,10,0,9,0,0,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step46534 : Forces 17 181 13 [1,3,0,10,0,9,0,0,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step46535 : Forces 17 181 13 [1,3,0,10,0,9,0,0,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step25240 : Forces 17 181 12 [1,3,0,10,0,9,0,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step46528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46529⟩, True.intro⟩, step46530⟩, True.intro⟩, step46531⟩, step46532⟩, step46533⟩, True.intro⟩, step46534⟩, True.intro⟩, step46535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10295 : Forces 17 181 11 [1,3,0,10,0,9,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25233⟩, True.intro⟩, step25234⟩, True.intro⟩, step25235⟩, step25236⟩, step25237⟩, True.intro⟩, step25238⟩, True.intro⟩, step25239⟩, step25240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10296 : Forces 17 181 11 [1,3,0,0,10,9,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(153,p 0x218506b10a0b51b65728e61472913c718838c2),(11,p 0x218506b10a0b51b65728e614729134618830c2),(98,p 0x218506b109cb51965728e612728f34618830c2),(99,p 0x218506b109cb51965528e612728f34618830c2),(98,p 0x218506b109ab51965528e612728f34618830c2),(262,p 0x218506b0e9ab5195d528e612728f34618830c2),(295,p 0x109ad68b5ac9a239ce1c318818c2)] ?_
  decide +kernel

theorem step25241 : Forces 17 181 12 [1,3,0,0,0,9,10,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41c520c4cf34618830c2),(4,p 0x218506b109ab5195cb41c520c44f34618830c2),(12,p 0x218506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x2184d6b0c98b51754941c420c3cb24418820c2),(4,p 0x426b5a64b5a8aa2420e3491c318818c2),(2,p 0x426b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step46536 : Forces 17 181 13 [1,3,11,0,0,9,10,0,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step46537 : Forces 17 181 13 [1,3,11,12,0,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step46538 : Forces 17 181 13 [1,3,11,0,12,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x86141ac4282d46d92d0714830a41488e41872083902),(175,p 0x86141ac366ad4657290714830841478c41852082902),(176,p 0x86141ac366ad45d5290712830841468a41852082902),(351,p 0x84d6b4b96b51544841c2108),(175,p 0x84d6b45ad65484202108)] ?_
  decide +kernel

theorem step67078 : Forces 17 181 14 [1,3,11,0,0,9,10,12,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step67079 : Forces 17 181 14 [1,3,11,13,0,9,10,12,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step67080 : Forces 17 181 14 [1,3,11,0,13,9,10,12,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step67081 : Forces 17 181 14 [1,3,11,0,0,9,10,12,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step67082 : Forces 17 181 14 [1,3,11,0,0,9,10,12,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step67083 : Forces 17 181 14 [1,3,11,0,0,9,10,12,0,6,0,8,13,0,5,2] [] Required := by
  refine priced 9995 [(223,p 0x42839a41cc4282d46cd4a0624e2d262a89041872083902),(56,p 0x42839a41cc366ad464b4a0524e29262268a41852082902),(336,p 0x42839a41cc366ad45ca4a0524e25262268a41852082902),(223,p 0x2141cd20e61b356a2e525029272268a41842082102),(223,p 0x84f734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step67084 : Forces 17 181 14 [1,3,11,0,0,9,10,12,0,6,0,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step46539 : Forces 17 181 13 [1,3,11,0,0,9,10,12,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step67078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67079⟩, step67080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67081⟩, True.intro⟩, step67082⟩, True.intro⟩, step67083⟩, step67084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46540 : Forces 17 181 13 [1,3,11,0,0,9,10,0,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(235,p 0x86141ac4282d4356932620e2d062a88e41872083902),(79,p 0x86141ac366ad431692e520e29062278c41852082902),(196,p 0x86141ac366ad431692e520e29061e78c41852082902),(117,p 0x86141ac366ad431692e520e29061e68a41852082902),(157,p 0x86141ac366ad431692a520e25061e68a41852082902),(510,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step46541 : Forces 17 181 13 [1,3,11,0,0,9,10,0,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x86141ac20d5906a8db2620e31062688e41872083902),(769,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step46542 : Forces 17 181 13 [1,3,11,0,0,9,10,0,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 9996 [(33,p 0x85073483988505a8db6620e2d062a88e41872083902),(731,p 0x850734839874d5a8cae520e25062278c41852082902),(133,p 0x85073483986cd5a8caa520e25062268a41842082102),(66,p 0x85073483986cd5a8caa520e25061e58841842082102),(133,p 0x41ce325ad45512107162108)] ?_
  decide +kernel

theorem step46543 : Forces 17 181 13 [1,3,11,0,0,9,10,0,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step25242 : Forces 17 181 12 [1,3,11,0,0,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46537⟩, step46538⟩, True.intro⟩, True.intro⟩, step46539⟩, step46540⟩, True.intro⟩, step46541⟩, True.intro⟩, step46542⟩, step46543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46544 : Forces 17 181 13 [1,3,0,11,0,9,10,0,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e290626394834618830c2),(4,p 0x10c2835884d5a8cae5a0e290622394834618830c2),(12,p 0x10c2835874d5a8cae520e250622394834518828c2),(8,p 0x10c26b5864c5a8baa4a0e21061e294824418820c2),(4,p 0x84d6b4c96b51544841c314a1c318818c2),(2,p 0x84d6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46545 : Forces 17 181 13 [1,3,12,11,0,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step46546 : Forces 17 181 13 [1,3,0,11,12,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x86141ac4282d46d9310716830941442083c718838c2),(41,p 0x430a0d621396a32c96838a4184a0a34618830c2),(16,p 0x430a0d621396a32c96838a418420a34618830c2),(106,p 0x430a0d621396a32c94838a418420a34618830c2),(58,p 0x430a0d621356a32c94838a418420a34618830c2),(90,p 0x430a0d61f356a32c94838a418420a34618830c2),(16,p 0x430a0d61f356a32c94838a418420a34518828c2),(344,p 0x430a0d61b316a32a948389418420a2c518828c2),(24,p 0x218506b0d98b51954a41c4a0c2c418820c2),(115,p 0x10b66b5864b5a8aa6420e24318818c2),(24,p 0x109ad68c5acaa2420e24318818c2),(33,p 0x109ad68c5acaa2420e1c318818c2),(25,p 0x20e70c5ac9a2420e1c318818c2),(90,p 0x839c2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step46547 : Forces 17 181 13 [1,3,0,11,0,9,10,12,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(120,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(603,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(40,p 0x4309cd61b316a2e525025271e314824418820c2),(40,p 0x4309ad619316a2e525025271e294824418820c2),(281,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step46548 : Forces 17 181 13 [1,3,0,11,0,9,10,0,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(93,p 0x86141ac4282d4356932620e2d062641483c718838c2),(109,p 0x86141ac3a6ad43169325a0e29062239483c618830c2),(192,p 0x86141ac3a6ad431692e520e29061e394834618830c2),(156,p 0x86141ac3a6ad431692e520e29061e39482c518828c2),(300,p 0x86141ac366ad431692e520e29061e39482c518828c2),(130,p 0x42e9ad619316a16b49521071a294824418820c2)] ?_
  decide +kernel

theorem step46549 : Forces 17 181 13 [1,3,0,11,0,9,10,0,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x86141ac20d5906a8db2620e31062641483c718838c2),(445,p 0x86141ac20d58d6a8cae5a0e290622394834618830c2),(222,p 0x109ad6954c841c294a24418820c2)] ?_
  decide +kernel

theorem step46550 : Forces 17 181 13 [1,3,0,11,0,9,10,0,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 10001 [(45,p 0x85073483988505a8db25a0e29062241483c618830c2),(159,p 0x850734839874d5a8cae520e290622394834518828c2),(590,p 0x850734839874d5a8cae520e250622394834518828c2),(158,p 0x85073483986cd5a8cae520e25061e31482c418820c2),(46,p 0x85073483986cd5a8aa6420e21061a294824418820c2)] ?_
  decide +kernel

theorem step46551 : Forces 17 181 13 [1,3,0,11,0,9,10,0,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step25243 : Forces 17 181 12 [1,3,0,11,0,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46545⟩, True.intro⟩, step46546⟩, True.intro⟩, True.intro⟩, step46547⟩, step46548⟩, True.intro⟩, step46549⟩, True.intro⟩, step46550⟩, step46551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25244 : Forces 17 181 12 [1,3,0,0,11,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(193,p 0x10c283588505a8db2620e2d061482913c718838c2),(97,p 0x10c2835874d5a8cae520e290612828f34518828c2),(386,p 0x10c2835874d5a8cae520e250610828f34518828c2),(97,p 0x10c283586cd5a8cae520e250610828f34518828c2),(97,p 0x426b5a2d6b2a89083891c318818c2),(241,p 0x109ad68b5ac99084091c318818c2),(97,p 0x426b5a2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step46552 : Forces 17 181 13 [1,3,0,0,0,9,10,11,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67085 : Forces 17 181 14 [1,3,12,0,0,9,10,11,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step67086 : Forces 17 181 14 [1,3,12,13,0,9,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step67087 : Forces 17 181 14 [1,3,12,0,13,9,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(335,p 0x430a0d621416a366250312716930a49489041872083902),(48,p 0x430a0d61b356a325a50292714930949478c41852082902),(48,p 0x430a0d61b356a325a50292714930949468a41852082902),(47,p 0x218506b0d9ab5192d2814938a49868a41852082902),(288,p 0x218506b0d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step67088 : Forces 17 181 14 [1,3,12,0,0,9,10,11,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step67089 : Forces 17 181 14 [1,3,12,0,0,9,10,11,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step67090 : Forces 17 181 14 [1,3,12,0,0,9,10,11,0,6,0,8,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step82776 : Forces 17 181 15 [1,3,12,0,0,9,10,11,0,6,0,8,0,13,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step82777 : Forces 17 181 15 [1,3,12,14,0,9,10,11,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step82778 : Forces 17 181 15 [1,3,12,0,14,9,10,11,0,6,0,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step82779 : Forces 17 181 15 [1,3,12,0,0,9,10,11,14,6,0,8,0,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step82780 : Forces 17 181 15 [1,3,12,0,0,9,10,11,0,6,14,8,0,13,5,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step82781 : Forces 17 181 15 [1,3,12,0,0,9,10,11,0,6,0,8,14,13,5,2] [] Required := by
  refine priced 98 [(1,p 0x4282d46cc4a0624e2d262a88e41872083902),(1,p 0x4282d46cc4a05a4e29262288e41872083902),(6,p 0x366ad464a4a0524e25262268a41852082902),(2,p 0x1b316a2e525025271e58841842082102)] ?_
  decide +kernel

theorem step67091 : Forces 17 181 14 [1,3,12,0,0,9,10,11,0,6,0,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step82776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82777⟩, step82778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82779⟩, True.intro⟩, step82780⟩, True.intro⟩, step82781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46553 : Forces 17 181 13 [1,3,12,0,0,9,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step67085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67086⟩, step67087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67088⟩, True.intro⟩, step67089⟩, True.intro⟩, step67090⟩, step67091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46554 : Forces 17 181 13 [1,3,0,12,0,9,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(120,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(603,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(40,p 0x4309cd61b316a2e525025271e314824418820c2),(40,p 0x4309ad619316a2e525025271e294824418820c2),(281,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step46555 : Forces 17 181 13 [1,3,0,0,12,9,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step46556 : Forces 17 181 13 [1,3,0,0,0,9,10,11,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step46557 : Forces 17 181 13 [1,3,0,0,0,9,10,11,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x86141ac20d5906a8d9a940c49c624c4d13c718838c2),(1,p 0x86141ac20d58d6a8c96940b49c524c44f34618830c2),(2,p 0x84d6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step46558 : Forces 17 181 13 [1,3,0,0,0,9,10,11,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 9996 [(58,p 0x85073483988505a8d9a940c49c5a4c5513c718838c2),(702,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(117,p 0x85073483986cd5a8c94940a49c4a4c44d24418820c2),(117,p 0x42839a41cc366ad45ca4a0524e3cb24418820c2)] ?_
  decide +kernel

theorem step46559 : Forces 17 181 13 [1,3,0,0,0,9,10,11,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step25245 : Forces 17 181 12 [1,3,0,0,0,9,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46553⟩, step46554⟩, step46555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46556⟩, True.intro⟩, step46557⟩, True.intro⟩, step46558⟩, step46559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25246 : Forces 17 181 12 [1,3,0,0,0,9,10,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(203,p 0x10c283588505a872d264c41c5a0c5513c718838c2),(102,p 0x10c2835874d5a862d25ca41c520c44f34618830c2),(67,p 0x10c283586cd5a862d25ca41c520c44f2c518828c2),(373,p 0x10c283586cd5a862d25ca41c520c3cf2c518828c2),(33,p 0x10c283586cd5a862d254a41c4a0c3cf2c518828c2),(491,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step25247 : Forces 17 181 12 [1,3,0,0,0,9,10,0,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step25248 : Forces 17 181 12 [1,3,0,0,0,9,10,0,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step46560 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step46561 : Forces 17 181 13 [1,3,12,0,0,9,10,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step67092 : Forces 17 181 14 [1,3,0,12,0,9,10,0,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67093 : Forces 17 181 14 [1,3,13,12,0,9,10,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step67094 : Forces 17 181 14 [1,3,0,12,13,9,10,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step82782 : Forces 17 181 15 [1,3,0,12,0,9,10,13,0,6,0,8,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82783 : Forces 17 181 15 [1,3,14,12,0,9,10,13,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82784 : Forces 17 181 15 [1,3,0,12,14,9,10,13,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step82785 : Forces 17 181 15 [1,3,0,12,0,9,10,13,14,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82786 : Forces 17 181 15 [1,3,0,12,0,9,10,13,0,6,14,8,0,11,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(400,p 0x2139ac2e525025271e314824418820c2),(267,p 0xe9ad61525281a294824418820c2)] ?_
  decide +kernel

theorem step82787 : Forces 17 181 15 [1,3,0,12,0,9,10,13,0,6,0,8,14,11,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step67095 : Forces 17 181 14 [1,3,0,12,0,9,10,13,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step82782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82783⟩, True.intro⟩, step82784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82785⟩, True.intro⟩, step82786⟩, True.intro⟩, step82787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67096 : Forces 17 181 14 [1,3,0,12,0,9,10,0,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step67097 : Forces 17 181 14 [1,3,0,12,0,9,10,0,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step67098 : Forces 17 181 14 [1,3,0,12,0,9,10,0,0,6,0,8,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46562 : Forces 17 181 13 [1,3,0,12,0,9,10,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67093⟩, True.intro⟩, step67094⟩, True.intro⟩, True.intro⟩, step67095⟩, step67096⟩, True.intro⟩, step67097⟩, True.intro⟩, step67098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46563 : Forces 17 181 13 [1,3,0,0,12,9,10,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9996 [(43,p 0x4283588505a8db2620e2d061482913c718838c2),(384,p 0x4283588505a8db25a0e29061482913c718838c2),(171,p 0x42835874d5a8cae520e290612828f34618830c2),(342,p 0x366b582d6b2a89083891c318818c2),(171,p 0x1ad68b5aca9084091c318818c2)] ?_
  decide +kernel

theorem step67099 : Forces 17 181 14 [1,3,0,0,0,9,10,12,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67100 : Forces 17 181 14 [1,3,13,0,0,9,10,12,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step82788 : Forces 17 181 15 [1,3,0,13,0,9,10,12,0,6,0,8,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82789 : Forces 17 181 15 [1,3,14,13,0,9,10,12,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82790 : Forces 17 181 15 [1,3,0,13,14,9,10,12,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82791 : Forces 17 181 15 [1,3,0,13,0,9,10,12,14,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82792 : Forces 17 181 15 [1,3,0,13,0,9,10,12,0,6,14,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step82793 : Forces 17 181 15 [1,3,0,13,0,9,10,12,0,6,0,8,14,11,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step67101 : Forces 17 181 14 [1,3,0,13,0,9,10,12,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step82788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82789⟩, True.intro⟩, step82790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82791⟩, True.intro⟩, step82792⟩, True.intro⟩, step82793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67102 : Forces 17 181 14 [1,3,0,0,13,9,10,12,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step67103 : Forces 17 181 14 [1,3,0,0,0,9,10,12,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step67104 : Forces 17 181 14 [1,3,0,0,0,9,10,12,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step67105 : Forces 17 181 14 [1,3,0,0,0,9,10,12,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step46564 : Forces 17 181 13 [1,3,0,0,0,9,10,12,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67100⟩, step67101⟩, step67102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67103⟩, True.intro⟩, step67104⟩, True.intro⟩, step67105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46565 : Forces 17 181 13 [1,3,0,0,0,9,10,0,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step46566 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step46567 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step25249 : Forces 17 181 12 [1,3,0,0,0,9,10,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step46560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46561⟩, step46562⟩, step46563⟩, True.intro⟩, True.intro⟩, step46564⟩, step46565⟩, True.intro⟩, step46566⟩, True.intro⟩, step46567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10297 : Forces 17 181 11 [1,3,0,0,0,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25242⟩, step25243⟩, step25244⟩, True.intro⟩, True.intro⟩, step25245⟩, step25246⟩, True.intro⟩, step25247⟩, True.intro⟩, step25248⟩, step25249⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
