import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24422 : Forces 17 181 12 [1,3,0,0,0,8,0,0,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step24423 : Forces 17 181 12 [1,3,11,0,0,8,0,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step45417 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step45418 : Forces 17 181 13 [1,3,12,11,0,8,0,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step45419 : Forces 17 181 13 [1,3,0,11,12,8,0,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 61 [(1,p 0x42835884d5a8cb2b94730839441c83c618830c2),(3,p 0x42835884d5a8caeb94730839439c834618830c2),(1,p 0x4283586cc5a8caea94730839439c834618830c2)] ?_
  decide +kernel

theorem step66093 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step66094 : Forces 17 181 14 [1,3,13,11,0,8,12,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66095 : Forces 17 181 14 [1,3,0,11,13,8,12,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10001 [(96,p 0x2141ac4282d46d9310716830a414520844818840c2),(7,p 0x2141ac3a6ad4657290714830841442083c618830c2),(748,p 0x10a0d61d356a32b948389418420a34518828c2),(7,p 0x10a0d61b316a32b948389418420a34518828c2),(158,p 0x192d6a2a421024318818c2)] ?_
  decide +kernel

theorem step82335 : Forces 17 181 15 [1,3,0,11,0,8,12,13,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82336 : Forces 17 181 15 [1,3,14,11,0,8,12,13,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82337 : Forces 17 181 15 [1,3,0,11,14,8,12,13,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step82338 : Forces 17 181 15 [1,3,0,11,0,8,12,13,14,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step82339 : Forces 17 181 15 [1,3,0,11,0,8,12,13,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82340 : Forces 17 181 15 [1,3,0,11,0,8,12,13,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step66096 : Forces 17 181 14 [1,3,0,11,0,8,12,13,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82336⟩, True.intro⟩, step82337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82338⟩, True.intro⟩, step82339⟩, True.intro⟩, step82340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82341 : Forces 17 181 15 [1,3,0,11,0,8,12,0,13,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step82342 : Forces 17 181 15 [1,3,14,11,0,8,12,0,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82343 : Forces 17 181 15 [1,3,0,11,14,8,12,0,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 9997 [(104,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(521,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(208,p 0x8506b0d98b50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step82344 : Forces 17 181 15 [1,3,0,11,0,8,12,14,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82345 : Forces 17 181 15 [1,3,0,11,0,8,12,0,13,6,14,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82346 : Forces 17 181 15 [1,3,0,11,0,8,12,0,13,6,0,9,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step66097 : Forces 17 181 14 [1,3,0,11,0,8,12,0,13,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82342⟩, True.intro⟩, step82343⟩, True.intro⟩, True.intro⟩, step82344⟩, True.intro⟩, True.intro⟩, step82345⟩, True.intro⟩, step82346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66098 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 10002 [(510,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(117,p 0x84e6b0baa420e21061a294824418820c2),(98,p 0x3a6b585d321071a294824418820c2),(79,p 0xe9ad61544841c294a24418820c2),(98,p 0x1ad69544841c294a24418820c2)] ?_
  decide +kernel

theorem step66099 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step45420 : Forces 17 181 13 [1,3,0,11,0,8,12,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66094⟩, True.intro⟩, step66095⟩, True.intro⟩, True.intro⟩, step66096⟩, step66097⟩, True.intro⟩, step66098⟩, True.intro⟩, step66099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66100 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66101 : Forces 17 181 14 [1,3,13,11,0,8,0,12,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66102 : Forces 17 181 14 [1,3,0,11,13,8,0,12,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step82347 : Forces 17 181 15 [1,3,0,11,0,8,13,12,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82348 : Forces 17 181 15 [1,3,14,11,0,8,13,12,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82349 : Forces 17 181 15 [1,3,0,11,14,8,13,12,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step82350 : Forces 17 181 15 [1,3,0,11,0,8,13,12,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82351 : Forces 17 181 15 [1,3,0,11,0,8,13,12,0,6,14,9,0,10,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(400,p 0x2139ac2e525025271e314824418820c2),(267,p 0xe9ad61525281a294824418820c2)] ?_
  decide +kernel

theorem step82352 : Forces 17 181 15 [1,3,0,11,0,8,13,12,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step66103 : Forces 17 181 14 [1,3,0,11,0,8,13,12,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82348⟩, True.intro⟩, step82349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82350⟩, True.intro⟩, step82351⟩, True.intro⟩, step82352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66104 : Forces 17 181 14 [1,3,0,11,0,8,0,12,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(11,p 0x2141ac4282d4356918b4192ce626414834618830c2),(11,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(582,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(11,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(242,p 0x2141ac3662d4316916b41528e61e314824418820c2),(198,p 0x109ad619316a18b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step66105 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 9999 [(215,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(430,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(215,p 0x35ad2a4a50447398314a24418820c2),(108,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66106 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step45421 : Forces 17 181 13 [1,3,0,11,0,8,0,12,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66101⟩, True.intro⟩, step66102⟩, True.intro⟩, step66103⟩, True.intro⟩, step66104⟩, True.intro⟩, step66105⟩, True.intro⟩, step66106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45422 : Forces 17 181 13 [1,3,0,11,0,8,0,0,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 101 [(1,p 0x4283588505a872d26592ce62641483c718838c2),(2,p 0x42835874d5a862d265528e622394834618830c2),(1,p 0x42835874d5a862d25d528e61e394834618830c2),(2,p 0x4283586cd5a862d25d528e61e394834518828c2),(5,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step45423 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 9997 [(286,p 0x42835841ab20d51b6592ce62641483c718838c2),(285,p 0x42835841ab20d51965728e622394834618830c2),(96,p 0xe9ad6174d11ce61a294824418820c2),(190,p 0x1ad6974d11ce61a294824418820c2),(95,p 0x1ad6954d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step45424 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step24424 : Forces 17 181 12 [1,3,0,11,0,8,0,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step45417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45418⟩, True.intro⟩, step45419⟩, True.intro⟩, step45420⟩, step45421⟩, step45422⟩, True.intro⟩, step45423⟩, True.intro⟩, step45424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24425 : Forces 17 181 12 [1,3,0,0,11,8,0,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10005 [(187,p 0x8506b10a0b51b65728e61472913c718838c2),(63,p 0x8506b10a0b51b65728e61472913c618830c2),(187,p 0x8506b109cb51965528e612728f34618830c2),(251,p 0x8506b0e9ab5195d528e612728f34618830c2),(187,p 0x6b5a2d6b2a88e73891c318818c2),(188,p 0x1ad68b5ac9a239ce1c318818c2)] ?_
  decide +kernel

theorem step45425 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step45426 : Forces 17 181 13 [1,3,12,0,0,8,11,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step66107 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step66108 : Forces 17 181 14 [1,3,13,12,0,8,11,0,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66109 : Forces 17 181 14 [1,3,0,12,13,8,11,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 84 [(1,p 0x2141ac426ad46592d0714830a41442083c718838c2),(2,p 0x10a0d621356a32b96838a418420a34618830c2),(1,p 0x10a0d61d356a32b96838a418420a34618830c2),(3,p 0x10a0d61d356a32b948389418420a34518828c2),(1,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step82353 : Forces 17 181 15 [1,3,0,12,0,8,11,13,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82354 : Forces 17 181 15 [1,3,14,12,0,8,11,13,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82355 : Forces 17 181 15 [1,3,0,12,14,8,11,13,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step82356 : Forces 17 181 15 [1,3,0,12,0,8,11,13,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82357 : Forces 17 181 15 [1,3,0,12,0,8,11,13,0,6,14,9,0,10,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(400,p 0x2139ac2e525025271e314824418820c2),(267,p 0xe9ad61525281a294824418820c2)] ?_
  decide +kernel

theorem step82358 : Forces 17 181 15 [1,3,0,12,0,8,11,13,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step66110 : Forces 17 181 14 [1,3,0,12,0,8,11,13,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82354⟩, True.intro⟩, step82355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82356⟩, True.intro⟩, step82357⟩, True.intro⟩, step82358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66111 : Forces 17 181 14 [1,3,0,12,0,8,11,0,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step66112 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,6,13,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step66113 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step45427 : Forces 17 181 13 [1,3,0,12,0,8,11,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66108⟩, True.intro⟩, step66109⟩, True.intro⟩, True.intro⟩, step66110⟩, step66111⟩, True.intro⟩, step66112⟩, True.intro⟩, step66113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45428 : Forces 17 181 13 [1,3,0,0,12,8,11,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(457,p 0x4283588505a8db25a0e29061482913c718838c2),(45,p 0x42835874d5a8cae520e290612828f2c518828c2),(137,p 0x4283586cc5a8baa520e250610828f2c518828c2),(411,p 0x6b5a2d6b2a89083891c318818c2),(92,p 0x6b5a2d6b2a42101c318818c2)] ?_
  decide +kernel

theorem step66114 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66115 : Forces 17 181 14 [1,3,13,0,0,8,11,12,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step82359 : Forces 17 181 15 [1,3,0,13,0,8,11,12,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82360 : Forces 17 181 15 [1,3,14,13,0,8,11,12,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82361 : Forces 17 181 15 [1,3,0,13,14,8,11,12,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step82362 : Forces 17 181 15 [1,3,0,13,0,8,11,12,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82363 : Forces 17 181 15 [1,3,0,13,0,8,11,12,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step82364 : Forces 17 181 15 [1,3,0,13,0,8,11,12,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step66116 : Forces 17 181 14 [1,3,0,13,0,8,11,12,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82360⟩, True.intro⟩, step82361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82362⟩, True.intro⟩, step82363⟩, True.intro⟩, step82364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66117 : Forces 17 181 14 [1,3,0,0,13,8,11,12,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(218,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(88,p 0x2141ac427ad464c4a05a4e29261492913c718838c2),(218,p 0x2141ac427ad464c4a05a4e292614929134618830c2),(175,p 0x10a0d619316a2e5250292712930d2c418820c2),(524,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66118 : Forces 17 181 14 [1,3,0,0,0,8,11,12,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step66119 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,6,13,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step66120 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,6,0,9,13,10,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step45429 : Forces 17 181 13 [1,3,0,0,0,8,11,12,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66115⟩, step66116⟩, step66117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66118⟩, True.intro⟩, step66119⟩, True.intro⟩, step66120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66121 : Forces 17 181 14 [1,3,0,0,0,8,11,0,12,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step66122 : Forces 17 181 14 [1,3,13,0,0,8,11,0,12,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step82365 : Forces 17 181 15 [1,3,0,13,0,8,11,0,12,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step82366 : Forces 17 181 15 [1,3,14,13,0,8,11,0,12,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82367 : Forces 17 181 15 [1,3,0,13,14,8,11,0,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(254,p 0x10a0d621416a1eb499310716830a4144a083c718838c2),(254,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(170,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(85,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(593,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step82368 : Forces 17 181 15 [1,3,0,13,0,8,11,14,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82369 : Forces 17 181 15 [1,3,0,13,0,8,11,0,12,6,14,9,0,10,5,2] [] Required := by
  refine priced 10004 [(144,p 0x10a0d6106ac835441a932620e2d062641483c718838c2),(469,p 0x8506b0835635aa325a0e290626394834618830c2),(36,p 0x42835839ab2e520e25061e314824418820c2),(666,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step82370 : Forces 17 181 15 [1,3,0,13,0,8,11,0,12,6,0,9,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step66123 : Forces 17 181 14 [1,3,0,13,0,8,11,0,12,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82366⟩, True.intro⟩, step82367⟩, True.intro⟩, True.intro⟩, step82368⟩, True.intro⟩, True.intro⟩, step82369⟩, True.intro⟩, step82370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66124 : Forces 17 181 14 [1,3,0,0,13,8,11,0,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(142,p 0x2141ac4282d4416936620e2d061482933c718838c2),(142,p 0x2141ac4282d4396932620e2d061482933c718838c2),(425,p 0x2141ac3662d431692a520e250610828f2c518828c2),(639,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step66125 : Forces 17 181 14 [1,3,0,0,0,8,11,13,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step66126 : Forces 17 181 14 [1,3,0,0,0,8,11,0,12,6,13,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step66127 : Forces 17 181 14 [1,3,0,0,0,8,11,0,12,6,0,9,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step45430 : Forces 17 181 13 [1,3,0,0,0,8,11,0,12,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66122⟩, step66123⟩, step66124⟩, True.intro⟩, True.intro⟩, step66125⟩, True.intro⟩, True.intro⟩, step66126⟩, True.intro⟩, step66127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45431 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 10007 [(90,p 0x42835841ab20d51d64c41c5a0c4d13c718838c2),(360,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(91,p 0x42835841ab20d51b64c41c5a0c44f34618830c2),(90,p 0xd6b4aa2420e2c91c318818c2),(180,p 0xd6b49a2420e2c91c318818c2),(450,p 0x35ad2642102c91c318818c2)] ?_
  decide +kernel

theorem step45432 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step24426 : Forces 17 181 12 [1,3,0,0,0,8,11,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step45425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45426⟩, step45427⟩, step45428⟩, True.intro⟩, True.intro⟩, step45429⟩, step45430⟩, True.intro⟩, step45431⟩, True.intro⟩, step45432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45433 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step45434 : Forces 17 181 13 [1,3,12,0,0,8,0,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step66128 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66129 : Forces 17 181 14 [1,3,13,12,0,8,0,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66130 : Forces 17 181 14 [1,3,0,12,13,8,0,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step82371 : Forces 17 181 15 [1,3,0,12,0,8,13,11,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82372 : Forces 17 181 15 [1,3,14,12,0,8,13,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82373 : Forces 17 181 15 [1,3,0,12,14,8,13,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step82374 : Forces 17 181 15 [1,3,0,12,0,8,13,11,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82375 : Forces 17 181 15 [1,3,0,12,0,8,13,11,0,6,14,9,0,10,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(400,p 0x2139ac2e525025271e314824418820c2),(267,p 0xe9ad61525281a294824418820c2)] ?_
  decide +kernel

theorem step82376 : Forces 17 181 15 [1,3,0,12,0,8,13,11,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step66131 : Forces 17 181 14 [1,3,0,12,0,8,13,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82372⟩, True.intro⟩, step82373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82374⟩, True.intro⟩, step82375⟩, True.intro⟩, step82376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66132 : Forces 17 181 14 [1,3,0,12,0,8,0,11,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(11,p 0x2141ac4282d4356918b4192ce626414834618830c2),(11,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(582,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(11,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(242,p 0x2141ac3662d4316916b41528e61e314824418820c2),(198,p 0x109ad619316a18b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step66133 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 9999 [(215,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(430,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(215,p 0x35ad2a4a50447398314a24418820c2),(108,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66134 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step45435 : Forces 17 181 13 [1,3,0,12,0,8,0,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66129⟩, True.intro⟩, step66130⟩, True.intro⟩, step66131⟩, True.intro⟩, step66132⟩, True.intro⟩, step66133⟩, True.intro⟩, step66134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66135 : Forces 17 181 14 [1,3,0,0,12,8,0,11,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step66136 : Forces 17 181 14 [1,3,13,0,12,8,0,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66137 : Forces 17 181 14 [1,3,0,13,12,8,0,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step66138 : Forces 17 181 14 [1,3,0,0,12,8,13,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(218,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(88,p 0x2141ac427ad464c4a05a4e29261492913c718838c2),(218,p 0x2141ac427ad464c4a05a4e292614929134618830c2),(175,p 0x10a0d619316a2e5250292712930d2c418820c2),(524,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66139 : Forces 17 181 14 [1,3,0,0,12,8,0,11,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2141ac426ad4316918b41728e612728f34618830c2),(167,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(55,p 0x10a0d619316a16b49524e610728d24418820c2),(111,p 0x10a0d619316a16b49320e60e728d24418820c2),(334,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step66140 : Forces 17 181 14 [1,3,0,0,12,8,0,11,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 9995 [(52,p 0x2141ac20d5906a8c9894192ce614729144818840c2),(210,p 0x2141ac20d5906a8c98941728e612729134618830c2),(53,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(315,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(52,p 0x2141ac1ad58d6a8c96941524e610728f34618830c2),(499,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step66141 : Forces 17 181 14 [1,3,0,0,12,8,0,11,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step45436 : Forces 17 181 13 [1,3,0,0,12,8,0,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66136⟩, step66137⟩, True.intro⟩, True.intro⟩, step66138⟩, True.intro⟩, step66139⟩, True.intro⟩, step66140⟩, True.intro⟩, step66141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66142 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66143 : Forces 17 181 14 [1,3,13,0,0,8,12,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step82377 : Forces 17 181 15 [1,3,0,13,0,8,12,11,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82378 : Forces 17 181 15 [1,3,14,13,0,8,12,11,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82379 : Forces 17 181 15 [1,3,0,13,14,8,12,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step82380 : Forces 17 181 15 [1,3,0,13,0,8,12,11,14,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step82381 : Forces 17 181 15 [1,3,0,13,0,8,12,11,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step82382 : Forces 17 181 15 [1,3,0,13,0,8,12,11,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step66144 : Forces 17 181 14 [1,3,0,13,0,8,12,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82378⟩, True.intro⟩, step82379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82380⟩, True.intro⟩, step82381⟩, True.intro⟩, step82382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66145 : Forces 17 181 14 [1,3,0,0,13,8,12,11,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(218,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(88,p 0x2141ac427ad464c4a05a4e29261492913c718838c2),(218,p 0x2141ac427ad464c4a05a4e292614929134618830c2),(175,p 0x10a0d619316a2e5250292712930d2c418820c2),(524,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66146 : Forces 17 181 14 [1,3,0,0,0,8,12,11,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step66147 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 9997 [(526,p 0x2141ac20d5906a8d98940c49c5a4c4d13c618830c2),(1053,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step66148 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,6,0,9,13,10,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step45437 : Forces 17 181 13 [1,3,0,0,0,8,12,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66143⟩, step66144⟩, step66145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66146⟩, True.intro⟩, step66147⟩, True.intro⟩, step66148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45438 : Forces 17 181 13 [1,3,0,0,0,8,0,11,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 769 [(7,p 0x42835884f5a86ad231682e51cc54f34618830c2),(9,p 0x42835874d5a862d231682a51cc44f34618830c2),(3,p 0x42835874d5a862d231682a51cc44d34618830c2),(31,p 0x4283586cd5a862d231682a51cc44d34518828c2),(1,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(22,p 0x4283586cc5a862d22d682a51cc3cd2c518828c2),(8,p 0x1ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step45439 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 10000 [(56,p 0x42835841ab20d51931282e59cc4d134618830c2),(55,p 0x42835841ab1ed51931282e51cc4d134618830c2),(389,p 0x42835841ab1ed51931282e51cc45134618830c2),(111,p 0x42835841ab1ad51931282e51cc44f34618830c2),(222,p 0xe9ad61729282241cc34b24418820c2),(334,p 0x6b5a29292239cc3491c318818c2),(111,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step45440 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step24427 : Forces 17 181 12 [1,3,0,0,0,8,0,11,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step45433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45434⟩, step45435⟩, step45436⟩, True.intro⟩, step45437⟩, True.intro⟩, step45438⟩, True.intro⟩, step45439⟩, True.intro⟩, step45440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24428 : Forces 17 181 12 [1,3,0,0,0,8,0,0,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 8 10 13 16 17 ?_
  decide +kernel

theorem step24429 : Forces 17 181 12 [1,3,0,0,0,8,0,0,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 9 11 13 16 17 ?_
  decide +kernel

theorem step24430 : Forces 17 181 12 [1,3,0,0,0,8,0,0,0,6,0,9,11,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10032 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step24422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24423⟩, step24424⟩, step24425⟩, True.intro⟩, step24426⟩, step24427⟩, step24428⟩, True.intro⟩, step24429⟩, True.intro⟩, step24430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
