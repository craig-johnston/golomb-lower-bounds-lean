import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24476 : Forces 17 181 12 [1,3,0,0,0,8,0,0,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step24477 : Forces 17 181 12 [1,3,11,0,0,8,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step45497 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step45498 : Forces 17 181 13 [1,3,12,11,0,8,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step45499 : Forces 17 181 13 [1,3,0,11,12,8,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 61 [(1,p 0x42835884d5a8cb2b94730839441c83c618830c2),(3,p 0x42835884d5a8caeb94730839439c834618830c2),(1,p 0x4283586cc5a8caea94730839439c834618830c2)] ?_
  decide +kernel

theorem step66185 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step66186 : Forces 17 181 14 [1,3,13,11,0,8,12,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66187 : Forces 17 181 14 [1,3,0,11,13,8,12,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 84 [(1,p 0x2141ac426ad46592d0714830a41442083c718838c2),(2,p 0x10a0d621356a32b96838a418420a34618830c2),(1,p 0x10a0d61d356a32b96838a418420a34618830c2),(3,p 0x10a0d61d356a32b948389418420a34518828c2),(1,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step103265 : Forces 17 181 16 [1,3,0,11,0,8,12,13,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103266 : Forces 17 181 16 [1,3,15,11,0,8,12,13,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(1,p 0x84e6b0c98b51529281e3148),(4,p 0x7cd6b0c98b51525281a2948),(3,p 0x16b58a4a4294a)] ?_
  decide +kernel

theorem step103267 : Forces 17 181 16 [1,3,0,11,15,8,12,13,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x8506b10a0b51b312816938b498524a3c718838c2),(14006,p 0x8506b109ab519312816938a4984a4a34618830c2),(16807,p 0x42835884d5a8c98940a49c524c34618830c2),(8403,p 0x42835884d5a8c96940a49c524c34618830c2),(11205,p 0x4283587cd5a8c96940a49c524c34618830c2),(2801,p 0x427b5864c5a8b94940949c4a4c24418820c2),(1400,p 0x2139ac3262d45ca4a04a4e24418820c2),(30813,p 0x2135ac3262d45ca4a04a4e24418820c2),(4201,p 0xf9ad6192d6a2a4a5024318818c2),(4202,p 0x1ad68b5ac52521c318818c2),(9804,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step103268 : Forces 17 181 16 [1,3,0,11,0,8,12,13,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(215,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(108,p 0x4283586cc5a862d22d682239482c518828c2),(824,p 0x2139ac3262d42d691e314824418820c2),(143,p 0x1d35ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step103269 : Forces 17 181 16 [1,3,0,11,0,8,12,13,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step103270 : Forces 17 181 16 [1,3,0,11,0,8,12,13,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step82386 : Forces 17 181 15 [1,3,0,11,0,8,12,13,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103266⟩, True.intro⟩, step103267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103268⟩, True.intro⟩, step103269⟩, True.intro⟩, step103270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66188 : Forces 17 181 14 [1,3,0,11,0,8,12,13,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82386
  decide +kernel

theorem step103271 : Forces 17 181 16 [1,3,0,11,0,8,12,0,13,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step103272 : Forces 17 181 16 [1,3,15,11,0,8,12,0,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step103273 : Forces 17 181 16 [1,3,0,11,15,8,12,0,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(262,p 0x10a0d6213d6a1ab4992d0716830a41442083c718838c2),(87,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(350,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(87,p 0x8506b0d98b50c5a4b948389418420a34518828c2),(218,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step103274 : Forces 17 181 16 [1,3,0,11,0,8,12,15,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(215,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(108,p 0x4283586cc5a862d22d682239482c518828c2),(824,p 0x2139ac3262d42d691e314824418820c2),(143,p 0x1d35ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step103275 : Forces 17 181 16 [1,3,0,11,0,8,12,0,13,6,15,10,0,9,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0d6106ac835439a932620e2d062a41483c718838c2),(392,p 0x2139ac2a4a0e21061e314824418820c2),(589,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step103276 : Forces 17 181 16 [1,3,0,11,0,8,12,0,13,6,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step82387 : Forces 17 181 15 [1,3,0,11,0,8,12,0,13,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103272⟩, True.intro⟩, step103273⟩, True.intro⟩, True.intro⟩, step103274⟩, True.intro⟩, True.intro⟩, step103275⟩, True.intro⟩, step103276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66189 : Forces 17 181 14 [1,3,0,11,0,8,12,0,13,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82387
  decide +kernel

theorem step66190 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 10002 [(510,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(117,p 0x84e6b0baa420e21061a294824418820c2),(98,p 0x3a6b585d321071a294824418820c2),(79,p 0xe9ad61544841c294a24418820c2),(98,p 0x1ad69544841c294a24418820c2)] ?_
  decide +kernel

theorem step66191 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step45500 : Forces 17 181 13 [1,3,0,11,0,8,12,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66186⟩, True.intro⟩, step66187⟩, True.intro⟩, True.intro⟩, step66188⟩, step66189⟩, True.intro⟩, step66190⟩, True.intro⟩, step66191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66192 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66193 : Forces 17 181 14 [1,3,13,11,0,8,0,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66194 : Forces 17 181 14 [1,3,0,11,13,8,0,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step103277 : Forces 17 181 16 [1,3,0,11,0,8,13,12,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103278 : Forces 17 181 16 [1,3,15,11,0,8,13,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(1,p 0x84e6b0c98b51529281e3148),(4,p 0x7cd6b0c98b51525281a2948),(3,p 0x16b58a4a4294a)] ?_
  decide +kernel

theorem step103279 : Forces 17 181 16 [1,3,0,11,15,8,13,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 9996 [(102,p 0x8506b109eb519312816938a4984a4a3c618830c2),(204,p 0x8506b109ab519312816938a4984a4a34618830c2),(170,p 0x42835884d5a8c98940b49c524c34618830c2),(102,p 0x4283586cd5a8b96940a49c4a4c34518828c2),(136,p 0x4283586cc5a8b96940a49c4a4c2c518828c2),(68,p 0x2135ac3262d45ca4a04a4e24418820c2),(102,p 0x2135ac3262d454a4a04a4e24418820c2),(68,p 0x109ad619316a2a525024418820c2),(170,p 0x6b5a5cb5a84a521c318818c2)] ?_
  decide +kernel

theorem step103280 : Forces 17 181 16 [1,3,0,11,0,8,13,12,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step103281 : Forces 17 181 16 [1,3,0,11,0,8,13,12,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step103282 : Forces 17 181 16 [1,3,0,11,0,8,13,12,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step82388 : Forces 17 181 15 [1,3,0,11,0,8,13,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103278⟩, True.intro⟩, step103279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103280⟩, True.intro⟩, step103281⟩, True.intro⟩, step103282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66195 : Forces 17 181 14 [1,3,0,11,0,8,13,12,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82388
  decide +kernel

theorem step66196 : Forces 17 181 14 [1,3,0,11,0,8,0,12,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(11,p 0x2141ac4282d4356918b4192ce626414834618830c2),(11,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(582,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(11,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(242,p 0x2141ac3662d4316916b41528e61e314824418820c2),(198,p 0x109ad619316a18b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step66197 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(430,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(215,p 0x35ad2a4a50447398314a24418820c2),(108,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66198 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step45501 : Forces 17 181 13 [1,3,0,11,0,8,0,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66193⟩, True.intro⟩, step66194⟩, True.intro⟩, step66195⟩, True.intro⟩, step66196⟩, True.intro⟩, step66197⟩, True.intro⟩, step66198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45502 : Forces 17 181 13 [1,3,0,11,0,8,0,0,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 147 [(1,p 0x4283588505a872d26592ce62a41483c718838c2),(1,p 0x42835884e5a862d265728e622394834618830c2),(1,p 0x42835874d5a862d265528e622394834618830c2),(4,p 0x42835874d5a862d25d528e622394834618830c2),(10,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step45503 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 9997 [(286,p 0x42835841ab20d51b6592ce62641483c718838c2),(285,p 0x42835841ab20d51965728e622394834618830c2),(96,p 0xe9ad6174d11ce61a294824418820c2),(190,p 0x1ad6974d11ce61a294824418820c2),(95,p 0x1ad6954d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step45504 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step24478 : Forces 17 181 12 [1,3,0,11,0,8,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step45497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45498⟩, True.intro⟩, step45499⟩, True.intro⟩, step45500⟩, step45501⟩, step45502⟩, True.intro⟩, step45503⟩, True.intro⟩, step45504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24479 : Forces 17 181 12 [1,3,0,0,11,8,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10005 [(187,p 0x8506b10a0b51b65728e61472913c718838c2),(63,p 0x8506b10a0b51b65728e61472913c618830c2),(187,p 0x8506b109cb51965528e612728f34618830c2),(251,p 0x8506b0e9ab5195d528e612728f34618830c2),(187,p 0x6b5a2d6b2a88e73891c318818c2),(188,p 0x1ad68b5ac9a239ce1c318818c2)] ?_
  decide +kernel

theorem step45505 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step45506 : Forces 17 181 13 [1,3,12,0,0,8,11,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step66199 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step66200 : Forces 17 181 14 [1,3,13,12,0,8,11,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66201 : Forces 17 181 14 [1,3,0,12,13,8,11,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 84 [(1,p 0x2141ac426ad46592d0714830a41442083c718838c2),(2,p 0x10a0d621356a32b96838a418420a34618830c2),(1,p 0x10a0d61d356a32b96838a418420a34618830c2),(3,p 0x10a0d61d356a32b948389418420a34518828c2),(1,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step103283 : Forces 17 181 16 [1,3,0,12,0,8,11,13,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103284 : Forces 17 181 16 [1,3,15,12,0,8,11,13,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step103285 : Forces 17 181 16 [1,3,0,12,15,8,11,13,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x8506b10a0b51b312816938b498524a3c718838c2),(14006,p 0x8506b109ab519312816938a4984a4a34618830c2),(16807,p 0x42835884d5a8c98940a49c524c34618830c2),(8403,p 0x42835884d5a8c96940a49c524c34618830c2),(11205,p 0x4283587cd5a8c96940a49c524c34618830c2),(2801,p 0x427b5864c5a8b94940949c4a4c24418820c2),(1400,p 0x2139ac3262d45ca4a04a4e24418820c2),(30813,p 0x2135ac3262d45ca4a04a4e24418820c2),(4201,p 0xf9ad6192d6a2a4a5024318818c2),(4202,p 0x1ad68b5ac52521c318818c2),(9804,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step103286 : Forces 17 181 16 [1,3,0,12,0,8,11,13,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(215,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(108,p 0x4283586cc5a862d22d682239482c518828c2),(824,p 0x2139ac3262d42d691e314824418820c2),(143,p 0x1d35ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step103287 : Forces 17 181 16 [1,3,0,12,0,8,11,13,0,6,15,10,0,9,5,2] [] Required := by
  refine priced 10004 [(286,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(143,p 0x10a0d6106ac835464c4a05a4e292622414834618830c2),(428,p 0x2135ac2e525025271e314824418820c2),(238,p 0xe9ad61525281a294824418820c2)] ?_
  decide +kernel

theorem step103288 : Forces 17 181 16 [1,3,0,12,0,8,11,13,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step82389 : Forces 17 181 15 [1,3,0,12,0,8,11,13,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103284⟩, True.intro⟩, step103285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103286⟩, True.intro⟩, step103287⟩, True.intro⟩, step103288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66202 : Forces 17 181 14 [1,3,0,12,0,8,11,13,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82389
  decide +kernel

theorem step66203 : Forces 17 181 14 [1,3,0,12,0,8,11,0,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step66204 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step66205 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step45507 : Forces 17 181 13 [1,3,0,12,0,8,11,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66200⟩, True.intro⟩, step66201⟩, True.intro⟩, True.intro⟩, step66202⟩, step66203⟩, True.intro⟩, step66204⟩, True.intro⟩, step66205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45508 : Forces 17 181 13 [1,3,0,0,12,8,11,0,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(457,p 0x4283588505a8db25a0e29061482913c718838c2),(45,p 0x42835874d5a8cae520e290612828f2c518828c2),(137,p 0x4283586cc5a8baa520e250610828f2c518828c2),(411,p 0x6b5a2d6b2a89083891c318818c2),(92,p 0x6b5a2d6b2a42101c318818c2)] ?_
  decide +kernel

theorem step66206 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66207 : Forces 17 181 14 [1,3,13,0,0,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step103289 : Forces 17 181 16 [1,3,0,13,0,8,11,12,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103290 : Forces 17 181 16 [1,3,15,13,0,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step103291 : Forces 17 181 16 [1,3,0,13,15,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step103292 : Forces 17 181 16 [1,3,0,13,0,8,11,12,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(215,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(108,p 0x4283586cc5a862d22d682239482c518828c2),(824,p 0x2139ac3262d42d691e314824418820c2),(143,p 0x1d35ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step103293 : Forces 17 181 16 [1,3,0,13,0,8,11,12,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step103294 : Forces 17 181 16 [1,3,0,13,0,8,11,12,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82390 : Forces 17 181 15 [1,3,0,13,0,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103290⟩, True.intro⟩, step103291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103292⟩, True.intro⟩, step103293⟩, True.intro⟩, step103294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66208 : Forces 17 181 14 [1,3,0,13,0,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82390
  decide +kernel

theorem step66209 : Forces 17 181 14 [1,3,0,0,13,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(218,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(88,p 0x2141ac427ad464c4a05a4e29261492913c718838c2),(218,p 0x2141ac427ad464c4a05a4e292614929134618830c2),(175,p 0x10a0d619316a2e5250292712930d2c418820c2),(524,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66210 : Forces 17 181 14 [1,3,0,0,0,8,11,12,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step66211 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step66212 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step45509 : Forces 17 181 13 [1,3,0,0,0,8,11,12,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66207⟩, step66208⟩, step66209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66210⟩, True.intro⟩, step66211⟩, True.intro⟩, step66212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45510 : Forces 17 181 13 [1,3,0,0,0,8,11,0,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(235,p 0x4283588505a872d264c41c5a0c5513c718838c2),(118,p 0x42835874d5a862d25ca41c520c44f34618830c2),(118,p 0x42835874d5a862d25ca41c520c44f34518828c2),(470,p 0x42735864c5a85ad254941c420c3cd24418820c2),(353,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step45511 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10007 [(90,p 0x42835841ab20d51d64c41c5a0c4d13c718838c2),(360,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(91,p 0x42835841ab20d51b64c41c5a0c44f34618830c2),(90,p 0xd6b4aa2420e2c91c318818c2),(180,p 0xd6b49a2420e2c91c318818c2),(450,p 0x35ad2642102c91c318818c2)] ?_
  decide +kernel

theorem step45512 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step24480 : Forces 17 181 12 [1,3,0,0,0,8,11,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step45505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45506⟩, step45507⟩, step45508⟩, True.intro⟩, True.intro⟩, step45509⟩, step45510⟩, True.intro⟩, step45511⟩, True.intro⟩, step45512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45513 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step45514 : Forces 17 181 13 [1,3,12,0,0,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step66213 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66214 : Forces 17 181 14 [1,3,13,12,0,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66215 : Forces 17 181 14 [1,3,0,12,13,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step103295 : Forces 17 181 16 [1,3,0,12,0,8,13,11,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103296 : Forces 17 181 16 [1,3,15,12,0,8,13,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281e3148),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step103297 : Forces 17 181 16 [1,3,0,12,15,8,13,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 9996 [(102,p 0x8506b109eb519312816938a4984a4a3c618830c2),(204,p 0x8506b109ab519312816938a4984a4a34618830c2),(170,p 0x42835884d5a8c98940b49c524c34618830c2),(102,p 0x4283586cd5a8b96940a49c4a4c34518828c2),(136,p 0x4283586cc5a8b96940a49c4a4c2c518828c2),(68,p 0x2135ac3262d45ca4a04a4e24418820c2),(102,p 0x2135ac3262d454a4a04a4e24418820c2),(68,p 0x109ad619316a2a525024418820c2),(170,p 0x6b5a5cb5a84a521c318818c2)] ?_
  decide +kernel

theorem step103298 : Forces 17 181 16 [1,3,0,12,0,8,13,11,15,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step103299 : Forces 17 181 16 [1,3,0,12,0,8,13,11,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step103300 : Forces 17 181 16 [1,3,0,12,0,8,13,11,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step82391 : Forces 17 181 15 [1,3,0,12,0,8,13,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103296⟩, True.intro⟩, step103297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103298⟩, True.intro⟩, step103299⟩, True.intro⟩, step103300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66216 : Forces 17 181 14 [1,3,0,12,0,8,13,11,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82391
  decide +kernel

theorem step66217 : Forces 17 181 14 [1,3,0,12,0,8,0,11,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(11,p 0x2141ac4282d4356918b4192ce626414834618830c2),(11,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(582,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(11,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(242,p 0x2141ac3662d4316916b41528e61e314824418820c2),(198,p 0x109ad619316a18b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step66218 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(430,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(215,p 0x35ad2a4a50447398314a24418820c2),(108,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step66219 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step45515 : Forces 17 181 13 [1,3,0,12,0,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66214⟩, True.intro⟩, step66215⟩, True.intro⟩, step66216⟩, True.intro⟩, step66217⟩, True.intro⟩, step66218⟩, True.intro⟩, step66219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66220 : Forces 17 181 14 [1,3,0,0,12,8,0,11,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step66221 : Forces 17 181 14 [1,3,13,0,12,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66222 : Forces 17 181 14 [1,3,0,13,12,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step66223 : Forces 17 181 14 [1,3,0,0,12,8,13,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(218,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(88,p 0x2141ac427ad464c4a05a4e29261492913c718838c2),(218,p 0x2141ac427ad464c4a05a4e292614929134618830c2),(175,p 0x10a0d619316a2e5250292712930d2c418820c2),(524,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66224 : Forces 17 181 14 [1,3,0,0,12,8,0,11,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2141ac426ad4316918b41728e612728f34618830c2),(167,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(55,p 0x10a0d619316a16b49524e610728d24418820c2),(111,p 0x10a0d619316a16b49320e60e728d24418820c2),(334,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step66225 : Forces 17 181 14 [1,3,0,0,12,8,0,11,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 9995 [(52,p 0x2141ac20d5906a8c9894192ce614729144818840c2),(210,p 0x2141ac20d5906a8c98941728e612729134618830c2),(53,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(315,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(52,p 0x2141ac1ad58d6a8c96941524e610728f34618830c2),(499,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step66226 : Forces 17 181 14 [1,3,0,0,12,8,0,11,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step45516 : Forces 17 181 13 [1,3,0,0,12,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66221⟩, step66222⟩, True.intro⟩, True.intro⟩, step66223⟩, True.intro⟩, step66224⟩, True.intro⟩, step66225⟩, True.intro⟩, step66226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66227 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66228 : Forces 17 181 14 [1,3,13,0,0,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step103301 : Forces 17 181 16 [1,3,0,13,0,8,12,11,0,6,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103302 : Forces 17 181 16 [1,3,15,13,0,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step103303 : Forces 17 181 16 [1,3,0,13,15,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step103304 : Forces 17 181 16 [1,3,0,13,0,8,12,11,15,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(215,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(108,p 0x4283586cc5a862d22d682239482c518828c2),(824,p 0x2139ac3262d42d691e314824418820c2),(143,p 0x1d35ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step103305 : Forces 17 181 16 [1,3,0,13,0,8,12,11,0,6,15,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step103306 : Forces 17 181 16 [1,3,0,13,0,8,12,11,0,6,0,10,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82392 : Forces 17 181 15 [1,3,0,13,0,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step103301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103302⟩, True.intro⟩, step103303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103304⟩, True.intro⟩, step103305⟩, True.intro⟩, step103306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66229 : Forces 17 181 14 [1,3,0,13,0,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82392
  decide +kernel

theorem step66230 : Forces 17 181 14 [1,3,0,0,13,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(218,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(88,p 0x2141ac427ad464c4a05a4e29261492913c718838c2),(218,p 0x2141ac427ad464c4a05a4e292614929134618830c2),(175,p 0x10a0d619316a2e5250292712930d2c418820c2),(524,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66231 : Forces 17 181 14 [1,3,0,0,0,8,12,11,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step66232 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step66233 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step45517 : Forces 17 181 13 [1,3,0,0,0,8,12,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66228⟩, step66229⟩, step66230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66231⟩, True.intro⟩, step66232⟩, True.intro⟩, step66233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45518 : Forces 17 181 13 [1,3,0,0,0,8,0,11,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 769 [(7,p 0x42835884f5a86ad231682e51cc54f34618830c2),(9,p 0x42835874d5a862d231682a51cc44f34618830c2),(3,p 0x42835874d5a862d231682a51cc44d34618830c2),(31,p 0x4283586cd5a862d231682a51cc44d34518828c2),(1,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(22,p 0x4283586cc5a862d22d682a51cc3cd2c518828c2),(8,p 0x1ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step45519 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10000 [(56,p 0x42835841ab20d51931282e59cc4d134618830c2),(55,p 0x42835841ab1ed51931282e51cc4d134618830c2),(389,p 0x42835841ab1ed51931282e51cc45134618830c2),(111,p 0x42835841ab1ad51931282e51cc44f34618830c2),(222,p 0xe9ad61729282241cc34b24418820c2),(334,p 0x6b5a29292239cc3491c318818c2),(111,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step45520 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step24481 : Forces 17 181 12 [1,3,0,0,0,8,0,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step45513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45514⟩, step45515⟩, step45516⟩, True.intro⟩, step45517⟩, True.intro⟩, step45518⟩, True.intro⟩, step45519⟩, True.intro⟩, step45520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45521 : Forces 17 181 13 [1,3,0,0,0,8,0,0,11,6,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step45522 : Forces 17 181 13 [1,3,12,0,0,8,0,0,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step45523 : Forces 17 181 13 [1,3,0,12,0,8,0,0,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 147 [(1,p 0x4283588505a872d26592ce62a41483c718838c2),(1,p 0x42835884e5a862d265728e622394834618830c2),(1,p 0x42835874d5a862d265528e622394834618830c2),(4,p 0x42835874d5a862d25d528e622394834618830c2),(10,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step45524 : Forces 17 181 13 [1,3,0,0,12,8,0,0,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(93,p 0x4283588505a872d265728e61472913c718830c2),(279,p 0x42835884e5a86ad265728e614728f34618830c2),(186,p 0x42835874d5a862d25d528e610728f34618830c2),(186,p 0x4283586cc5a862d25d524e610728f34518828c2),(186,p 0x6b5a2d6b2278e73091c318818c2),(233,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step66234 : Forces 17 181 14 [1,3,0,0,0,8,12,0,11,6,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step66235 : Forces 17 181 14 [1,3,13,0,0,8,12,0,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66236 : Forces 17 181 14 [1,3,0,13,0,8,12,0,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 10006 [(108,p 0x2141ac4282d4396932620e2d062a41483c718838c2),(322,p 0x2141ac3a6ad431692e520e290622394834618830c2),(753,p 0x2139ac3262d431692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step66237 : Forces 17 181 14 [1,3,0,0,13,8,12,0,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(142,p 0x2141ac4282d4416936620e2d061482933c718838c2),(142,p 0x2141ac4282d4396932620e2d061482933c718838c2),(425,p 0x2141ac3662d431692a520e250610828f2c518828c2),(639,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step66238 : Forces 17 181 14 [1,3,0,0,0,8,12,13,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step66239 : Forces 17 181 14 [1,3,0,0,0,8,12,0,11,6,13,10,0,9,5,2] [] Required := by
  refine priced 10007 [(417,p 0x2141ac20d5906a883526cc41c620c5533c718838c2),(1250,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step66240 : Forces 17 181 14 [1,3,0,0,0,8,12,0,11,6,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step45525 : Forces 17 181 13 [1,3,0,0,0,8,12,0,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step66234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66235⟩, step66236⟩, step66237⟩, True.intro⟩, True.intro⟩, step66238⟩, True.intro⟩, True.intro⟩, step66239⟩, True.intro⟩, step66240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45526 : Forces 17 181 13 [1,3,0,0,0,8,0,12,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 769 [(7,p 0x42835884f5a86ad231682e51cc54f34618830c2),(9,p 0x42835874d5a862d231682a51cc44f34618830c2),(3,p 0x42835874d5a862d231682a51cc44d34618830c2),(31,p 0x4283586cd5a862d231682a51cc44d34518828c2),(1,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(22,p 0x4283586cc5a862d22d682a51cc3cd2c518828c2),(8,p 0x1ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step45527 : Forces 17 181 13 [1,3,0,0,0,8,0,0,11,6,12,10,0,9,5,2] [] Required := by
  refine priced 9999 [(267,p 0x42835841ab20d5106a4db261cc5513c718838c2),(266,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(934,p 0x35ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step45528 : Forces 17 181 13 [1,3,0,0,0,8,0,0,11,6,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step24482 : Forces 17 181 12 [1,3,0,0,0,8,0,0,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step45521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45522⟩, step45523⟩, step45524⟩, True.intro⟩, step45525⟩, step45526⟩, True.intro⟩, True.intro⟩, step45527⟩, True.intro⟩, step45528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24483 : Forces 17 181 12 [1,3,0,0,0,8,0,0,0,6,11,10,0,9,5,2] [] Required := by
  refine priced 9998 [(284,p 0x8506b0835641aa32cae51cc4d134618830c2),(71,p 0x8506b0835641aa32cae51cc45134618830c2),(283,p 0x8506b0835635aa32cae51cc44f34618830c2),(284,p 0x35ad2a8a239cc3491c318818c2),(355,p 0x35ad2a89e39cc2c91c318818c2),(141,p 0x9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step24484 : Forces 17 181 12 [1,3,0,0,0,8,0,0,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10051 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step24476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24477⟩, step24478⟩, step24479⟩, True.intro⟩, step24480⟩, step24481⟩, step24482⟩, True.intro⟩, step24483⟩, True.intro⟩, step24484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10052 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861416a36bae51cc4d134618830c2),(741,p 0x7592d6a2eaa241cc3cd24418820c2),(370,p 0x6d72d6a2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3618 : Forces 17 181 10 [1,3,0,0,0,0,8,0,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x861861356a32c9683954cf34618830c2),(4,p 0x861861356a32b96839544f34618830c2),(12,p 0x86185d356a32b94839344f34518828c2),(8,p 0x8616d9316a2ea9283913cb24418820c2),(4,p 0x85b6592d6a2a890838f3491c318818c2),(2,p 0x85b64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step10053 : Forces 17 181 11 [1,3,9,0,0,0,8,0,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c309ab51964b41caa678c41862083102),(4,p 0x430c309ab5195cb41caa278c41862083102),(12,p 0x430c2e9ab5195ca41c9a278c41852082902),(8,p 0x430b6c98b51754941c89e58841842082102),(4,p 0x42db2c96b51544841c79a2108),(2,p 0x42db25ad64c84206962108)] ?_
  decide +kernel

theorem step10054 : Forces 17 181 11 [1,3,9,10,0,0,8,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(735,p 0x2186174d5a8cae520e4d11ca40c51852882942),(294,p 0x430b6c98b51754941c89e2948),(295,p 0x10b6cb25ad455121071e314a),(147,p 0x36cae5ad455121071e294a)] ?_
  decide +kernel

end Pure17L181
