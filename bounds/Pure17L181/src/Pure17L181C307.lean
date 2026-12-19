import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38246 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,0,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629265728e626394834618830c2),(4,p 0x8506b10b662925d728e622394834618830c2),(12,p 0x8506b0eb662925d524e622394834518828c2),(8,p 0x84d6b0cb25a9255320e61e294824418820c2),(4,p 0x35ad32b94a491447398314a1c318818c2),(2,p 0x35ad2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step38247 : Forces 17 181 13 [1,3,12,11,0,6,0,0,8,0,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step38248 : Forces 17 181 13 [1,3,0,11,12,6,0,0,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x428358861354932b96730a39441c83c718838c2),(14006,p 0x42835885b314932b94730939439c834618830c2),(16807,p 0x42835885b314932a94730839439c834618830c2),(8403,p 0x42835885b31492ea94730839439c834618830c2),(11205,p 0x4283587db31492ea94730839439c834618830c2),(2801,p 0x213dac32c96a4954c939839ca24418820c2),(1400,p 0x2139ac32c96a4954c839839ca24418820c2),(30813,p 0x2135ac32c96a4954c839839ca24418820c2),(4201,p 0xf9ad6195ca5249a241cc24318818c2),(4202,p 0x1ad69754a52489e39cc1c318818c2),(9804,p 0x6b5a5ca52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step61067 : Forces 17 181 14 [1,3,0,11,0,6,12,0,8,0,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61068 : Forces 17 181 14 [1,3,13,11,0,6,12,0,8,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61069 : Forces 17 181 14 [1,3,0,11,13,6,12,0,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4309aa499310716830941442083c718838c2),(41,p 0x10a0d62174c524c96838a4184a0a34618830c2),(16,p 0x10a0d62174c524c96838a418420a34618830c2),(106,p 0x10a0d62174c524c94838a418420a34618830c2),(58,p 0x10a0d6216cc524c94838a418420a34618830c2),(90,p 0x10a0d61f6cc524c94838a418420a34618830c2),(16,p 0x10a0d61f6cc524c94838a418420a34518828c2),(344,p 0x10a0d61b64c524a948389418420a2c518828c2),(24,p 0x8506b0db2629254a41c4a0c2c418820c2),(115,p 0x366b58657294926420e24318818c2),(24,p 0x6b5a655294922420e24318818c2),(33,p 0x6b5a655294922420e1c318818c2),(25,p 0x19294a22420e1c318818c2),(90,p 0x5ca52842101c318818c2)] ?_
  decide +kernel

theorem step61070 : Forces 17 181 14 [1,3,0,11,0,6,12,13,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(161,p 0x2141ac42d98a48c5205a8e2d462641483c618830c2),(162,p 0x2141ac42d98a48c520528e29462641483c618830c2),(483,p 0x84f6b0cb25a9229481e314824418820c2),(484,p 0x84d6b0cb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step97267 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,13,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97268 : Forces 17 181 16 [1,3,15,11,0,6,12,0,8,13,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step97269 : Forces 17 181 16 [1,3,0,11,15,6,12,0,8,13,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step97270 : Forces 17 181 16 [1,3,0,11,0,6,12,15,8,13,0,10,0,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835874d5a862d22d6822394834518828c2),(1,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step151700 : Forces 17 181 18 [1,3,0,11,0,6,12,0,8,13,15,10,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151701 : Forces 17 181 18 [1,3,17,11,0,6,12,0,8,13,15,10,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 28 ?_
  decide +kernel

theorem step151702 : Forces 17 181 18 [1,3,0,11,17,6,12,0,8,13,15,10,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 28 ?_
  decide +kernel

theorem step151703 : Forces 17 181 18 [1,3,0,11,0,6,12,17,8,13,15,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step151704 : Forces 17 181 18 [1,3,0,11,0,6,12,0,8,13,15,10,17,9,5,2] [] Required := by
  refine collision 8 11 11 14 36 ?_
  decide +kernel

theorem step122636 : Forces 17 181 17 [1,3,0,11,0,6,12,0,8,13,15,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step151700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151701⟩, True.intro⟩, step151702⟩, True.intro⟩, True.intro⟩, step151703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97271 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,13,15,10,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step122636
  decide +kernel

theorem step97272 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,13,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step77766 : Forces 17 181 15 [1,3,0,11,0,6,12,0,8,13,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97268⟩, True.intro⟩, step97269⟩, True.intro⟩, True.intro⟩, step97270⟩, True.intro⟩, True.intro⟩, step97271⟩, True.intro⟩, step97272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61071 : Forces 17 181 14 [1,3,0,11,0,6,12,0,8,13,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77766
  decide +kernel

theorem step97273 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,0,13,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97274 : Forces 17 181 16 [1,3,15,11,0,6,12,0,8,0,13,10,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step97275 : Forces 17 181 16 [1,3,0,11,15,6,12,0,8,0,13,10,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step97276 : Forces 17 181 16 [1,3,0,11,0,6,12,15,8,0,13,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step97277 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,15,13,10,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step97278 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,0,13,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77767 : Forces 17 181 15 [1,3,0,11,0,6,12,0,8,0,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97274⟩, True.intro⟩, step97275⟩, True.intro⟩, True.intro⟩, step97276⟩, True.intro⟩, step97277⟩, True.intro⟩, True.intro⟩, step97278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61072 : Forces 17 181 14 [1,3,0,11,0,6,12,0,8,0,13,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77767
  decide +kernel

theorem step61073 : Forces 17 181 14 [1,3,0,11,0,6,12,0,8,0,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step38249 : Forces 17 181 13 [1,3,0,11,0,6,12,0,8,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61068⟩, True.intro⟩, step61069⟩, True.intro⟩, True.intro⟩, step61070⟩, True.intro⟩, step61071⟩, step61072⟩, True.intro⟩, step61073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38250 : Forces 17 181 13 [1,3,0,11,0,6,0,12,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 73 [(1,p 0x42835885b314918a41728e62641483c618830c2),(2,p 0x42835885b314918a41728e626394834618830c2),(1,p 0x42835885b314918a41528e626394834618830c2),(3,p 0x4273586592d4914a41320e61a314824418820c2),(1,p 0x3a6b58657294914a41120e61a294824418820c2)] ?_
  decide +kernel

theorem step61074 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,12,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61075 : Forces 17 181 14 [1,3,13,11,0,6,0,0,8,12,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61076 : Forces 17 181 14 [1,3,0,11,13,6,0,0,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2141ac4282d4356932b96730a39441c83c718838c2),(14006,p 0x2141ac426ad4316932b94730939439c834618830c2),(16807,p 0x2141ac426ad4316932a94730839439c834618830c2),(8403,p 0x2141ac426ad431692ea94730839439c834618830c2),(11205,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(2801,p 0x109ed619316a16b4954c939839ca24418820c2),(1400,p 0x109cd619316a16b4954c839839ca24418820c2),(30813,p 0x109ad619316a16b4954c839839ca24418820c2),(4201,p 0x3e6b5864b5a89a241cc24318818c2),(14006,p 0x1ad68b5ac89e39cc1c318818c2)] ?_
  decide +kernel

theorem step97279 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,12,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97280 : Forces 17 181 16 [1,3,15,11,0,6,13,0,8,12,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step97281 : Forces 17 181 16 [1,3,0,11,15,6,13,0,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 61 [(1,p 0x10a0d621356a18b4972d0714830941442083c618830c2),(3,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(1,p 0x8506b0d98b50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step97282 : Forces 17 181 16 [1,3,0,11,0,6,13,15,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835874d5a862d22d6822394834518828c2),(1,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step151705 : Forces 17 181 18 [1,3,0,11,0,6,13,0,8,12,15,10,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151706 : Forces 17 181 18 [1,3,17,11,0,6,13,0,8,12,15,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step151707 : Forces 17 181 18 [1,3,0,11,17,6,13,0,8,12,15,10,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(371,p 0x2141ac20d58d6a8b94838a4184a0a34618830c2),(370,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step151708 : Forces 17 181 18 [1,3,0,11,0,6,13,17,8,12,15,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step151709 : Forces 17 181 18 [1,3,0,11,0,6,13,0,8,12,15,10,17,9,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step122637 : Forces 17 181 17 [1,3,0,11,0,6,13,0,8,12,15,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step151705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151706⟩, True.intro⟩, step151707⟩, True.intro⟩, True.intro⟩, step151708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97283 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,12,15,10,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step122637
  decide +kernel

theorem step97284 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,12,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step77768 : Forces 17 181 15 [1,3,0,11,0,6,13,0,8,12,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97280⟩, True.intro⟩, step97281⟩, True.intro⟩, True.intro⟩, step97282⟩, True.intro⟩, True.intro⟩, step97283⟩, True.intro⟩, step97284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61077 : Forces 17 181 14 [1,3,0,11,0,6,13,0,8,12,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77768
  decide +kernel

theorem step61078 : Forces 17 181 14 [1,3,0,11,0,6,0,13,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(331,p 0x2141ac426ad4316918b41728e626394834618830c2),(166,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(221,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(55,p 0x10a0d61b316a18b49524e61e31482c418820c2),(277,p 0x109ad619316a16b49320e61e294824418820c2)] ?_
  decide +kernel

theorem step61079 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,12,13,10,0,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d6106ac6b5465528e622394834618830c2),(555,p 0x426b5855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step61080 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,12,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step38251 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,12,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61075⟩, True.intro⟩, step61076⟩, True.intro⟩, step61077⟩, step61078⟩, True.intro⟩, True.intro⟩, step61079⟩, True.intro⟩, step61080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61081 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,0,12,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step61082 : Forces 17 181 14 [1,3,13,11,0,6,0,0,8,0,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61083 : Forces 17 181 14 [1,3,0,11,13,6,0,0,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2141ac20d5a1354932b96730a39441c83c718838c2),(14006,p 0x2141ac20d59b314932b94730939439c834618830c2),(16807,p 0x2141ac20d59b314932a94730839439c834618830c2),(8403,p 0x2141ac20d59b31492ea94730839439c834618830c2),(11205,p 0x2141ac1ed59b31492ea94730839439c834618830c2),(2801,p 0x84f6b0c96a4954c939839ca24418820c2),(1400,p 0x84e6b0c96a4954c839839ca24418820c2),(30813,p 0x84d6b0c96a4954c839839ca24418820c2),(4201,p 0x3e6b585ca5249a241cc24318818c2),(4202,p 0x6b5a54a52489e39cc1c318818c2),(9804,p 0x1ad68a52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step97285 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,0,12,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97286 : Forces 17 181 16 [1,3,15,11,0,6,13,0,8,0,12,10,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step97287 : Forces 17 181 16 [1,3,0,11,15,6,13,0,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step97288 : Forces 17 181 16 [1,3,0,11,0,6,13,15,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(483,p 0x42735835ab325a9229481e314824418820c2),(484,p 0x2135ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step151710 : Forces 17 181 18 [1,3,0,11,0,6,13,0,8,15,12,10,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170815 : Forces 17 181 19 [1,3,17,11,0,6,13,0,8,15,12,10,0,9,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step170816 : Forces 17 181 19 [1,3,17,11,18,6,13,0,8,15,12,10,0,9,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step170817 : Forces 17 181 19 [1,3,17,11,0,6,13,18,8,15,12,10,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step170818 : Forces 17 181 19 [1,3,17,11,0,6,13,0,8,15,12,10,18,9,5,2] [] Required := by
  refine collision 0 4 12 15 32 ?_
  decide +kernel

theorem step151711 : Forces 17 181 18 [1,3,17,11,0,6,13,0,8,15,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step170815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170816⟩, True.intro⟩, True.intro⟩, step170817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151712 : Forces 17 181 18 [1,3,0,11,17,6,13,0,8,15,12,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step151713 : Forces 17 181 18 [1,3,0,11,0,6,13,17,8,15,12,10,0,9,5,2] [] Required := by
  refine priced 9996 [(444,p 0x8506b0835635aa26394834618830c2),(667,p 0x2139ac1e314824418820c2),(222,p 0xd6b4314a1c318818c2)] ?_
  decide +kernel

theorem step151714 : Forces 17 181 18 [1,3,0,11,0,6,13,0,8,15,12,10,17,9,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step122638 : Forces 17 181 17 [1,3,0,11,0,6,13,0,8,15,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step151710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151711⟩, True.intro⟩, step151712⟩, True.intro⟩, True.intro⟩, step151713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97289 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,15,12,10,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step122638
  decide +kernel

theorem step97290 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,0,12,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77769 : Forces 17 181 15 [1,3,0,11,0,6,13,0,8,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97286⟩, True.intro⟩, step97287⟩, True.intro⟩, True.intro⟩, step97288⟩, True.intro⟩, step97289⟩, True.intro⟩, True.intro⟩, step97290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61084 : Forces 17 181 14 [1,3,0,11,0,6,13,0,8,0,12,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77769
  decide +kernel

theorem step61085 : Forces 17 181 14 [1,3,0,11,0,6,0,13,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 9998 [(569,p 0x2141ac20d59b314918a41728e626394834618830c2),(81,p 0x2141ac20d59b314918a41528e622394834618830c2),(177,p 0x2139ac1ad5992d4914a41324e61a314824418820c2),(40,p 0x7cd6b0b94a49320e61a294824418820c2),(149,p 0x35ad2e5292447398294a24418820c2)] ?_
  decide +kernel

theorem step61086 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,13,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d6106ac6b5465528e622394834618830c2),(555,p 0x426b5855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step61087 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,0,12,10,13,9,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step38252 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61082⟩, True.intro⟩, step61083⟩, True.intro⟩, step61084⟩, step61085⟩, True.intro⟩, step61086⟩, True.intro⟩, True.intro⟩, step61087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38253 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,0,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629265728e626394834618830c2),(4,p 0x10b662925d728e622394834618830c2),(12,p 0xeb662925d524e622394834518828c2),(8,p 0xcb25a9255320e61e294824418820c2),(4,p 0x32b94a491447398314a1c318818c2),(2,p 0x2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step19293 : Forces 17 181 12 [1,3,0,11,0,6,0,0,8,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38247⟩, True.intro⟩, step38248⟩, True.intro⟩, step38249⟩, step38250⟩, True.intro⟩, step38251⟩, step38252⟩, True.intro⟩, step38253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19294 : Forces 17 181 12 [1,3,0,0,11,6,0,0,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10b6629265728e612728f34618830c2),(1,p 0x8506b0eb662925d524e610728f34518828c2),(1,p 0x6b5a5d529492278e73091c318818c2)] ?_
  decide +kernel

theorem step38254 : Forces 17 181 13 [1,3,0,0,0,6,11,0,8,0,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step38255 : Forces 17 181 13 [1,3,12,0,0,6,11,0,8,0,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step61088 : Forces 17 181 14 [1,3,0,12,0,6,11,0,8,0,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61089 : Forces 17 181 14 [1,3,13,12,0,6,11,0,8,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61090 : Forces 17 181 14 [1,3,0,12,13,6,11,0,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4309aa499310716830941442083c718838c2),(41,p 0x10a0d62174c524c96838a4184a0a34618830c2),(16,p 0x10a0d62174c524c96838a418420a34618830c2),(106,p 0x10a0d62174c524c94838a418420a34618830c2),(58,p 0x10a0d6216cc524c94838a418420a34618830c2),(90,p 0x10a0d61f6cc524c94838a418420a34618830c2),(16,p 0x10a0d61f6cc524c94838a418420a34518828c2),(344,p 0x10a0d61b64c524a948389418420a2c518828c2),(24,p 0x8506b0db2629254a41c4a0c2c418820c2),(115,p 0x366b58657294926420e24318818c2),(24,p 0x6b5a655294922420e24318818c2),(33,p 0x6b5a655294922420e1c318818c2),(25,p 0x19294a22420e1c318818c2),(90,p 0x5ca52842101c318818c2)] ?_
  decide +kernel

theorem step61091 : Forces 17 181 14 [1,3,0,12,0,6,11,13,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(161,p 0x2141ac42d98a48c5205a8e2d462641483c618830c2),(162,p 0x2141ac42d98a48c520528e29462641483c618830c2),(483,p 0x84f6b0cb25a9229481e314824418820c2),(484,p 0x84d6b0cb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step97291 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,13,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97292 : Forces 17 181 16 [1,3,15,12,0,6,11,0,8,13,0,10,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step97293 : Forces 17 181 16 [1,3,0,12,15,6,11,0,8,13,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step97294 : Forces 17 181 16 [1,3,0,12,0,6,11,15,8,13,0,10,0,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d691e394824418820c2)] ?_
  decide +kernel

theorem step170819 : Forces 17 181 19 [1,3,0,12,0,6,11,0,8,13,15,10,0,9,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170820 : Forces 17 181 19 [1,3,18,12,0,6,11,0,8,13,15,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step170821 : Forces 17 181 19 [1,3,0,12,18,6,11,0,8,13,15,10,0,9,5,2] [] Required := by
  refine collision 3 6 8 11 36 ?_
  decide +kernel

theorem step170822 : Forces 17 181 19 [1,3,0,12,0,6,11,18,8,13,15,10,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106ac735435a92641483c718838c2),(3,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step170823 : Forces 17 181 19 [1,3,0,12,0,6,11,0,8,13,15,10,18,9,5,2] [] Required := by
  refine collision 9 11 11 13 28 ?_
  decide +kernel

theorem step151715 : Forces 17 181 18 [1,3,0,12,0,6,11,0,8,13,15,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step170819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170820⟩, True.intro⟩, step170821⟩, True.intro⟩, True.intro⟩, step170822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122639 : Forces 17 181 17 [1,3,0,12,0,6,11,0,8,13,15,10,0,9,5,2] [] Required := by
  refine advance 5 7 ?_ step151715
  decide +kernel

theorem step97295 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,13,15,10,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step122639
  decide +kernel

theorem step97296 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,13,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step77770 : Forces 17 181 15 [1,3,0,12,0,6,11,0,8,13,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97292⟩, True.intro⟩, step97293⟩, True.intro⟩, True.intro⟩, step97294⟩, True.intro⟩, True.intro⟩, step97295⟩, True.intro⟩, step97296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61092 : Forces 17 181 14 [1,3,0,12,0,6,11,0,8,13,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77770
  decide +kernel

theorem step97297 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,0,13,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97298 : Forces 17 181 16 [1,3,15,12,0,6,11,0,8,0,13,10,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step97299 : Forces 17 181 16 [1,3,0,12,15,6,11,0,8,0,13,10,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step97300 : Forces 17 181 16 [1,3,0,12,0,6,11,15,8,0,13,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step97301 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,15,13,10,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step97302 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,0,13,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77771 : Forces 17 181 15 [1,3,0,12,0,6,11,0,8,0,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97298⟩, True.intro⟩, step97299⟩, True.intro⟩, True.intro⟩, step97300⟩, True.intro⟩, step97301⟩, True.intro⟩, True.intro⟩, step97302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61093 : Forces 17 181 14 [1,3,0,12,0,6,11,0,8,0,13,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77771
  decide +kernel

theorem step61094 : Forces 17 181 14 [1,3,0,12,0,6,11,0,8,0,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step38256 : Forces 17 181 13 [1,3,0,12,0,6,11,0,8,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61089⟩, True.intro⟩, step61090⟩, True.intro⟩, True.intro⟩, step61091⟩, True.intro⟩, step61092⟩, step61093⟩, True.intro⟩, step61094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38257 : Forces 17 181 13 [1,3,0,0,12,6,11,0,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835885b3149325a0e290612828f34618830c2),(1,p 0x42835875b31492e520e250610828f34518828c2),(1,p 0x6b5a5d529491084091c318818c2)] ?_
  decide +kernel

theorem step38258 : Forces 17 181 13 [1,3,0,0,0,6,11,12,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835885b314918a40b51c528c4cf34618830c2),(111,p 0x2141ac32c96a48a520528e44d24418820c2),(222,p 0x109ad61964b52452903cb24418820c2),(111,p 0x109ad6195ca52452903cb24418820c2),(222,p 0x35ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step61095 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,12,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61096 : Forces 17 181 14 [1,3,13,0,0,6,11,0,8,12,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step97303 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,12,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97304 : Forces 17 181 16 [1,3,15,13,0,6,11,0,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step97305 : Forces 17 181 16 [1,3,0,13,15,6,11,0,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 61 [(1,p 0x10a0d621356a18b4972d0714830941442083c618830c2),(3,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(1,p 0x8506b0d98b50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step97306 : Forces 17 181 16 [1,3,0,13,0,6,11,15,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d691e394824418820c2)] ?_
  decide +kernel

theorem step97307 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,12,15,10,0,9,5,2] [] Required := by
  refine priced 9997 [(98,p 0x10a0d6106ac835439a932620e31062a49483c718838c2),(392,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(196,p 0x2139ac2a4a0e25061e314824418820c2),(1471,p 0x18c6)] ?_
  decide +kernel

theorem step97308 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,12,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step77772 : Forces 17 181 15 [1,3,0,13,0,6,11,0,8,12,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97304⟩, True.intro⟩, step97305⟩, True.intro⟩, True.intro⟩, step97306⟩, True.intro⟩, True.intro⟩, step97307⟩, True.intro⟩, step97308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61097 : Forces 17 181 14 [1,3,0,13,0,6,11,0,8,12,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77772
  decide +kernel

theorem step61098 : Forces 17 181 14 [1,3,0,0,13,6,11,0,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac426ad43169325a0e290612828f34618830c2),(1,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(1,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step61099 : Forces 17 181 14 [1,3,0,0,0,6,11,13,8,12,0,10,0,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step61100 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,12,13,10,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x2141ac20d5906a8835264c41c620c4d13c718838c2),(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(7,p 0xd6b442102c91c318818c2),(6,p 0x2108)] ?_
  decide +kernel

theorem step61101 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,12,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step38259 : Forces 17 181 13 [1,3,0,0,0,6,11,0,8,12,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61096⟩, step61097⟩, step61098⟩, True.intro⟩, True.intro⟩, step61099⟩, True.intro⟩, True.intro⟩, step61100⟩, True.intro⟩, step61101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61102 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,0,12,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step61103 : Forces 17 181 14 [1,3,13,0,0,6,11,0,8,0,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step97309 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,0,12,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97310 : Forces 17 181 16 [1,3,15,13,0,6,11,0,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step97311 : Forces 17 181 16 [1,3,0,13,15,6,11,0,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step97312 : Forces 17 181 16 [1,3,0,13,0,6,11,15,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(483,p 0x42735835ab325a9229481e314824418820c2),(484,p 0x2135ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step97313 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,15,12,10,0,9,5,2] [] Required := by
  refine priced 9997 [(98,p 0x10a0d6106ac835439a932620e31062a49483c718838c2),(392,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(196,p 0x2139ac2a4a0e25061e314824418820c2),(1471,p 0x18c6)] ?_
  decide +kernel

theorem step97314 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,0,12,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77773 : Forces 17 181 15 [1,3,0,13,0,6,11,0,8,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97310⟩, True.intro⟩, step97311⟩, True.intro⟩, True.intro⟩, step97312⟩, True.intro⟩, step97313⟩, True.intro⟩, True.intro⟩, step97314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61104 : Forces 17 181 14 [1,3,0,13,0,6,11,0,8,0,12,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77773
  decide +kernel

theorem step61105 : Forces 17 181 14 [1,3,0,0,13,6,11,0,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 10001 [(81,p 0x2141ac20d5a13949325a0e29061482913c718838c2),(20,p 0x2141ac20d59b3149325a0e29061282913c718838c2),(296,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(21,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(289,p 0x2141ac20d59b31492e520e250612828f34618830c2),(404,p 0x6b5a5ca52489083891c318818c2)] ?_
  decide +kernel

theorem step61106 : Forces 17 181 14 [1,3,0,0,0,6,11,13,8,0,12,10,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(1,p 0x426b5864b52452903cb24418820c2),(1,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step61107 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,13,12,10,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x2141ac20d5906a8835264c41c620c4d13c718838c2),(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(7,p 0xd6b442102c91c318818c2),(6,p 0x2108)] ?_
  decide +kernel

theorem step61108 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,0,12,10,13,9,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step38260 : Forces 17 181 13 [1,3,0,0,0,6,11,0,8,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61103⟩, step61104⟩, step61105⟩, True.intro⟩, True.intro⟩, step61106⟩, True.intro⟩, step61107⟩, True.intro⟩, True.intro⟩, step61108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38261 : Forces 17 181 13 [1,3,0,0,0,6,11,0,8,0,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step19295 : Forces 17 181 12 [1,3,0,0,0,6,11,0,8,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38255⟩, step38256⟩, step38257⟩, True.intro⟩, True.intro⟩, step38258⟩, True.intro⟩, step38259⟩, step38260⟩, True.intro⟩, step38261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19296 : Forces 17 181 12 [1,3,0,0,0,6,0,11,8,0,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(549,p 0x8506b10b6629231482e51cc4cf34618830c2),(29,p 0x8506b0db262922d482a51cc44f34618830c2),(116,p 0x8506b0cb25a9229482649cc3cd2c418820c2),(231,p 0x84e6b0cb25a9229482649cc34d24418820c2),(29,p 0x6b5a65729492239cc3491c318818c2),(144,p 0x1ad69754a52439ce2c91c318818c2),(116,p 0x6b5a5ca52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step38262 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,11,0,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38263 : Forces 17 181 13 [1,3,12,0,0,6,0,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step61109 : Forces 17 181 14 [1,3,0,12,0,6,0,0,8,11,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61110 : Forces 17 181 14 [1,3,13,12,0,6,0,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61111 : Forces 17 181 14 [1,3,0,12,13,6,0,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61112 : Forces 17 181 14 [1,3,0,12,0,6,13,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step61113 : Forces 17 181 14 [1,3,0,12,0,6,0,13,8,11,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(331,p 0x2141ac426ad4316918b41728e626394834618830c2),(166,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(221,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(55,p 0x10a0d61b316a18b49524e61e31482c418820c2),(277,p 0x109ad619316a16b49320e61e294824418820c2)] ?_
  decide +kernel

theorem step61114 : Forces 17 181 14 [1,3,0,12,0,6,0,0,8,11,13,10,0,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d6106ac6b5465528e622394834618830c2),(555,p 0x426b5855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step61115 : Forces 17 181 14 [1,3,0,12,0,6,0,0,8,11,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step38264 : Forces 17 181 13 [1,3,0,12,0,6,0,0,8,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61110⟩, True.intro⟩, step61111⟩, True.intro⟩, step61112⟩, step61113⟩, True.intro⟩, True.intro⟩, step61114⟩, True.intro⟩, step61115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38265 : Forces 17 181 13 [1,3,0,0,12,6,0,0,8,11,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step61116 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,11,0,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61117 : Forces 17 181 14 [1,3,13,0,0,6,12,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step97315 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,11,0,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97316 : Forces 17 181 16 [1,3,15,13,0,6,12,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step97317 : Forces 17 181 16 [1,3,0,13,15,6,12,0,8,11,0,10,0,9,5,2] [] Required := by
  refine priced 61 [(1,p 0x10a0d621356a18b4972d0714830941442083c618830c2),(3,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(1,p 0x8506b0d98b50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step97318 : Forces 17 181 16 [1,3,0,13,0,6,12,15,8,11,0,10,0,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d691e394824418820c2)] ?_
  decide +kernel

theorem step97319 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,11,15,10,0,9,5,2] [] Required := by
  refine priced 5002 [(230,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(115,p 0x2139ac2a4a0e25061e314824418820c2),(172,p 0x1ad688420294a1c318818c2),(115,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step97320 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,11,0,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step77774 : Forces 17 181 15 [1,3,0,13,0,6,12,0,8,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97316⟩, True.intro⟩, step97317⟩, True.intro⟩, True.intro⟩, step97318⟩, True.intro⟩, True.intro⟩, step97319⟩, True.intro⟩, step97320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61118 : Forces 17 181 14 [1,3,0,13,0,6,12,0,8,11,0,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77774
  decide +kernel

theorem step61119 : Forces 17 181 14 [1,3,0,0,13,6,12,0,8,11,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61120 : Forces 17 181 14 [1,3,0,0,0,6,12,13,8,11,0,10,0,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step61121 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,11,13,10,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x2141ac20d5906a8835264c41c620c4d13c718838c2),(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(7,p 0xd6b442102c91c318818c2),(6,p 0x2108)] ?_
  decide +kernel

theorem step61122 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,11,0,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step38266 : Forces 17 181 13 [1,3,0,0,0,6,12,0,8,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61117⟩, step61118⟩, step61119⟩, True.intro⟩, True.intro⟩, step61120⟩, True.intro⟩, True.intro⟩, step61121⟩, True.intro⟩, step61122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38267 : Forces 17 181 13 [1,3,0,0,0,6,0,12,8,11,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(288,p 0x42835884d5a862d231682e51cc4cf34618830c2),(124,p 0x4283587cd5a862d231682a51cc4cf34618830c2),(123,p 0x42835874d5a862d231682a51cc44d34618830c2),(206,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(247,p 0x2139ac3262d42d692641cc34b24418820c2),(82,p 0x1ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38268 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,11,12,10,0,9,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step38269 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,11,0,10,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19297 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38263⟩, step38264⟩, step38265⟩, True.intro⟩, step38266⟩, step38267⟩, True.intro⟩, True.intro⟩, step38268⟩, True.intro⟩, step38269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
