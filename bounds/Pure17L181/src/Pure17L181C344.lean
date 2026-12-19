import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20083 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,10,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4cae51cc4cf34618830c2),(4,p 0x10c309ab50c5a4bae51cc44f34618830c2),(12,p 0x10c2e9ab50c5a4baa49cc44f34518828c2),(8,p 0x10b6c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6d964b5a88a239cc3491c318818c2),(2,p 0x6d92d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20084 : Forces 17 181 12 [1,3,11,0,0,6,0,0,9,10,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step39189 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,10,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e626394834618830c2),(4,p 0x86184d5a862d25d728e622394834618830c2),(12,p 0x86174d5a862d25d524e622394834518828c2),(8,p 0x85b64c5a85ad255320e61e294824418820c2),(4,p 0xdb2c96b511447398314a1c318818c2),(2,p 0xdb25ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step39190 : Forces 17 181 13 [1,3,12,11,0,6,0,0,9,10,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step39191 : Forces 17 181 13 [1,3,0,11,12,6,0,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x430c282d4356932b96730a39441c83c718838c2),(14006,p 0x430c26ad4316932b94730939439c834618830c2),(16807,p 0x430c26ad4316932a94730839439c834618830c2),(8403,p 0x430c26ad431692ea94730839439c834618830c2),(11205,p 0x430be6ad431692ea94730839439c834618830c2),(2801,p 0x217d9316a16b4954c939839ca24418820c2),(1400,p 0x21759316a16b4954c839839ca24418820c2),(30813,p 0x216d9316a16b4954c839839ca24418820c2),(4201,p 0x7db64b5a89a241cc24318818c2),(14006,p 0x1b64b5ac89e39cc1c318818c2)] ?_
  decide +kernel

theorem step39192 : Forces 17 181 13 [1,3,0,11,0,6,12,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 9997 [(196,p 0x430c272d43569325a0e2d062641483c718838c2),(98,p 0x430c26ad431692e520e290622394834618830c2),(98,p 0x430ba6ad431692e520e290622394834618830c2),(784,p 0x42eb262d42d692a4a0e21061e314824418820c2),(589,p 0x325ad6)] ?_
  decide +kernel

theorem step39193 : Forces 17 181 13 [1,3,0,11,0,6,0,12,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(459,p 0x430c26ad4316918b41728e626394834618830c2),(97,p 0x430b662d4316916b41528e626394834618830c2),(72,p 0x21759316a16b49320e61e314824418820c2),(386,p 0x21759316a16b49320e61a314824418820c2),(73,p 0x216d9316a16b49320e61a294824418820c2),(48,p 0x36cb25ad4447398314a1c318818c2)] ?_
  decide +kernel

theorem step39194 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,10,12,0,0,8,5,2] [] Required := by
  refine priced 10001 [(145,p 0x430a0c59062873126572ce62641483c718838c2),(290,p 0x430a0c58d628631265728e622394834618830c2),(290,p 0x42d98c58c628631255320e61e314824418820c2),(434,p 0x216cc62c631455120e61e314824418820c2)] ?_
  decide +kernel

theorem step78160 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,10,0,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78161 : Forces 17 181 15 [1,3,14,11,0,6,0,0,9,10,0,12,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78162 : Forces 17 181 15 [1,3,0,11,14,6,0,0,9,10,0,12,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2141ac4282d4356932b96730a39441c83c718838c2),(14006,p 0x2141ac426ad4316932b94730939439c834618830c2),(16807,p 0x2141ac426ad4316932a94730839439c834618830c2),(8403,p 0x2141ac426ad431692ea94730839439c834618830c2),(11205,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(2801,p 0x109ed619316a16b4954c939839ca24418820c2),(1400,p 0x109cd619316a16b4954c839839ca24418820c2),(30813,p 0x109ad619316a16b4954c839839ca24418820c2),(4201,p 0x3e6b5864b5a89a241cc24318818c2),(14006,p 0x1ad68b5ac89e39cc1c318818c2)] ?_
  decide +kernel

theorem step78163 : Forces 17 181 15 [1,3,0,11,0,6,14,0,9,10,0,12,0,8,5,2] [] Required := by
  refine priced 10001 [(60,p 0x2141ac4282d4396932620e2d062a49483c718838c2),(59,p 0x2141ac4282d43569325a0e2d062641483c718838c2),(298,p 0x2141ac3a6ad431692e520e290622394834618830c2),(773,p 0x2139ac3262d42d692a4a0e21061e314824418820c2),(774,p 0x5ad6)] ?_
  decide +kernel

theorem step78164 : Forces 17 181 15 [1,3,0,11,0,6,0,14,9,10,0,12,0,8,5,2] [] Required := by
  refine priced 10002 [(323,p 0x2141ac426ad4316918b41728e626394834618830c2),(201,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(81,p 0x2141ac3662d4316916b41528e622394834518828c2),(40,p 0x109cd619316a16b49324e61e314824418820c2),(403,p 0x109cd619316a16b49320e61a314824418820c2),(41,p 0x109ad619316a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step78165 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,10,14,12,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78166 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,10,0,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61763 : Forces 17 181 14 [1,3,0,11,0,6,0,0,9,10,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step78160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78161⟩, True.intro⟩, step78162⟩, True.intro⟩, step78163⟩, step78164⟩, True.intro⟩, True.intro⟩, step78165⟩, True.intro⟩, step78166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39195 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,10,0,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61763
  decide +kernel

theorem step39196 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,10,0,0,12,8,5,2] [] Required := by
  refine priced 102 [(6,p 0x2184d5a862d25d728e622394834618830c2),(1,p 0x216cc5a85ad255324e61e314824418820c2),(2,p 0x1d64b5a85ad255324e61e314824418820c2),(1,p 0x1d64b5a85ad255320e61e314824418820c2),(1,p 0x1d64b5a85ad24d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step20085 : Forces 17 181 12 [1,3,0,11,0,6,0,0,9,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step39189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39190⟩, True.intro⟩, step39191⟩, True.intro⟩, step39192⟩, step39193⟩, True.intro⟩, True.intro⟩, step39194⟩, step39195⟩, step39196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20086 : Forces 17 181 12 [1,3,0,0,11,6,0,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 10004 [(115,p 0x8618505a872d26572ce61472933c718838c2),(46,p 0x86184f5a86ad265728e612728f34618830c2),(184,p 0x86184d5a862d265728e612728f34618830c2),(46,p 0x86184d5a862d25d528e612728f34618830c2),(299,p 0x86174d5a862d25d528e612728f34618830c2),(115,p 0x216d72d6a2678e73091c318818c2),(344,p 0x1b64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step20087 : Forces 17 181 12 [1,3,0,0,0,6,11,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 10006 [(133,p 0x8618505a872d264c41c5a0c5533c718838c2),(134,p 0x8618505a872d264b41c5a0c5513c718838c2),(800,p 0x85d64c5a85ad254941c420c3cd24418820c2),(400,p 0x1b64b5ac42103491c318818c2),(133,p 0x64b5ac2108)] ?_
  decide +kernel

theorem step20088 : Forces 17 181 12 [1,3,0,0,0,6,0,11,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(441,p 0x86184d5a862d231682e51cc4cf34618830c2),(101,p 0x86174d5a862d231682a51cc4cf34618830c2),(34,p 0x8616cc5a862d22d682a51cc44d2c418820c2),(407,p 0x42eb262d42d692641cc34d24418820c2),(136,p 0x1d6572d6a2239cc3491c318818c2),(135,p 0x6d92d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step20089 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,10,11,0,0,8,5,2] [] Required := by
  refine priced 10000 [(61,p 0x861418b20c50d624cae59cc4d13c718838c2),(333,p 0x861418b1cc50d624cae51cc4cf34618830c2),(30,p 0x861418b1ac50c624cae51cc4cf34618830c2),(515,p 0x42d98c58c628aa641cc3cd24418820c2),(152,p 0x42d98c58c628aa239cc3cd24418820c2),(242,p 0x1b64c62c89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step39197 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,10,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step39198 : Forces 17 181 13 [1,3,12,0,0,6,0,0,9,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78167 : Forces 17 181 15 [1,3,0,12,0,6,0,0,9,10,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step78168 : Forces 17 181 15 [1,3,14,12,0,6,0,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac426ad4316932a9473111ca40c51862883142),(1333,p 0x35ad16b5913c7398294a)] ?_
  decide +kernel

theorem step78169 : Forces 17 181 15 [1,3,0,12,14,6,0,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 9997 [(104,p 0x2141ac426ad4316932b94730939439c834618830c2),(521,p 0x2141ac426ad431692eb94730839439c834618830c2),(208,p 0x2141ac3662d431692ea94730839439c834618830c2),(104,p 0x39ce)] ?_
  decide +kernel

theorem step123028 : Forces 17 181 17 [1,3,0,12,0,6,14,0,9,10,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123029 : Forces 17 181 17 [1,3,16,12,0,6,14,0,9,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step123030 : Forces 17 181 17 [1,3,0,12,16,6,14,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10005 [(159,p 0x10a0d621396a1ab4992d0714830a41442083c718838c2),(476,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(159,p 0x8506b0d98b50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step123031 : Forces 17 181 17 [1,3,0,12,0,6,14,16,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x8506b109ab50c5a462d02d6726394834618830c2),(111,p 0x4283586cc5a862d22d6822394834618830c2),(778,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step151846 : Forces 17 181 18 [1,3,0,12,0,6,14,0,9,10,16,11,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151847 : Forces 17 181 18 [1,3,17,12,0,6,14,0,9,10,16,11,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step151848 : Forces 17 181 18 [1,3,0,12,17,6,14,0,9,10,16,11,0,8,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step151849 : Forces 17 181 18 [1,3,0,12,0,6,14,17,9,10,16,11,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step151850 : Forces 17 181 18 [1,3,0,12,0,6,14,0,9,10,16,11,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step123032 : Forces 17 181 17 [1,3,0,12,0,6,14,0,9,10,16,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step151846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151847⟩, True.intro⟩, step151848⟩, True.intro⟩, True.intro⟩, step151849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123033 : Forces 17 181 17 [1,3,0,12,0,6,14,0,9,10,0,11,16,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x4282d43569325a0e2d062a41483c718838c2),(14006,p 0x426ad43169325a0e290626394834618830c2),(16807,p 0x426ad4316932520e290622394834618830c2),(8403,p 0x426ad431692e520e290622394834618830c2),(11205,p 0x3e6ad431692e520e290622394834618830c2),(2801,p 0x3262d42d692a4a0e25061e314824418820c2),(1400,p 0x3262d42d692a4a0e21061e314824418820c2),(30813,p 0x3262d42d692a4a0e21061e294824418820c2),(4201,p 0x64b5a89908388418314a24318818c2),(4202,p 0x16b588420314a1c318818c2),(9804,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97937 : Forces 17 181 16 [1,3,0,12,0,6,14,0,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step123028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123029⟩, True.intro⟩, step123030⟩, True.intro⟩, True.intro⟩, step123031⟩, True.intro⟩, True.intro⟩, step123032⟩, True.intro⟩, step123033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78170 : Forces 17 181 15 [1,3,0,12,0,6,14,0,9,10,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97937
  decide +kernel

theorem step78171 : Forces 17 181 15 [1,3,0,12,0,6,0,14,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(323,p 0x2141ac426ad4316918b41728e626394834618830c2),(201,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(81,p 0x2141ac3662d4316916b41528e622394834518828c2),(40,p 0x109cd619316a16b49324e61e314824418820c2),(403,p 0x109cd619316a16b49320e61a314824418820c2),(41,p 0x109ad619316a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step78172 : Forces 17 181 15 [1,3,0,12,0,6,0,0,9,10,14,11,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d60f6ac6b5465528e622394834618830c2),(555,p 0x42735855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step78173 : Forces 17 181 15 [1,3,0,12,0,6,0,0,9,10,0,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61764 : Forces 17 181 14 [1,3,0,12,0,6,0,0,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step78167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78168⟩, True.intro⟩, step78169⟩, True.intro⟩, step78170⟩, step78171⟩, True.intro⟩, True.intro⟩, step78172⟩, True.intro⟩, step78173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39199 : Forces 17 181 13 [1,3,0,12,0,6,0,0,9,10,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61764
  decide +kernel

theorem step39200 : Forces 17 181 13 [1,3,0,0,12,6,0,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step78174 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,10,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step78175 : Forces 17 181 15 [1,3,14,0,0,6,12,0,9,10,0,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step123034 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,10,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step123035 : Forces 17 181 17 [1,3,16,14,0,6,12,0,9,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step123036 : Forces 17 181 17 [1,3,0,14,16,6,12,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(249,p 0x10a0d621416a1cb4992d0716830a41442083c718838c2),(187,p 0x8506b0f9ab50c5a4b94838a4184a0a34618830c2),(125,p 0x8506b0f9ab50c5a4b94838a418420a34618830c2),(187,p 0x8506b0d98b50c5a4b94838a418420a34618830c2),(93,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step123037 : Forces 17 181 17 [1,3,0,14,0,6,12,16,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x8506b109ab50c5a462d02d6726394834618830c2),(111,p 0x4283586cc5a862d22d6822394834618830c2),(778,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step123038 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,10,16,11,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0d6106ac835439a932620e2d062a41483c718838c2),(392,p 0x2139ac2a4a0e21061e314824418820c2),(589,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step123039 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,10,0,11,16,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x4282d43569325a0e2d062a41483c718838c2),(14006,p 0x426ad43169325a0e290626394834618830c2),(16807,p 0x426ad4316932520e290622394834618830c2),(8403,p 0x426ad431692e520e290622394834618830c2),(11205,p 0x3e6ad431692e520e290622394834618830c2),(2801,p 0x3262d42d692a4a0e25061e314824418820c2),(1400,p 0x3262d42d692a4a0e21061e314824418820c2),(30813,p 0x3262d42d692a4a0e21061e294824418820c2),(4201,p 0x64b5a89908388418314a24318818c2),(4202,p 0x16b588420314a1c318818c2),(9804,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97938 : Forces 17 181 16 [1,3,0,14,0,6,12,0,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step123034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123035⟩, True.intro⟩, step123036⟩, True.intro⟩, True.intro⟩, step123037⟩, True.intro⟩, True.intro⟩, step123038⟩, True.intro⟩, step123039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78176 : Forces 17 181 15 [1,3,0,14,0,6,12,0,9,10,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97938
  decide +kernel

theorem step78177 : Forces 17 181 15 [1,3,0,0,14,6,12,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(379,p 0x2141ac4282d43569325a0e2d061482933c718838c2),(151,p 0x2141ac3e6ad431692e520e290612828f34618830c2),(76,p 0x2141ac3662d42d692a520e250610828f24418820c2),(379,p 0x735a2d6b1084091c318818c2),(303,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step78178 : Forces 17 181 15 [1,3,0,0,0,6,12,14,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(339,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(339,p 0x8506b0e9ab50c5a45ad044f34518828c2),(339,p 0x426b5864c5a85ad23cb24418820c2),(169,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step78179 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,10,14,11,0,8,5,2] [] Required := by
  refine priced 9999 [(267,p 0x2141ac20d5906a883526cc41c620c5513c718838c2),(266,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(934,p 0xd6b442102c91c318818c2),(1066,p 0x2108)] ?_
  decide +kernel

theorem step78180 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,10,0,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61765 : Forces 17 181 14 [1,3,0,0,0,6,12,0,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step78174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78175⟩, step78176⟩, step78177⟩, True.intro⟩, True.intro⟩, step78178⟩, True.intro⟩, True.intro⟩, step78179⟩, True.intro⟩, step78180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39201 : Forces 17 181 13 [1,3,0,0,0,6,12,0,9,10,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61765
  decide +kernel

theorem step39202 : Forces 17 181 13 [1,3,0,0,0,6,0,12,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x42835884d5a862d231682e51cc4cf34618830c2),(256,p 0x2139ac3262d42d692641cc3cd24418820c2),(257,p 0x2139ac3262d42d692641cc34d24418820c2),(256,p 0x6b5a2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step39203 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,10,12,11,0,8,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step39204 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,10,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20090 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step39197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39198⟩, step39199⟩, step39200⟩, True.intro⟩, step39201⟩, step39202⟩, True.intro⟩, True.intro⟩, step39203⟩, True.intro⟩, step39204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20091 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,10,0,0,11,8,5,2] [] Required := by
  refine collision 8 10 12 14 19 ?_
  decide +kernel

theorem step8329 : Forces 17 181 11 [1,3,0,0,0,6,0,0,9,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20084⟩, step20085⟩, step20086⟩, True.intro⟩, step20087⟩, step20088⟩, True.intro⟩, True.intro⟩, step20089⟩, step20090⟩, step20091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
