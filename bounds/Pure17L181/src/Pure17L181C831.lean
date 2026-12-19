import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27461 : Forces 17 181 12 [1,3,0,0,0,8,0,0,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x218506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x218506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x2184d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x426b5a64b5a88a239cc3491c318818c2),(2,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step50089 : Forces 17 181 13 [1,3,11,0,0,8,0,0,9,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step50090 : Forces 17 181 13 [1,3,11,12,0,8,0,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step50091 : Forces 17 181 13 [1,3,11,0,12,8,0,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(408,p 0x86141ac426ad4316932b94730939478c41862083102),(408,p 0x86141ac3a6ad431692ea92730839478c41852082902),(204,p 0x84d6b45ad644739c2108),(409,p 0xe73839ce)] ?_
  decide +kernel

theorem step69376 : Forces 17 181 14 [1,3,11,0,0,8,12,0,9,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step69377 : Forces 17 181 14 [1,3,11,13,0,8,12,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(111,p 0x430a0d621356a1ab4992d071483111ca40e51862883142),(778,p 0x430a0d61b356a18b497290714830f1ca40c51852882942),(111,p 0x85b35ac3262d44c841c314a),(444,p 0x2135ad18b588420294a)] ?_
  decide +kernel

theorem step69378 : Forces 17 181 14 [1,3,11,0,13,8,12,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x430a0d621356a18b499290714830941478c41862083102),(1,p 0x739c)] ?_
  decide +kernel

theorem step69379 : Forces 17 181 14 [1,3,11,0,0,8,12,13,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69380 : Forces 17 181 14 [1,3,11,0,0,8,12,0,9,10,13,6,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step69381 : Forces 17 181 14 [1,3,11,0,0,8,12,0,9,10,0,6,13,0,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step69382 : Forces 17 181 14 [1,3,11,0,0,8,12,0,9,10,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step50092 : Forces 17 181 13 [1,3,11,0,0,8,12,0,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69377⟩, step69378⟩, True.intro⟩, True.intro⟩, step69379⟩, True.intro⟩, True.intro⟩, step69380⟩, True.intro⟩, step69381⟩, step69382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50093 : Forces 17 181 13 [1,3,11,0,0,8,0,12,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(397,p 0x86141ac426ad4316918b41728e62678c41862083102),(133,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(265,p 0x86141ac3662d4316916b41528e62268a41852082902),(66,p 0x430a0d61b316a18b49320e61a58841842082102),(132,p 0x2174d6b0c96b51120e61a48841842082102),(398,p 0x739c)] ?_
  decide +kernel

theorem step50094 : Forces 17 181 13 [1,3,11,0,0,8,0,0,9,10,12,6,0,0,5,2] [] Required := by
  refine priced 10000 [(103,p 0x86141ac20d5906a86b526592ce62678e41872083902),(512,p 0x86141ac20d58d6a86b5265728e62278c41862083102),(308,p 0x10b66b584d11ce61a48841842082102),(308,p 0x426b5a4511ce61a2108),(154,p 0x109ad6911ce7162108)] ?_
  decide +kernel

theorem step50095 : Forces 17 181 13 [1,3,11,0,0,8,0,0,9,10,0,6,12,0,5,2] [] Required := by
  refine priced 10004 [(118,p 0x850734839884d5a862d265728e62678c41862083102),(706,p 0x850734839874d5a862d25d524e62278c41852082902),(117,p 0x850734839874d5a862d255524e61e58841842082102),(118,p 0x1073862d64cf1ce6162108),(235,p 0x39ce)] ?_
  decide +kernel

theorem step50096 : Forces 17 181 13 [1,3,11,0,0,8,0,0,9,10,0,6,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step27462 : Forces 17 181 12 [1,3,11,0,0,8,0,0,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50090⟩, step50091⟩, True.intro⟩, step50092⟩, step50093⟩, True.intro⟩, True.intro⟩, step50094⟩, True.intro⟩, step50095⟩, step50096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27463 : Forces 17 181 12 [1,3,0,11,0,8,0,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(160,p 0x10c2835884e5a86ad265728e622394834618830c2),(399,p 0x10c2835874d5a862d265528e622394834618830c2),(100,p 0x10c283586cc5a862d255524e61e31482c518828c2),(379,p 0x10c2735864c5a862d255320e61e314824418820c2),(20,p 0x216cd6b0c98b513447398314a24418820c2)] ?_
  decide +kernel

theorem step27464 : Forces 17 181 12 [1,3,0,0,11,8,0,0,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step27465 : Forces 17 181 12 [1,3,0,0,0,8,11,0,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step27466 : Forces 17 181 12 [1,3,0,0,0,8,0,11,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(321,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(36,p 0x10c283586cc5a862d231682a51cc4cd34518828c2),(72,p 0x10c283586cc5a862d22d682a51cc4cd2c518828c2),(35,p 0x10c283586cc5a862d22d682a51cc3cd2c518828c2),(465,p 0x10c283586cc5a862d22d682a49cc3cd2c518828c2),(35,p 0x86139ac3262d42d692641cc34b24418820c2),(143,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27467 : Forces 17 181 12 [1,3,0,0,0,8,0,0,9,10,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(91,p 0x10c2835841ab20d50f6a4db261cc4d13c718838c2),(92,p 0x10c2835841ab20d50e6a4cb261cc4cf3c718838c2),(274,p 0x86141ac20d58d6a8cae51cc4cf34618830c2),(182,p 0x86141ac20d58d6a8bae51cc44f34618830c2),(92,p 0x216cd6b09a239cc34924418820c2),(411,p 0x2135ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step27468 : Forces 17 181 12 [1,3,0,0,0,8,0,0,9,10,0,6,11,0,5,2] [] Required := by
  refine priced 122 [(1,p 0x10a0e69073109ab50c5a4cae51cc4cf34618830c2),(9,p 0x10a0e690730e9ab50c5a4baa49cc44f34518828c2),(2,p 0x10a0e690730e9ab50c5a4aaa49cc3cb24418820c2),(3,p 0x739c18c6)] ?_
  decide +kernel

theorem step50097 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step50098 : Forces 17 181 13 [1,3,12,0,0,8,0,0,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step50099 : Forces 17 181 13 [1,3,0,12,0,8,0,0,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x4283587cd5a862d265528e622394834618830c2),(555,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step50100 : Forces 17 181 13 [1,3,0,0,12,8,0,0,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a86ad265528e614728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step69383 : Forces 17 181 14 [1,3,0,0,0,8,12,0,9,10,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69384 : Forces 17 181 14 [1,3,13,0,0,8,12,0,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step85742 : Forces 17 181 15 [1,3,0,13,0,8,12,0,9,10,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85743 : Forces 17 181 15 [1,3,14,13,0,8,12,0,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step85744 : Forces 17 181 15 [1,3,0,13,14,8,12,0,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x10a0d621416a1ab499310716830941442083c718838c2),(41,p 0x8506b109cb50c5a4c96838a4184a0a34618830c2),(16,p 0x8506b109cb50c5a4c96838a418420a34618830c2),(106,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(58,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(90,p 0x8506b0f9ab50c5a4c94838a418420a34618830c2),(16,p 0x8506b0f9ab50c5a4c94838a418420a34518828c2),(344,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(24,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(115,p 0xd9ad6192d6a26420e24318818c2),(24,p 0x6b5a316b22420e24318818c2),(33,p 0x6b5a316b22420e1c318818c2),(25,p 0x316b22420e1c318818c2),(90,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step85745 : Forces 17 181 15 [1,3,0,13,0,8,12,14,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(244,p 0x10a0d621396a18b48c5a062ce2d662641483c718838c2),(265,p 0x4283586cc5a862d22d6822394834518828c2),(424,p 0x2141ac3662d431691e314824418820c2),(191,p 0xd9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85746 : Forces 17 181 15 [1,3,0,13,0,8,12,0,9,10,14,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step85747 : Forces 17 181 15 [1,3,0,13,0,8,12,0,9,10,0,6,14,11,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step69385 : Forces 17 181 14 [1,3,0,13,0,8,12,0,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step85742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85743⟩, True.intro⟩, step85744⟩, True.intro⟩, True.intro⟩, step85745⟩, True.intro⟩, True.intro⟩, step85746⟩, True.intro⟩, step85747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69386 : Forces 17 181 14 [1,3,0,0,13,8,12,0,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(84,p 0x2141ac4282d4396932620e29061482913c718838c2),(335,p 0x2141ac4282d43569325a0e29061482913c718838c2),(210,p 0x2141ac3662d431692a520e290612828f2c518828c2),(42,p 0x2141ac3662d431692a520e250610828d24418820c2),(524,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step69387 : Forces 17 181 14 [1,3,0,0,0,8,12,13,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(690,p 0x8506b0e9ab50c5a45ad044f34518828c2),(344,p 0x42735864c5a862d23cd24418820c2),(345,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step69388 : Forces 17 181 14 [1,3,0,0,0,8,12,0,9,10,13,6,0,11,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step69389 : Forces 17 181 14 [1,3,0,0,0,8,12,0,9,10,0,6,13,11,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step50101 : Forces 17 181 13 [1,3,0,0,0,8,12,0,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step69383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69384⟩, step69385⟩, step69386⟩, True.intro⟩, True.intro⟩, step69387⟩, True.intro⟩, True.intro⟩, step69388⟩, True.intro⟩, step69389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50102 : Forces 17 181 13 [1,3,0,0,0,8,0,12,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(426,p 0x4283587cd5a862d231682a51cc44f34618830c2),(141,p 0x42835874d5a862d231682a51cc44d2c518828c2),(284,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(71,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(142,p 0x1ad6992d6a2239cc3491c318818c2),(71,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step50103 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step50104 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step27469 : Forces 17 181 12 [1,3,0,0,0,8,0,0,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step50097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50098⟩, step50099⟩, step50100⟩, True.intro⟩, step50101⟩, step50102⟩, True.intro⟩, True.intro⟩, step50103⟩, True.intro⟩, step50104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11079 : Forces 17 181 11 [1,3,0,0,0,8,0,0,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27462⟩, step27463⟩, step27464⟩, True.intro⟩, step27465⟩, step27466⟩, True.intro⟩, True.intro⟩, step27467⟩, True.intro⟩, step27468⟩, step27469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11080 : Forces 17 181 11 [1,3,0,0,0,8,0,0,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 9996 [(72,p 0x218506b0835674d524cb259cc4cf3c718838c2),(72,p 0x218506b0835674d524cae51cc4cf34618830c2),(192,p 0x218506b083566cc524cae51cc4cf34618830c2),(144,p 0x218506b083566cc524cae51cc44f34618830c2),(239,p 0x218506b083566cc524bae51cc44f34618830c2),(24,p 0x426b5a64b5249a239cc2c924418820c2),(72,p 0x109ad68a52889e39cc2c91c318818c2),(192,p 0x426b5a294a2278e73091c318818c2),(72,p 0x109ad68a52888e73891c318818c2)] ?_
  decide +kernel

theorem step11081 : Forces 17 181 11 [1,3,0,0,0,8,0,0,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 10001 [(97,p 0x2141cd20e6216cc524cae51cc4cf34618830c2),(24,p 0x2141cd20e61f6cc524baa51cc4cf34518828c2),(97,p 0x2141cd20e61f6cc524baa49cc44f34518828c2),(607,p 0x2141cd20e61d6cc524baa49cc44f34518828c2),(25,p 0x2141cd20e61d6cc524aaa49cc44b24418820c2),(97,p 0x2141cd20e61d6cc524aaa49cc3cb24418820c2),(24,p 0x2141cd20e61b64b524aaa49cc3cb24418820c2),(218,p 0x739c18c6)] ?_
  decide +kernel

theorem step27470 : Forces 17 181 12 [1,3,0,0,0,8,0,0,9,0,0,6,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d6216cc524cae51cc4cf34618830c2),(4,p 0x10a0d6216cc524bae51cc44f34618830c2),(12,p 0x10a0d61d6cc524baa49cc44f34518828c2),(8,p 0x109ad61964b524aa641cc3cb24418820c2),(4,p 0x1ad6995ca5248a239cc3491c318818c2),(2,p 0x1ad697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step27471 : Forces 17 181 12 [1,3,11,0,0,8,0,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step50105 : Forces 17 181 13 [1,3,0,11,0,8,0,0,9,0,0,6,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629265728e626394834618830c2),(4,p 0x8506b10b662925d728e622394834618830c2),(12,p 0x8506b0eb662925d524e622394834518828c2),(8,p 0x84d6b0cb25a9255320e61e294824418820c2),(4,p 0x35ad32b94a491447398314a1c318818c2),(2,p 0x35ad2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step50106 : Forces 17 181 13 [1,3,12,11,0,8,0,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step50107 : Forces 17 181 13 [1,3,0,11,12,8,0,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(48,p 0x42835885b314932b94730939449c83c718838c2),(97,p 0x42835885b314932b94730939439c834618830c2),(49,p 0x42835885b31492eb94730939439c834618830c2),(323,p 0x42835885b31492eb94730839439c834618830c2),(48,p 0x42835875b31492ea94730839439c834618830c2),(210,p 0x42835875b31492ea92730839439c834518828c2),(49,p 0x4283586d931492ea92730839439c834518828c2),(81,p 0x1954a5249a239cc24418820c2)] ?_
  decide +kernel

theorem step69390 : Forces 17 181 14 [1,3,0,11,0,8,12,0,9,0,0,6,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step69391 : Forces 17 181 14 [1,3,13,11,0,8,12,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step69392 : Forces 17 181 14 [1,3,0,11,13,8,12,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4309aa499310716830941442083c718838c2),(41,p 0x10a0d62174c524c96838a4184a0a34618830c2),(16,p 0x10a0d62174c524c96838a418420a34618830c2),(106,p 0x10a0d62174c524c94838a418420a34618830c2),(58,p 0x10a0d6216cc524c94838a418420a34618830c2),(90,p 0x10a0d61f6cc524c94838a418420a34618830c2),(16,p 0x10a0d61f6cc524c94838a418420a34518828c2),(344,p 0x10a0d61b64c524a948389418420a2c518828c2),(24,p 0x8506b0db2629254a41c4a0c2c418820c2),(115,p 0x366b58657294926420e24318818c2),(24,p 0x6b5a655294922420e24318818c2),(33,p 0x6b5a655294922420e1c318818c2),(25,p 0x19294a22420e1c318818c2),(90,p 0x5ca52842101c318818c2)] ?_
  decide +kernel

theorem step69393 : Forces 17 181 14 [1,3,0,11,0,8,12,13,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(185,p 0x2141ac42d98a48c5205a8e294626414834618830c2),(371,p 0x2141ac42d98a48c520528e294622394834618830c2),(370,p 0x84e6b0cb25a9229481e314824418820c2),(185,p 0x74d6b0cb2529229481a294824418820c2)] ?_
  decide +kernel

theorem step85748 : Forces 17 181 15 [1,3,0,11,0,8,12,0,9,13,0,6,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85749 : Forces 17 181 15 [1,3,14,11,0,8,12,0,9,13,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step85750 : Forces 17 181 15 [1,3,0,11,14,8,12,0,9,13,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step85751 : Forces 17 181 15 [1,3,0,11,0,8,12,14,9,13,0,6,0,10,5,2] [] Required := by
  refine priced 10002 [(385,p 0x8506b109ab50c5a462d02d6722394834618830c2),(512,p 0x4283586cc5a862d22d681e39482c518828c2),(129,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85752 : Forces 17 181 15 [1,3,0,11,0,8,12,0,9,13,14,6,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step85753 : Forces 17 181 15 [1,3,0,11,0,8,12,0,9,13,0,6,14,10,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step69394 : Forces 17 181 14 [1,3,0,11,0,8,12,0,9,13,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step85748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85749⟩, True.intro⟩, step85750⟩, True.intro⟩, True.intro⟩, step85751⟩, True.intro⟩, True.intro⟩, step85752⟩, True.intro⟩, step85753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69395 : Forces 17 181 14 [1,3,0,11,0,8,12,0,9,0,13,6,0,10,5,2] [] Required := by
  refine priced 10006 [(100,p 0x2141ac20d5a1354932620e2d062641483c718838c2),(200,p 0x2141ac20d59b3149325a0e290626394834618830c2),(387,p 0x2141ac20d59b314932520e290622394834618830c2),(75,p 0x2141ac1ad59931492a4a0e25061e314824418820c2),(337,p 0xa52842101c318818c2)] ?_
  decide +kernel

theorem step69396 : Forces 17 181 14 [1,3,0,11,0,8,12,0,9,0,0,6,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step50108 : Forces 17 181 13 [1,3,0,11,0,8,12,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step69390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69391⟩, True.intro⟩, step69392⟩, True.intro⟩, True.intro⟩, step69393⟩, True.intro⟩, step69394⟩, step69395⟩, True.intro⟩, step69396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50109 : Forces 17 181 13 [1,3,0,11,0,8,0,12,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10004 [(142,p 0x42835885b314918a41728e626414834618830c2),(377,p 0x42835885b314918a41528e622394834618830c2),(189,p 0x4283586d9314916a41524e61e39482c518828c2),(94,p 0x4283586d9314914a41524e61e31482c418820c2),(236,p 0x3a6b58659294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step50110 : Forces 17 181 13 [1,3,0,11,0,8,0,0,9,12,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(156,p 0x42835884d5a862d265528e622394834618830c2),(469,p 0x4283587cd5a862d265528e622394834618830c2),(156,p 0x4283586cc5a862d255524e61e31482c418820c2),(156,p 0x42735864c5a862d255324e61e314824418820c2),(157,p 0x18b5913c7398294a1c318818c2)] ?_
  decide +kernel

theorem step50111 : Forces 17 181 13 [1,3,0,11,0,8,0,0,9,0,12,6,0,10,5,2] [] Required := by
  refine priced 10003 [(185,p 0x42835841ab3a6a9265728e626394834618830c2),(185,p 0x42835841ab36629265728e626394834618830c2),(186,p 0x42835841ab36629265728e622394834618830c2),(185,p 0x42835841ab36629265524e622394834618830c2),(370,p 0xa52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step50112 : Forces 17 181 13 [1,3,0,11,0,8,0,0,9,0,0,6,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629265728e626394834618830c2),(4,p 0x10b662925d728e622394834618830c2),(12,p 0xeb662925d524e622394834518828c2),(8,p 0xcb25a9255320e61e294824418820c2),(4,p 0x32b94a491447398314a1c318818c2),(2,p 0x2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step27472 : Forces 17 181 12 [1,3,0,11,0,8,0,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step50105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50106⟩, True.intro⟩, step50107⟩, True.intro⟩, step50108⟩, step50109⟩, True.intro⟩, step50110⟩, step50111⟩, True.intro⟩, step50112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27473 : Forces 17 181 12 [1,3,0,0,11,8,0,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(377,p 0x8506b10b6629265728e612728f34618830c2),(378,p 0x8506b10b662925d528e612728f34618830c2),(188,p 0x6b5a5ca52888e73891c318818c2),(378,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step50113 : Forces 17 181 13 [1,3,0,0,0,8,11,0,9,0,0,6,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step50114 : Forces 17 181 13 [1,3,12,0,0,8,11,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step69397 : Forces 17 181 14 [1,3,0,12,0,8,11,0,9,0,0,6,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step69398 : Forces 17 181 14 [1,3,13,12,0,8,11,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step69399 : Forces 17 181 14 [1,3,0,12,13,8,11,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4309aa499310716830941442083c718838c2),(41,p 0x10a0d62174c524c96838a4184a0a34618830c2),(16,p 0x10a0d62174c524c96838a418420a34618830c2),(106,p 0x10a0d62174c524c94838a418420a34618830c2),(58,p 0x10a0d6216cc524c94838a418420a34618830c2),(90,p 0x10a0d61f6cc524c94838a418420a34618830c2),(16,p 0x10a0d61f6cc524c94838a418420a34518828c2),(344,p 0x10a0d61b64c524a948389418420a2c518828c2),(24,p 0x8506b0db2629254a41c4a0c2c418820c2),(115,p 0x366b58657294926420e24318818c2),(24,p 0x6b5a655294922420e24318818c2),(33,p 0x6b5a655294922420e1c318818c2),(25,p 0x19294a22420e1c318818c2),(90,p 0x5ca52842101c318818c2)] ?_
  decide +kernel

theorem step69400 : Forces 17 181 14 [1,3,0,12,0,8,11,13,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2141ac42d98a48c5205a8e294626414834618830c2),(208,p 0x10a0d61b64c524529029471e31482c418820c2),(417,p 0x84e6b0cb25a9229481e314824418820c2),(69,p 0x3a6b5865729491a294824418820c2),(208,p 0x64a528294a1c318818c2)] ?_
  decide +kernel

theorem step85754 : Forces 17 181 15 [1,3,0,12,0,8,11,0,9,13,0,6,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85755 : Forces 17 181 15 [1,3,14,12,0,8,11,0,9,13,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step85756 : Forces 17 181 15 [1,3,0,12,14,8,11,0,9,13,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step85757 : Forces 17 181 15 [1,3,0,12,0,8,11,14,9,13,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(244,p 0x10a0d621396a18b48c5a062ce2d662641483c718838c2),(265,p 0x4283586cc5a862d22d6822394834518828c2),(424,p 0x2141ac3662d431691e314824418820c2),(191,p 0xd9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85758 : Forces 17 181 15 [1,3,0,12,0,8,11,0,9,13,14,6,0,10,5,2] [] Required := by
  refine priced 10002 [(365,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(229,p 0x8506b0835635aa2e5a0e290622394834618830c2),(91,p 0x42835835ab2a4a0e25061e314824418820c2),(411,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step85759 : Forces 17 181 15 [1,3,0,12,0,8,11,0,9,13,0,6,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step69401 : Forces 17 181 14 [1,3,0,12,0,8,11,0,9,13,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step85754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85755⟩, True.intro⟩, step85756⟩, True.intro⟩, True.intro⟩, step85757⟩, True.intro⟩, True.intro⟩, step85758⟩, True.intro⟩, step85759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69402 : Forces 17 181 14 [1,3,0,12,0,8,11,0,9,0,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69403 : Forces 17 181 14 [1,3,0,12,0,8,11,0,9,0,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step50115 : Forces 17 181 13 [1,3,0,12,0,8,11,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step69397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69398⟩, True.intro⟩, step69399⟩, True.intro⟩, True.intro⟩, step69400⟩, True.intro⟩, step69401⟩, step69402⟩, True.intro⟩, step69403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50116 : Forces 17 181 13 [1,3,0,0,12,8,11,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(74,p 0x4283588613949325a0e29061482913c718838c2),(370,p 0x42835885d3549325a0e29061482913c718838c2),(149,p 0x4283587db31492e520e290612828f34618830c2),(296,p 0xe9ad61954a52499083891c318818c2),(222,p 0x366b5865529491084091c318818c2)] ?_
  decide +kernel

theorem step50117 : Forces 17 181 13 [1,3,0,0,0,8,11,12,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(567,p 0x42835885b314918a40b51c528c4cf34618830c2),(142,p 0x4283586d92d4914a40a51c528c44d24418820c2),(142,p 0x2139ac32c96a48a520528e3cd24418820c2),(497,p 0x35ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step69404 : Forces 17 181 14 [1,3,0,0,0,8,11,0,9,12,0,6,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69405 : Forces 17 181 14 [1,3,13,0,0,8,11,0,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step85760 : Forces 17 181 15 [1,3,0,13,0,8,11,0,9,12,0,6,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85761 : Forces 17 181 15 [1,3,14,13,0,8,11,0,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step85762 : Forces 17 181 15 [1,3,0,13,14,8,11,0,9,12,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x10a0d621416a1ab499310716830941442083c718838c2),(41,p 0x8506b109cb50c5a4c96838a4184a0a34618830c2),(16,p 0x8506b109cb50c5a4c96838a418420a34618830c2),(106,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(58,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(90,p 0x8506b0f9ab50c5a4c94838a418420a34618830c2),(16,p 0x8506b0f9ab50c5a4c94838a418420a34518828c2),(344,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(24,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(115,p 0xd9ad6192d6a26420e24318818c2),(24,p 0x6b5a316b22420e24318818c2),(33,p 0x6b5a316b22420e1c318818c2),(25,p 0x316b22420e1c318818c2),(90,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step85763 : Forces 17 181 15 [1,3,0,13,0,8,11,14,9,12,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(244,p 0x10a0d621396a18b48c5a062ce2d662641483c718838c2),(265,p 0x4283586cc5a862d22d6822394834518828c2),(424,p 0x2141ac3662d431691e314824418820c2),(191,p 0xd9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85764 : Forces 17 181 15 [1,3,0,13,0,8,11,0,9,12,14,6,0,10,5,2] [] Required := by
  refine priced 10002 [(365,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(229,p 0x8506b0835635aa2e5a0e290622394834618830c2),(91,p 0x42835835ab2a4a0e25061e314824418820c2),(411,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step85765 : Forces 17 181 15 [1,3,0,13,0,8,11,0,9,12,0,6,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step69406 : Forces 17 181 14 [1,3,0,13,0,8,11,0,9,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step85760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85761⟩, True.intro⟩, step85762⟩, True.intro⟩, True.intro⟩, step85763⟩, True.intro⟩, True.intro⟩, step85764⟩, True.intro⟩, step85765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69407 : Forces 17 181 14 [1,3,0,0,13,8,11,0,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step69408 : Forces 17 181 14 [1,3,0,0,0,8,11,13,9,12,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(690,p 0x8506b0e9ab50c5a45ad044f34518828c2),(344,p 0x42735864c5a862d23cd24418820c2),(345,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step69409 : Forces 17 181 14 [1,3,0,0,0,8,11,0,9,12,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69410 : Forces 17 181 14 [1,3,0,0,0,8,11,0,9,12,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step50118 : Forces 17 181 13 [1,3,0,0,0,8,11,0,9,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step69404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69405⟩, step69406⟩, step69407⟩, True.intro⟩, True.intro⟩, step69408⟩, True.intro⟩, True.intro⟩, step69409⟩, True.intro⟩, step69410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50119 : Forces 17 181 13 [1,3,0,0,0,8,11,0,9,0,12,6,0,10,5,2] [] Required := by
  refine priced 9999 [(577,p 0x42835841ab36629264b41c520c44f34618830c2),(192,p 0x42835841ab3662925cb41c4a0c44f34518828c2),(385,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step50120 : Forces 17 181 13 [1,3,0,0,0,8,11,0,9,0,0,6,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step27474 : Forces 17 181 12 [1,3,0,0,0,8,11,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step50113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50114⟩, step50115⟩, step50116⟩, True.intro⟩, True.intro⟩, step50117⟩, True.intro⟩, step50118⟩, step50119⟩, True.intro⟩, step50120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27475 : Forces 17 181 12 [1,3,0,0,0,8,0,11,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(476,p 0x8506b10b6629231482e51cc4cf34618830c2),(318,p 0x8506b0db262922d482a49cc44d2c518828c2),(158,p 0x84e6b0cb2529229482641cc34b24418820c2),(159,p 0x17294a0e73891c318818c2)] ?_
  decide +kernel

theorem step50121 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,11,0,6,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step50122 : Forces 17 181 13 [1,3,12,0,0,8,0,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step50123 : Forces 17 181 13 [1,3,0,12,0,8,0,0,9,11,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(156,p 0x42835884d5a862d265528e622394834618830c2),(469,p 0x4283587cd5a862d265528e622394834618830c2),(156,p 0x4283586cc5a862d255524e61e31482c418820c2),(156,p 0x42735864c5a862d255324e61e314824418820c2),(157,p 0x18b5913c7398294a1c318818c2)] ?_
  decide +kernel

theorem step50124 : Forces 17 181 13 [1,3,0,0,12,8,0,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step50125 : Forces 17 181 13 [1,3,0,0,0,8,12,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step50126 : Forces 17 181 13 [1,3,0,0,0,8,0,12,9,11,0,6,0,10,5,2] [] Required := by
  refine priced 10002 [(426,p 0x4283587cd5a862d231682a51cc44f34618830c2),(141,p 0x42835874d5a862d231682a51cc44d2c518828c2),(284,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(71,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(142,p 0x1ad6992d6a2239cc3491c318818c2),(71,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step50127 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,11,12,6,0,10,5,2] [] Required := by
  refine priced 9999 [(128,p 0x42835841ab20d5106a4db261cc4d13c718838c2),(385,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(128,p 0x2141ac20d58d6a8bae51cc44f34618830c2),(641,p 0x35ad2239ce2c91c318818c2),(256,p 0x739c2108)] ?_
  decide +kernel

theorem step50128 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,11,0,6,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step27476 : Forces 17 181 12 [1,3,0,0,0,8,0,0,9,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step50121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50122⟩, step50123⟩, step50124⟩, True.intro⟩, step50125⟩, step50126⟩, True.intro⟩, True.intro⟩, step50127⟩, True.intro⟩, step50128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27477 : Forces 17 181 12 [1,3,0,0,0,8,0,0,9,0,11,6,0,10,5,2] [] Required := by
  refine collision 10 12 13 16 17 ?_
  decide +kernel

theorem step27478 : Forces 17 181 12 [1,3,0,0,0,8,0,0,9,0,0,6,11,10,5,2] [] Required := by
  refine collision 11 13 13 16 17 ?_
  decide +kernel

theorem step11082 : Forces 17 181 11 [1,3,0,0,0,8,0,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step27470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27471⟩, step27472⟩, step27473⟩, True.intro⟩, step27474⟩, step27475⟩, True.intro⟩, step27476⟩, step27477⟩, True.intro⟩, step27478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11083 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32cae51cc4cf34618830c2),(4,p 0x430a0d621356a32bae51cc44f34618830c2),(12,p 0x430a0d61d356a32baa49cc44f34518828c2),(8,p 0x4309ad619316a2eaa641cc3cb24418820c2),(4,p 0x109ad6992d6a2a8a239cc3491c318818c2),(2,p 0x109ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
