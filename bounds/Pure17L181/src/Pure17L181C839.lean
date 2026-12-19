import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step50369 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step50370 : Forces 17 181 13 [1,3,12,11,0,8,0,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step50371 : Forces 17 181 13 [1,3,0,11,12,8,0,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10005 [(47,p 0x42835884d5a8cb2b94730939441c83c718838c2),(162,p 0x42835884d5a8cb2b94730939439c834618830c2),(256,p 0x42835884d5a8caeb94730839439c834618830c2),(47,p 0x42835874d5a8caea94730839439c834618830c2),(255,p 0x42835874d5a8caea92730839439c834518828c2),(47,p 0x4283586cc5a8caea92730839439c834518828c2),(70,p 0x3a6b5864c5a8baa990730739439c834518828c2)] ?_
  decide +kernel

theorem step69723 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step69724 : Forces 17 181 14 [1,3,13,11,0,8,12,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step69725 : Forces 17 181 14 [1,3,0,11,13,8,12,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step106050 : Forces 17 181 16 [1,3,0,11,0,8,12,13,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106051 : Forces 17 181 16 [1,3,15,11,0,8,12,13,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cd619316a2a525025271e3148),(1,p 0x74d6b0c98b51525281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step106052 : Forces 17 181 16 [1,3,0,11,15,8,12,13,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106053 : Forces 17 181 16 [1,3,0,11,0,8,12,13,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step106054 : Forces 17 181 16 [1,3,0,11,0,8,12,13,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step106055 : Forces 17 181 16 [1,3,0,11,0,8,12,13,0,10,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step85903 : Forces 17 181 15 [1,3,0,11,0,8,12,13,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106051⟩, True.intro⟩, step106052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106053⟩, True.intro⟩, step106054⟩, True.intro⟩, step106055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69726 : Forces 17 181 14 [1,3,0,11,0,8,12,13,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85903
  decide +kernel

theorem step106056 : Forces 17 181 16 [1,3,0,11,0,8,12,0,13,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106057 : Forces 17 181 16 [1,3,15,11,0,8,12,0,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(455,p 0x10a0d621356a18b49929071483111ca40c51862883142),(454,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(909,p 0xb5ac4210)] ?_
  decide +kernel

theorem step106058 : Forces 17 181 16 [1,3,0,11,15,8,12,0,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step158884 : Forces 17 181 18 [1,3,0,11,0,8,12,15,13,10,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step158885 : Forces 17 181 18 [1,3,17,11,0,8,12,15,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 28 ?_
  decide +kernel

theorem step158886 : Forces 17 181 18 [1,3,0,11,17,8,12,15,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step158887 : Forces 17 181 18 [1,3,0,11,0,8,12,15,13,10,17,6,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step158888 : Forces 17 181 18 [1,3,0,11,0,8,12,15,13,10,0,6,17,9,5,2] [] Required := by
  refine collision 8 10 11 13 23 ?_
  decide +kernel

theorem step133875 : Forces 17 181 17 [1,3,0,11,0,8,12,15,13,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step158884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158885⟩, True.intro⟩, step158886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158887⟩, True.intro⟩, step158888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106059 : Forces 17 181 16 [1,3,0,11,0,8,12,15,13,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step133875
  decide +kernel

theorem step106060 : Forces 17 181 16 [1,3,0,11,0,8,12,0,13,10,15,6,0,9,5,2] [] Required := by
  refine priced 9999 [(417,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(59,p 0x8506b0835635aa32520e290622394834618830c2),(238,p 0x42835835ab2a4a0e25061e314824418820c2),(536,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step106061 : Forces 17 181 16 [1,3,0,11,0,8,12,0,13,10,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85904 : Forces 17 181 15 [1,3,0,11,0,8,12,0,13,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106057⟩, True.intro⟩, step106058⟩, True.intro⟩, True.intro⟩, step106059⟩, True.intro⟩, True.intro⟩, step106060⟩, True.intro⟩, step106061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69727 : Forces 17 181 14 [1,3,0,11,0,8,12,0,13,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85904
  decide +kernel

theorem step69728 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,10,13,6,0,9,5,2] [] Required := by
  refine priced 10007 [(489,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(35,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(122,p 0x10a0d60d6acbaa4a0e21061e314824418820c2),(471,p 0x2642101c318818c2)] ?_
  decide +kernel

theorem step69729 : Forces 17 181 14 [1,3,0,11,0,8,12,0,0,10,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step50372 : Forces 17 181 13 [1,3,0,11,0,8,12,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69724⟩, True.intro⟩, step69725⟩, True.intro⟩, True.intro⟩, step69726⟩, step69727⟩, True.intro⟩, step69728⟩, True.intro⟩, step69729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69730 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step69731 : Forces 17 181 14 [1,3,13,11,0,8,0,12,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step69732 : Forces 17 181 14 [1,3,0,11,13,8,0,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10006 [(43,p 0x2141ac426ad464c4a0b94730939441c83c718838c2),(212,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(213,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(43,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(255,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(43,p 0x2141ac3662d464b4a0a92730839439c834518828c2),(85,p 0xe9ad619316a2a52504c839839ca2c518828c2)] ?_
  decide +kernel

theorem step106062 : Forces 17 181 16 [1,3,0,11,0,8,13,12,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106063 : Forces 17 181 16 [1,3,15,11,0,8,13,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cd619316a2a525025271e3148),(1,p 0x74d6b0c98b51525281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step106064 : Forces 17 181 16 [1,3,0,11,15,8,13,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106065 : Forces 17 181 16 [1,3,0,11,0,8,13,12,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step106066 : Forces 17 181 16 [1,3,0,11,0,8,13,12,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106067 : Forces 17 181 16 [1,3,0,11,0,8,13,12,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step85905 : Forces 17 181 15 [1,3,0,11,0,8,13,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106063⟩, True.intro⟩, step106064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106065⟩, True.intro⟩, step106066⟩, True.intro⟩, step106067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69733 : Forces 17 181 14 [1,3,0,11,0,8,13,12,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85905
  decide +kernel

theorem step69734 : Forces 17 181 14 [1,3,0,11,0,8,0,12,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step69735 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,10,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(139,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(185,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(139,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(185,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(232,p 0x74d6b0a92941120e61a294824418820c2),(139,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step69736 : Forces 17 181 14 [1,3,0,11,0,8,0,12,0,10,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step50373 : Forces 17 181 13 [1,3,0,11,0,8,0,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69731⟩, True.intro⟩, step69732⟩, True.intro⟩, step69733⟩, True.intro⟩, step69734⟩, True.intro⟩, step69735⟩, True.intro⟩, step69736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69737 : Forces 17 181 14 [1,3,0,11,0,8,0,0,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step69738 : Forces 17 181 14 [1,3,13,11,0,8,0,0,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step69739 : Forces 17 181 14 [1,3,0,11,13,8,0,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(152,p 0x2141ac4272d4356932b94730939441c83c718838c2),(212,p 0x2141ac426ad4316932b94730939439c834618830c2),(151,p 0x2141ac426ad4316932a94730939439c834618830c2),(137,p 0x2141ac3a6ad431692ea92730839439c834618830c2),(30,p 0x2141ac3662d431692ea92730839439c834618830c2),(76,p 0x2141ac3662d431692ea92730839439c834518828c2),(60,p 0x2141ac3662d431692a990730739439c834518828c2)] ?_
  decide +kernel

theorem step106068 : Forces 17 181 16 [1,3,0,11,0,8,13,0,12,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106069 : Forces 17 181 16 [1,3,15,11,0,8,13,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(455,p 0x10a0d621356a18b49929071483111ca40c51862883142),(454,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(909,p 0xb5ac4210)] ?_
  decide +kernel

theorem step106070 : Forces 17 181 16 [1,3,0,11,15,8,13,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 102 [(4,p 0x10a0d621396a1ab4992d0714830941442083c718838c2),(1,p 0x8506b0e9ab50c5a4b94838a4184a0a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step158889 : Forces 17 181 18 [1,3,0,11,0,8,13,15,12,10,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step158890 : Forces 17 181 18 [1,3,17,11,0,8,13,15,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 28 ?_
  decide +kernel

theorem step158891 : Forces 17 181 18 [1,3,0,11,17,8,13,15,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 28 ?_
  decide +kernel

theorem step158892 : Forces 17 181 18 [1,3,0,11,0,8,13,15,12,10,17,6,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step158893 : Forces 17 181 18 [1,3,0,11,0,8,13,15,12,10,0,6,17,9,5,2] [] Required := by
  refine collision 7 10 11 15 37 ?_
  decide +kernel

theorem step133876 : Forces 17 181 17 [1,3,0,11,0,8,13,15,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step158889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158890⟩, True.intro⟩, step158891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158892⟩, True.intro⟩, step158893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106071 : Forces 17 181 16 [1,3,0,11,0,8,13,15,12,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step133876
  decide +kernel

theorem step106072 : Forces 17 181 16 [1,3,0,11,0,8,13,0,12,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106073 : Forces 17 181 16 [1,3,0,11,0,8,13,0,12,10,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step85906 : Forces 17 181 15 [1,3,0,11,0,8,13,0,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106069⟩, True.intro⟩, step106070⟩, True.intro⟩, True.intro⟩, step106071⟩, True.intro⟩, True.intro⟩, step106072⟩, True.intro⟩, step106073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69740 : Forces 17 181 14 [1,3,0,11,0,8,13,0,12,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85906
  decide +kernel

theorem step69741 : Forces 17 181 14 [1,3,0,11,0,8,0,13,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step69742 : Forces 17 181 14 [1,3,0,11,0,8,0,0,12,10,13,6,0,9,5,2] [] Required := by
  refine priced 10004 [(55,p 0x2141ac20d5906a8735265930e62641483c718838c2),(248,p 0x2141ac20d58e6a86b5265728e626394834618830c2),(138,p 0x2141ac20d58e6a86b5265728e622394834618830c2),(248,p 0x10a0d6106ac6b5465728e622394834618830c2),(523,p 0x113c7398294a1c318818c2)] ?_
  decide +kernel

theorem step69743 : Forces 17 181 14 [1,3,0,11,0,8,0,0,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step50374 : Forces 17 181 13 [1,3,0,11,0,8,0,0,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69738⟩, True.intro⟩, step69739⟩, True.intro⟩, step69740⟩, step69741⟩, True.intro⟩, True.intro⟩, step69742⟩, True.intro⟩, step69743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50375 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 51 [(1,p 0x42835841ab20d51b6592ce62641483c718838c2),(2,p 0x42835841ab1cd51965728e622394834618830c2),(2,p 0xe9ad6174d120e61a294824418820c2)] ?_
  decide +kernel

theorem step50376 : Forces 17 181 13 [1,3,0,11,0,8,0,0,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step27571 : Forces 17 181 12 [1,3,0,11,0,8,0,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step50369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50370⟩, True.intro⟩, step50371⟩, True.intro⟩, step50372⟩, step50373⟩, step50374⟩, True.intro⟩, step50375⟩, True.intro⟩, step50376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27572 : Forces 17 181 12 [1,3,0,0,11,8,0,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9997 [(123,p 0x8506b10a0b51b65728e61472913c718838c2),(325,p 0x8506b109cb51965528e612728f34618830c2),(277,p 0x8506b0e9ab5195d528e612728f34618830c2),(77,p 0x6b5a64b5a8aa288e73091c318818c2),(93,p 0x6b5a2d6b2a89e39cc1c318818c2),(139,p 0x1ad68b5ac9a239ce1c318818c2)] ?_
  decide +kernel

theorem step50377 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step50378 : Forces 17 181 13 [1,3,12,0,0,8,11,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step69744 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step69745 : Forces 17 181 14 [1,3,13,12,0,8,11,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step69746 : Forces 17 181 14 [1,3,0,12,13,8,11,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step106074 : Forces 17 181 16 [1,3,0,12,0,8,11,13,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106075 : Forces 17 181 16 [1,3,15,12,0,8,11,13,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step106076 : Forces 17 181 16 [1,3,0,12,15,8,11,13,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step158894 : Forces 17 181 18 [1,3,0,12,0,8,11,13,15,10,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step158895 : Forces 17 181 18 [1,3,17,12,0,8,11,13,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 32 ?_
  decide +kernel

theorem step158896 : Forces 17 181 18 [1,3,0,12,17,8,11,13,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step158897 : Forces 17 181 18 [1,3,0,12,0,8,11,13,15,10,17,6,0,9,5,2] [] Required := by
  refine priced 9993 [(519,p 0x10a0d6106ac835435a92641483c718838c2),(130,p 0x42835835ab1e314824418820c2)] ?_
  decide +kernel

theorem step158898 : Forces 17 181 18 [1,3,0,12,0,8,11,13,15,10,0,6,17,9,5,2] [] Required := by
  refine collision 6 9 11 16 39 ?_
  decide +kernel

theorem step133877 : Forces 17 181 17 [1,3,0,12,0,8,11,13,15,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step158894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158895⟩, True.intro⟩, step158896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158897⟩, True.intro⟩, step158898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106077 : Forces 17 181 16 [1,3,0,12,0,8,11,13,15,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step133877
  decide +kernel

theorem step106078 : Forces 17 181 16 [1,3,0,12,0,8,11,13,0,10,15,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(222,p 0xe9ad61525281a294824418820c2),(667,p 0x94a418c6)] ?_
  decide +kernel

theorem step106079 : Forces 17 181 16 [1,3,0,12,0,8,11,13,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step85907 : Forces 17 181 15 [1,3,0,12,0,8,11,13,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106075⟩, True.intro⟩, step106076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106077⟩, True.intro⟩, step106078⟩, True.intro⟩, step106079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69747 : Forces 17 181 14 [1,3,0,12,0,8,11,13,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85907
  decide +kernel

theorem step106080 : Forces 17 181 16 [1,3,0,12,0,8,11,0,13,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106081 : Forces 17 181 16 [1,3,15,12,0,8,11,0,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step106082 : Forces 17 181 16 [1,3,0,12,15,8,11,0,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step158899 : Forces 17 181 18 [1,3,0,12,0,8,11,15,13,10,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step172821 : Forces 17 181 19 [1,3,17,12,0,8,11,15,13,10,0,6,0,9,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b3931ca40c51862883142),(4,p 0x42835884d5a862d22d6816b3911ca40c51862883142),(12,p 0x2141ac3a6ad4316916b4111ca40c51852882942),(8,p 0x2135ac3262d42d691e2948),(4,p 0x6b5a64b5a8314a),(2,p 0x1ad68b5ac294a)] ?_
  decide +kernel

theorem step172822 : Forces 17 181 19 [1,3,17,12,18,8,11,15,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 38 ?_
  decide +kernel

theorem step172823 : Forces 17 181 19 [1,3,17,12,0,8,11,15,13,10,18,6,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step172824 : Forces 17 181 19 [1,3,17,12,0,8,11,15,13,10,0,6,18,9,5,2] [] Required := by
  refine collision 5 8 12 16 34 ?_
  decide +kernel

theorem step158900 : Forces 17 181 18 [1,3,17,12,0,8,11,15,13,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step172821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172823⟩, True.intro⟩, step172824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158901 : Forces 17 181 18 [1,3,0,12,17,8,11,15,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(108,p 0x2141ac4282d4396918b40c59c5acc3c718838c2),(215,p 0x10a0d621396a1ab48c5a05ace34618830c2),(537,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step158902 : Forces 17 181 18 [1,3,0,12,0,8,11,15,13,10,17,6,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step158903 : Forces 17 181 18 [1,3,0,12,0,8,11,15,13,10,0,6,17,9,5,2] [] Required := by
  refine collision 6 8 12 14 26 ?_
  decide +kernel

theorem step133878 : Forces 17 181 17 [1,3,0,12,0,8,11,15,13,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step158899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158900⟩, True.intro⟩, step158901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158902⟩, True.intro⟩, step158903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106083 : Forces 17 181 16 [1,3,0,12,0,8,11,15,13,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step133878
  decide +kernel

theorem step106084 : Forces 17 181 16 [1,3,0,12,0,8,11,0,13,10,15,6,0,9,5,2] [] Required := by
  refine priced 9999 [(417,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(59,p 0x8506b0835635aa32520e290622394834618830c2),(238,p 0x42835835ab2a4a0e25061e314824418820c2),(536,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step106085 : Forces 17 181 16 [1,3,0,12,0,8,11,0,13,10,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85908 : Forces 17 181 15 [1,3,0,12,0,8,11,0,13,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106081⟩, True.intro⟩, step106082⟩, True.intro⟩, True.intro⟩, step106083⟩, True.intro⟩, True.intro⟩, step106084⟩, True.intro⟩, step106085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69748 : Forces 17 181 14 [1,3,0,12,0,8,11,0,13,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85908
  decide +kernel

theorem step69749 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69750 : Forces 17 181 14 [1,3,0,12,0,8,11,0,0,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step50379 : Forces 17 181 13 [1,3,0,12,0,8,11,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69745⟩, True.intro⟩, step69746⟩, True.intro⟩, True.intro⟩, step69747⟩, step69748⟩, True.intro⟩, step69749⟩, True.intro⟩, step69750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50380 : Forces 17 181 13 [1,3,0,0,12,8,11,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 357 [(2,p 0x4283588505a8eb25a0e29061482913c718838c2),(14,p 0x42835884f5a8db25a0e29061482913c718838c2),(2,p 0x42835884f5a8db25a0e290614828f34618830c2),(6,p 0x42835864c5a8baa520e250610828d2c418820c2),(2,p 0x1ad68b5aca9084091c318818c2),(15,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step69751 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69752 : Forces 17 181 14 [1,3,13,0,0,8,11,12,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106086 : Forces 17 181 16 [1,3,0,13,0,8,11,12,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106087 : Forces 17 181 16 [1,3,15,13,0,8,11,12,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step106088 : Forces 17 181 16 [1,3,0,13,15,8,11,12,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step158904 : Forces 17 181 18 [1,3,0,13,0,8,11,12,15,10,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step172825 : Forces 17 181 19 [1,3,17,13,0,8,11,12,15,10,0,6,0,9,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b3931ca40c51862883142),(4,p 0x42835884d5a862d22d6816b3911ca40c51862883142),(12,p 0x2141ac3a6ad4316916b4111ca40c51852882942),(8,p 0x2135ac3262d42d691e2948),(4,p 0x6b5a64b5a8314a),(2,p 0x1ad68b5ac294a)] ?_
  decide +kernel

theorem step172826 : Forces 17 181 19 [1,3,17,13,18,8,11,12,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step172827 : Forces 17 181 19 [1,3,17,13,0,8,11,12,15,10,18,6,0,9,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step172828 : Forces 17 181 19 [1,3,17,13,0,8,11,12,15,10,0,6,18,9,5,2] [] Required := by
  refine collision 0 4 12 16 34 ?_
  decide +kernel

theorem step158905 : Forces 17 181 18 [1,3,17,13,0,8,11,12,15,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step172825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172827⟩, True.intro⟩, step172828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158906 : Forces 17 181 18 [1,3,0,13,17,8,11,12,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step158907 : Forces 17 181 18 [1,3,0,13,0,8,11,12,15,10,17,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step158908 : Forces 17 181 18 [1,3,0,13,0,8,11,12,15,10,0,6,17,9,5,2] [] Required := by
  refine collision 5 8 12 15 31 ?_
  decide +kernel

theorem step133879 : Forces 17 181 17 [1,3,0,13,0,8,11,12,15,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step158904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158905⟩, True.intro⟩, step158906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158907⟩, True.intro⟩, step158908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106089 : Forces 17 181 16 [1,3,0,13,0,8,11,12,15,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step133879
  decide +kernel

theorem step106090 : Forces 17 181 16 [1,3,0,13,0,8,11,12,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step106091 : Forces 17 181 16 [1,3,0,13,0,8,11,12,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step85909 : Forces 17 181 15 [1,3,0,13,0,8,11,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106087⟩, True.intro⟩, step106088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106089⟩, True.intro⟩, step106090⟩, True.intro⟩, step106091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69753 : Forces 17 181 14 [1,3,0,13,0,8,11,12,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85909
  decide +kernel

theorem step69754 : Forces 17 181 14 [1,3,0,0,13,8,11,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(140,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(141,p 0x2141ac427ad46cc4a05a4e292614929134618830c2),(140,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(175,p 0x2141ac3e6ad464c4a0524e292612929134618830c2),(106,p 0x8506b0c98b515292812938d24418820c2),(596,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step69755 : Forces 17 181 14 [1,3,0,0,0,8,11,12,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step69756 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69757 : Forces 17 181 14 [1,3,0,0,0,8,11,12,0,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step50381 : Forces 17 181 13 [1,3,0,0,0,8,11,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69752⟩, step69753⟩, step69754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69755⟩, True.intro⟩, step69756⟩, True.intro⟩, step69757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69758 : Forces 17 181 14 [1,3,0,0,0,8,11,0,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69759 : Forces 17 181 14 [1,3,13,0,0,8,11,0,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106092 : Forces 17 181 16 [1,3,0,13,0,8,11,0,12,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106093 : Forces 17 181 16 [1,3,15,13,0,8,11,0,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step106094 : Forces 17 181 16 [1,3,0,13,15,8,11,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 102 [(4,p 0x10a0d621396a1ab4992d0714830941442083c718838c2),(1,p 0x8506b0e9ab50c5a4b94838a4184a0a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step106095 : Forces 17 181 16 [1,3,0,13,0,8,11,15,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(141,p 0x10a0d621416a1ab48c5a062ce31662a49483c718838c2),(469,p 0x4283586cc5a862d22d682239482c518828c2),(423,p 0x2141ac3262d431691e314824418820c2),(375,p 0xc5ac294a1c318818c2)] ?_
  decide +kernel

theorem step106096 : Forces 17 181 16 [1,3,0,13,0,8,11,0,12,10,15,6,0,9,5,2] [] Required := by
  refine priced 9999 [(417,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(59,p 0x8506b0835635aa32520e290622394834618830c2),(238,p 0x42835835ab2a4a0e25061e314824418820c2),(536,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step106097 : Forces 17 181 16 [1,3,0,13,0,8,11,0,12,10,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85910 : Forces 17 181 15 [1,3,0,13,0,8,11,0,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106093⟩, True.intro⟩, step106094⟩, True.intro⟩, True.intro⟩, step106095⟩, True.intro⟩, True.intro⟩, step106096⟩, True.intro⟩, step106097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69760 : Forces 17 181 14 [1,3,0,13,0,8,11,0,12,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85910
  decide +kernel

theorem step69761 : Forces 17 181 14 [1,3,0,0,13,8,11,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(84,p 0x2141ac4282d4396932620e29061482913c718838c2),(335,p 0x2141ac4282d43569325a0e29061482913c718838c2),(210,p 0x2141ac3662d431692a520e290612828f2c518828c2),(42,p 0x2141ac3662d431692a520e250610828d24418820c2),(524,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step69762 : Forces 17 181 14 [1,3,0,0,0,8,11,13,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step69763 : Forces 17 181 14 [1,3,0,0,0,8,11,0,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69764 : Forces 17 181 14 [1,3,0,0,0,8,11,0,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step50382 : Forces 17 181 13 [1,3,0,0,0,8,11,0,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69759⟩, step69760⟩, step69761⟩, True.intro⟩, True.intro⟩, step69762⟩, True.intro⟩, True.intro⟩, step69763⟩, True.intro⟩, step69764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50383 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 10006 [(78,p 0x42835841ab20d51d64c41c5a0c4d13c718838c2),(387,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(78,p 0x42835841ab20d51b64c41c5a0c44f34618830c2),(77,p 0xd6b4aa2420e2c91c318818c2),(155,p 0xd6b49a2420e2c91c318818c2),(388,p 0x35ad2642102c91c318818c2),(77,p 0xd6b499084091c318818c2)] ?_
  decide +kernel

theorem step50384 : Forces 17 181 13 [1,3,0,0,0,8,11,0,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step27573 : Forces 17 181 12 [1,3,0,0,0,8,11,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step50377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50378⟩, step50379⟩, step50380⟩, True.intro⟩, True.intro⟩, step50381⟩, step50382⟩, True.intro⟩, step50383⟩, True.intro⟩, step50384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50385 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50386 : Forces 17 181 13 [1,3,12,0,0,8,0,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step69765 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step69766 : Forces 17 181 14 [1,3,13,12,0,8,0,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step69767 : Forces 17 181 14 [1,3,0,12,13,8,0,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10006 [(43,p 0x2141ac426ad464c4a0b94730939441c83c718838c2),(212,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(213,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(43,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(255,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(43,p 0x2141ac3662d464b4a0a92730839439c834518828c2),(85,p 0xe9ad619316a2a52504c839839ca2c518828c2)] ?_
  decide +kernel

theorem step106098 : Forces 17 181 16 [1,3,0,12,0,8,13,11,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106099 : Forces 17 181 16 [1,3,15,12,0,8,13,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cd619316a2a525025271e3148),(1,p 0x74d6b0c98b51525281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step106100 : Forces 17 181 16 [1,3,0,12,15,8,13,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step158909 : Forces 17 181 18 [1,3,0,12,0,8,13,11,15,10,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step158910 : Forces 17 181 18 [1,3,17,12,0,8,13,11,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 32 ?_
  decide +kernel

theorem step158911 : Forces 17 181 18 [1,3,0,12,17,8,13,11,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step158912 : Forces 17 181 18 [1,3,0,12,0,8,13,11,15,10,17,6,0,9,5,2] [] Required := by
  refine priced 14 [(1,p 0x8506b0835639aa22414834618830c2)] ?_
  decide +kernel

theorem step158913 : Forces 17 181 18 [1,3,0,12,0,8,13,11,15,10,0,6,17,9,5,2] [] Required := by
  refine collision 7 9 12 14 26 ?_
  decide +kernel

theorem step133880 : Forces 17 181 17 [1,3,0,12,0,8,13,11,15,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step158909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158910⟩, True.intro⟩, step158911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158912⟩, True.intro⟩, step158913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106101 : Forces 17 181 16 [1,3,0,12,0,8,13,11,15,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step133880
  decide +kernel

theorem step106102 : Forces 17 181 16 [1,3,0,12,0,8,13,11,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106103 : Forces 17 181 16 [1,3,0,12,0,8,13,11,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step85911 : Forces 17 181 15 [1,3,0,12,0,8,13,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106099⟩, True.intro⟩, step106100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106101⟩, True.intro⟩, step106102⟩, True.intro⟩, step106103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69768 : Forces 17 181 14 [1,3,0,12,0,8,13,11,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85911
  decide +kernel

theorem step69769 : Forces 17 181 14 [1,3,0,12,0,8,0,11,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step69770 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,10,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(139,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(185,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(139,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(185,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(232,p 0x74d6b0a92941120e61a294824418820c2),(139,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step69771 : Forces 17 181 14 [1,3,0,12,0,8,0,11,0,10,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step50387 : Forces 17 181 13 [1,3,0,12,0,8,0,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69766⟩, True.intro⟩, step69767⟩, True.intro⟩, step69768⟩, True.intro⟩, step69769⟩, True.intro⟩, step69770⟩, True.intro⟩, step69771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50388 : Forces 17 181 13 [1,3,0,0,12,8,0,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835884d5a8c98941528e612728f34618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step69772 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69773 : Forces 17 181 14 [1,3,13,0,0,8,12,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106104 : Forces 17 181 16 [1,3,0,13,0,8,12,11,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106105 : Forces 17 181 16 [1,3,15,13,0,8,12,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step106106 : Forces 17 181 16 [1,3,0,13,15,8,12,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step158914 : Forces 17 181 18 [1,3,0,13,0,8,12,11,15,10,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step158915 : Forces 17 181 18 [1,3,17,13,0,8,12,11,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step158916 : Forces 17 181 18 [1,3,0,13,17,8,12,11,15,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step158917 : Forces 17 181 18 [1,3,0,13,0,8,12,11,15,10,17,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step158918 : Forces 17 181 18 [1,3,0,13,0,8,12,11,15,10,0,6,17,9,5,2] [] Required := by
  refine collision 5 8 12 15 31 ?_
  decide +kernel

theorem step133881 : Forces 17 181 17 [1,3,0,13,0,8,12,11,15,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step158914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158915⟩, True.intro⟩, step158916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158917⟩, True.intro⟩, step158918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106107 : Forces 17 181 16 [1,3,0,13,0,8,12,11,15,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step133881
  decide +kernel

theorem step106108 : Forces 17 181 16 [1,3,0,13,0,8,12,11,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step106109 : Forces 17 181 16 [1,3,0,13,0,8,12,11,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step85912 : Forces 17 181 15 [1,3,0,13,0,8,12,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106105⟩, True.intro⟩, step106106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106107⟩, True.intro⟩, step106108⟩, True.intro⟩, step106109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69774 : Forces 17 181 14 [1,3,0,13,0,8,12,11,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step85912
  decide +kernel

theorem step69775 : Forces 17 181 14 [1,3,0,0,13,8,12,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(140,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(141,p 0x2141ac427ad46cc4a05a4e292614929134618830c2),(140,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(175,p 0x2141ac3e6ad464c4a0524e292612929134618830c2),(106,p 0x8506b0c98b515292812938d24418820c2),(596,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step69776 : Forces 17 181 14 [1,3,0,0,0,8,12,11,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step69777 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,10,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step69778 : Forces 17 181 14 [1,3,0,0,0,8,12,11,0,10,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step50389 : Forces 17 181 13 [1,3,0,0,0,8,12,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69773⟩, step69774⟩, step69775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69776⟩, True.intro⟩, step69777⟩, True.intro⟩, step69778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69779 : Forces 17 181 14 [1,3,0,0,0,8,0,11,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step69780 : Forces 17 181 14 [1,3,13,0,0,8,0,11,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step69781 : Forces 17 181 14 [1,3,0,13,0,8,0,11,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step69782 : Forces 17 181 14 [1,3,0,0,13,8,0,11,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(33,p 0x2141ac426ad4316918b41728e612729134618830c2),(455,p 0x2141ac426ad4316918b41728e612728f34618830c2),(33,p 0x2141ac3a6ad4316916b41528e612728f34618830c2),(179,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(32,p 0x2141ac3662d4316916b41524e610728f34518828c2),(82,p 0x10a0d619316a16b49524e610728d24418820c2),(382,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step69783 : Forces 17 181 14 [1,3,0,0,0,8,13,11,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step69784 : Forces 17 181 14 [1,3,0,0,0,8,0,11,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step69785 : Forces 17 181 14 [1,3,0,0,0,8,0,11,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step50390 : Forces 17 181 13 [1,3,0,0,0,8,0,11,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step69779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69780⟩, step69781⟩, step69782⟩, True.intro⟩, step69783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69784⟩, True.intro⟩, step69785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50391 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 9997 [(69,p 0x42835841ab20d51b31283259cc4d134618830c2),(219,p 0x42835841ab1ed51931282e51cc4cf34618830c2),(82,p 0x42835841ab1ed51931282e51cc44f34618830c2),(288,p 0x42835841ab1ad51931282e51cc44f34618830c2),(69,p 0xe9ad61525282241cc34b24418820c2),(110,p 0xd9ad61525282241cc34b24418820c2),(68,p 0xd9ad61525282241cc34924418820c2),(206,p 0x25292239cc3491c318818c2)] ?_
  decide +kernel

theorem step50392 : Forces 17 181 13 [1,3,0,0,0,8,0,11,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step27574 : Forces 17 181 12 [1,3,0,0,0,8,0,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step50385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50386⟩, step50387⟩, step50388⟩, True.intro⟩, step50389⟩, True.intro⟩, step50390⟩, True.intro⟩, step50391⟩, True.intro⟩, step50392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
