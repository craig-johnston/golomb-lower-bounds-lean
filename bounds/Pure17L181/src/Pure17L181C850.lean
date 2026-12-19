import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27776 : Forces 17 181 12 [1,3,0,0,0,0,8,0,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step27777 : Forces 17 181 12 [1,3,11,0,0,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step50719 : Forces 17 181 13 [1,3,0,11,0,0,8,0,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step50720 : Forces 17 181 13 [1,3,12,11,0,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step50721 : Forces 17 181 13 [1,3,0,11,12,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(115,p 0x42835884e5a8cb2620e54931441883c718838c2),(72,p 0x42835874d5a8cb25a0e4c8314398834518828c2),(632,p 0x42835874d5a8cae520e4c8314398834518828c2),(72,p 0x4283586cc5a8cae520e4c8314398834518828c2),(86,p 0xc98b5154c841c398c24418820c2)] ?_
  decide +kernel

theorem step70085 : Forces 17 181 14 [1,3,0,11,0,12,8,0,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70086 : Forces 17 181 14 [1,3,13,11,0,12,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70087 : Forces 17 181 14 [1,3,0,11,13,12,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step106275 : Forces 17 181 16 [1,3,0,11,0,12,8,13,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106276 : Forces 17 181 16 [1,3,15,11,0,12,8,13,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cd619316a2a525025271e3148),(1,p 0x74d6b0c98b51525281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step106277 : Forces 17 181 16 [1,3,0,11,15,12,8,13,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106278 : Forces 17 181 16 [1,3,0,11,0,12,8,13,15,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(209,p 0x2141ac3662d431691e314824418820c2),(208,p 0xe9ad619316a1a294824418820c2),(1042,p 0x5ad6)] ?_
  decide +kernel

theorem step106279 : Forces 17 181 16 [1,3,0,11,0,12,8,13,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step106280 : Forces 17 181 16 [1,3,0,11,0,12,8,13,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step86049 : Forces 17 181 15 [1,3,0,11,0,12,8,13,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106276⟩, True.intro⟩, step106277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106278⟩, True.intro⟩, step106279⟩, True.intro⟩, step106280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70088 : Forces 17 181 14 [1,3,0,11,0,12,8,13,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86049
  decide +kernel

theorem step70089 : Forces 17 181 14 [1,3,0,11,0,12,8,0,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(184,p 0x2141ac4282d4356932620e2d062641483c718838c2),(553,p 0x2141ac3662d431692e520e25061e39482c518828c2),(79,p 0x2141ac3662d431692a520e25061e39482c518828c2),(131,p 0x2141ac3662d431692a520e25061e31482c418820c2),(211,p 0x18b588420294a1c318818c2)] ?_
  decide +kernel

theorem step70090 : Forces 17 181 14 [1,3,0,11,0,12,8,0,0,10,13,6,0,9,5,2] [] Required := by
  refine priced 10007 [(489,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(35,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(122,p 0x10a0d60d6acbaa4a0e21061e314824418820c2),(471,p 0x2642101c318818c2)] ?_
  decide +kernel

theorem step70091 : Forces 17 181 14 [1,3,0,11,0,12,8,0,0,10,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step50722 : Forces 17 181 13 [1,3,0,11,0,12,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70086⟩, True.intro⟩, step70087⟩, True.intro⟩, True.intro⟩, step70088⟩, step70089⟩, True.intro⟩, step70090⟩, True.intro⟩, step70091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70092 : Forces 17 181 14 [1,3,0,11,0,0,8,12,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step70093 : Forces 17 181 14 [1,3,13,11,0,0,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70094 : Forces 17 181 14 [1,3,0,11,13,0,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(106,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(159,p 0x2141ac3a6ad464c4a0524e4c8314398834518828c2),(476,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(158,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(106,p 0xd6b4c98b51525281e318a24418820c2)] ?_
  decide +kernel

theorem step106281 : Forces 17 181 16 [1,3,0,11,0,13,8,12,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106282 : Forces 17 181 16 [1,3,15,11,0,13,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cd619316a2a525025271e3148),(1,p 0x74d6b0c98b51525281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step106283 : Forces 17 181 16 [1,3,0,11,15,13,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106284 : Forces 17 181 16 [1,3,0,11,0,13,8,12,15,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(209,p 0x2141ac3662d431691e314824418820c2),(208,p 0xe9ad619316a1a294824418820c2),(1042,p 0x5ad6)] ?_
  decide +kernel

theorem step106285 : Forces 17 181 16 [1,3,0,11,0,13,8,12,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106286 : Forces 17 181 16 [1,3,0,11,0,13,8,12,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step86050 : Forces 17 181 15 [1,3,0,11,0,13,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106282⟩, True.intro⟩, step106283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106284⟩, True.intro⟩, step106285⟩, True.intro⟩, step106286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70095 : Forces 17 181 14 [1,3,0,11,0,13,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86050
  decide +kernel

theorem step70096 : Forces 17 181 14 [1,3,0,11,0,0,8,12,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(320,p 0x2141ac3a6ad4316918b40b59caa239482c518828c2),(228,p 0x10a0d61b316a18b48b5a0aa239482c518828c2),(320,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(274,p 0x84d6b0c98b50b5a489e294824418820c2),(45,p 0x6cd6b0c98b50b5a489a294824418820c2),(46,p 0x366b5864c5a8796294824418820c2)] ?_
  decide +kernel

theorem step70097 : Forces 17 181 14 [1,3,0,11,0,0,8,12,0,10,13,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step70098 : Forces 17 181 14 [1,3,0,11,0,0,8,12,0,10,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step50723 : Forces 17 181 13 [1,3,0,11,0,0,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70093⟩, True.intro⟩, step70094⟩, step70095⟩, True.intro⟩, True.intro⟩, step70096⟩, True.intro⟩, step70097⟩, True.intro⟩, step70098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50724 : Forces 17 181 13 [1,3,0,11,0,0,8,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(145,p 0x4283588505a86ad264c41cba641483c718838c2),(725,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(144,p 0x4273586cc5a862d254a41c89e31482c418820c2),(290,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step50725 : Forces 17 181 13 [1,3,0,11,0,0,8,0,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 10005 [(75,p 0x42835841ab20d51b64c41cba641483c718838c2),(373,p 0x42835841ab1ed51b64c41caa241483c618830c2),(224,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(298,p 0x1ad6954c841c796294824418820c2)] ?_
  decide +kernel

theorem step50726 : Forces 17 181 13 [1,3,0,11,0,0,8,0,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step27778 : Forces 17 181 12 [1,3,0,11,0,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step50719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50720⟩, True.intro⟩, step50721⟩, step50722⟩, True.intro⟩, step50723⟩, step50724⟩, True.intro⟩, step50725⟩, True.intro⟩, step50726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27779 : Forces 17 181 12 [1,3,0,0,11,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(273,p 0x8506b10a0b51b64c41ca9462913c718838c2),(219,p 0x8506b0e9ab5195ca41c990628f2c518828c2),(218,p 0x8506b0d98b51954a41c990628d2c518828c2),(110,p 0x8506b0d98b51954a41c890628d2c518828c2),(218,p 0x16b59321080c63091c318818c2),(110,p 0x5ad64c8420318c1c318818c2)] ?_
  decide +kernel

theorem step50727 : Forces 17 181 13 [1,3,0,0,0,11,8,0,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step50728 : Forces 17 181 13 [1,3,12,0,0,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step70099 : Forces 17 181 14 [1,3,0,12,0,11,8,0,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70100 : Forces 17 181 14 [1,3,13,12,0,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70101 : Forces 17 181 14 [1,3,0,12,13,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step106287 : Forces 17 181 16 [1,3,0,12,0,11,8,13,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106288 : Forces 17 181 16 [1,3,15,12,0,11,8,13,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step106289 : Forces 17 181 16 [1,3,0,12,15,11,8,13,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106290 : Forces 17 181 16 [1,3,0,12,0,11,8,13,15,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(209,p 0x2141ac3662d431691e314824418820c2),(208,p 0xe9ad619316a1a294824418820c2),(1042,p 0x5ad6)] ?_
  decide +kernel

theorem step106291 : Forces 17 181 16 [1,3,0,12,0,11,8,13,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step106292 : Forces 17 181 16 [1,3,0,12,0,11,8,13,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step86051 : Forces 17 181 15 [1,3,0,12,0,11,8,13,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106288⟩, True.intro⟩, step106289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106290⟩, True.intro⟩, step106291⟩, True.intro⟩, step106292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70102 : Forces 17 181 14 [1,3,0,12,0,11,8,13,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86051
  decide +kernel

theorem step106293 : Forces 17 181 16 [1,3,0,12,0,11,8,0,13,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106294 : Forces 17 181 16 [1,3,15,12,0,11,8,0,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step106295 : Forces 17 181 16 [1,3,0,12,15,11,8,0,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 102 [(4,p 0x10a0d621396a1ab4992d0714830941442083c718838c2),(1,p 0x8506b0e9ab50c5a4b94838a4184a0a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step106296 : Forces 17 181 16 [1,3,0,12,0,11,8,15,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step106297 : Forces 17 181 16 [1,3,0,12,0,11,8,0,13,10,15,6,0,9,5,2] [] Required := by
  refine priced 9999 [(417,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(59,p 0x8506b0835635aa32520e290622394834618830c2),(238,p 0x42835835ab2a4a0e25061e314824418820c2),(536,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step106298 : Forces 17 181 16 [1,3,0,12,0,11,8,0,13,10,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step86052 : Forces 17 181 15 [1,3,0,12,0,11,8,0,13,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106294⟩, True.intro⟩, step106295⟩, True.intro⟩, True.intro⟩, step106296⟩, True.intro⟩, True.intro⟩, step106297⟩, True.intro⟩, step106298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70103 : Forces 17 181 14 [1,3,0,12,0,11,8,0,13,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86052
  decide +kernel

theorem step70104 : Forces 17 181 14 [1,3,0,12,0,11,8,0,0,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70105 : Forces 17 181 14 [1,3,0,12,0,11,8,0,0,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step50729 : Forces 17 181 13 [1,3,0,12,0,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70100⟩, True.intro⟩, step70101⟩, True.intro⟩, True.intro⟩, step70102⟩, step70103⟩, True.intro⟩, step70104⟩, True.intro⟩, step70105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50730 : Forces 17 181 13 [1,3,0,0,12,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(341,p 0x4283588505a8db2620e29061482913c718838c2),(151,p 0x42835874d5a8cae520e290610828f34518828c2),(152,p 0x4283586cc5a8caa520e250610828f2c518828c2),(76,p 0x4283586cc5a8baa520e250610828d2c418820c2),(492,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step70106 : Forces 17 181 14 [1,3,0,0,0,11,8,12,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70107 : Forces 17 181 14 [1,3,13,0,0,11,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106299 : Forces 17 181 16 [1,3,0,13,0,11,8,12,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106300 : Forces 17 181 16 [1,3,15,13,0,11,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step106301 : Forces 17 181 16 [1,3,0,13,15,11,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106302 : Forces 17 181 16 [1,3,0,13,0,11,8,12,15,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(209,p 0x2141ac3662d431691e314824418820c2),(208,p 0xe9ad619316a1a294824418820c2),(1042,p 0x5ad6)] ?_
  decide +kernel

theorem step106303 : Forces 17 181 16 [1,3,0,13,0,11,8,12,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step106304 : Forces 17 181 16 [1,3,0,13,0,11,8,12,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step86053 : Forces 17 181 15 [1,3,0,13,0,11,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106300⟩, True.intro⟩, step106301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106302⟩, True.intro⟩, step106303⟩, True.intro⟩, step106304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70108 : Forces 17 181 14 [1,3,0,13,0,11,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86053
  decide +kernel

theorem step70109 : Forces 17 181 14 [1,3,0,0,13,11,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(244,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(203,p 0x2141ac4272d464c4a0624e29261492913c718838c2),(244,p 0x10a0d61b316a2e5250292712930d2c418820c2),(41,p 0x8506b0d98b515292812938d24418820c2),(447,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step70110 : Forces 17 181 14 [1,3,0,0,0,11,8,12,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70111 : Forces 17 181 14 [1,3,0,0,0,11,8,12,0,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70112 : Forces 17 181 14 [1,3,0,0,0,11,8,12,0,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step50731 : Forces 17 181 13 [1,3,0,0,0,11,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70107⟩, step70108⟩, step70109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70110⟩, True.intro⟩, step70111⟩, True.intro⟩, step70112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70113 : Forces 17 181 14 [1,3,0,0,0,11,8,0,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step70114 : Forces 17 181 14 [1,3,13,0,0,11,8,0,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70115 : Forces 17 181 14 [1,3,0,13,0,11,8,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(25,p 0x2141ac4282d4356932620e2d062a41483c718838c2),(172,p 0x2141ac4282d4356932620e2d062641483c718838c2),(271,p 0x2141ac3662d431692a520e25062239482c518828c2),(468,p 0x2141ac3662d431692a520e25061e39482c418820c2),(443,p 0x18b588420294a1c318818c2)] ?_
  decide +kernel

theorem step70116 : Forces 17 181 14 [1,3,0,0,13,11,8,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac4282d4396932620e29061482913c718838c2),(351,p 0x2141ac3662d431692a520e290610828f2c518828c2),(526,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step70117 : Forces 17 181 14 [1,3,0,0,0,11,8,13,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70118 : Forces 17 181 14 [1,3,0,0,0,11,8,0,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70119 : Forces 17 181 14 [1,3,0,0,0,11,8,0,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step50732 : Forces 17 181 13 [1,3,0,0,0,11,8,0,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70114⟩, step70115⟩, step70116⟩, True.intro⟩, True.intro⟩, step70117⟩, True.intro⟩, True.intro⟩, step70118⟩, True.intro⟩, step70119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50733 : Forces 17 181 13 [1,3,0,0,0,11,8,0,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 10006 [(78,p 0x42835841ab20d51d64c41c5a0c4d13c718838c2),(387,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(78,p 0x42835841ab20d51b64c41c5a0c44f34618830c2),(77,p 0xd6b4aa2420e2c91c318818c2),(155,p 0xd6b49a2420e2c91c318818c2),(388,p 0x35ad2642102c91c318818c2),(77,p 0xd6b499084091c318818c2)] ?_
  decide +kernel

theorem step50734 : Forces 17 181 13 [1,3,0,0,0,11,8,0,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step27780 : Forces 17 181 12 [1,3,0,0,0,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step50727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50728⟩, step50729⟩, step50730⟩, True.intro⟩, True.intro⟩, step50731⟩, step50732⟩, True.intro⟩, step50733⟩, True.intro⟩, step50734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50735 : Forces 17 181 13 [1,3,0,0,0,0,8,11,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step50736 : Forces 17 181 13 [1,3,12,0,0,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step70120 : Forces 17 181 14 [1,3,0,12,0,0,8,11,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step70121 : Forces 17 181 14 [1,3,13,12,0,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step70122 : Forces 17 181 14 [1,3,0,12,13,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(106,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(159,p 0x2141ac3a6ad464c4a0524e4c8314398834518828c2),(476,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(158,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(106,p 0xd6b4c98b51525281e318a24418820c2)] ?_
  decide +kernel

theorem step106305 : Forces 17 181 16 [1,3,0,12,0,13,8,11,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106306 : Forces 17 181 16 [1,3,15,12,0,13,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step106307 : Forces 17 181 16 [1,3,0,12,15,13,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106308 : Forces 17 181 16 [1,3,0,12,0,13,8,11,15,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(209,p 0x2141ac3662d431691e314824418820c2),(208,p 0xe9ad619316a1a294824418820c2),(1042,p 0x5ad6)] ?_
  decide +kernel

theorem step106309 : Forces 17 181 16 [1,3,0,12,0,13,8,11,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106310 : Forces 17 181 16 [1,3,0,12,0,13,8,11,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step86054 : Forces 17 181 15 [1,3,0,12,0,13,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106306⟩, True.intro⟩, step106307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106308⟩, True.intro⟩, step106309⟩, True.intro⟩, step106310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70123 : Forces 17 181 14 [1,3,0,12,0,13,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86054
  decide +kernel

theorem step70124 : Forces 17 181 14 [1,3,0,12,0,0,8,11,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(320,p 0x2141ac3a6ad4316918b40b59caa239482c518828c2),(228,p 0x10a0d61b316a18b48b5a0aa239482c518828c2),(320,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(274,p 0x84d6b0c98b50b5a489e294824418820c2),(45,p 0x6cd6b0c98b50b5a489a294824418820c2),(46,p 0x366b5864c5a8796294824418820c2)] ?_
  decide +kernel

theorem step70125 : Forces 17 181 14 [1,3,0,12,0,0,8,11,0,10,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70126 : Forces 17 181 14 [1,3,0,12,0,0,8,11,0,10,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step50737 : Forces 17 181 13 [1,3,0,12,0,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70121⟩, True.intro⟩, step70122⟩, step70123⟩, True.intro⟩, True.intro⟩, step70124⟩, True.intro⟩, step70125⟩, True.intro⟩, step70126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50738 : Forces 17 181 13 [1,3,0,0,12,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10006 [(261,p 0x4283588505a8d98940c49ca9462913c718838c2),(82,p 0x42835874d5a8c96940a49c990628f2c518828c2),(82,p 0x42835874d5a8c94940a49c990628d2c518828c2),(412,p 0x4283586cc5a8c94940a49c990628d2c518828c2),(55,p 0xd6b462d625290e63091c318818c2),(247,p 0x62d625290c63091c318818c2)] ?_
  decide +kernel

theorem step70127 : Forces 17 181 14 [1,3,0,0,0,12,8,11,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70128 : Forces 17 181 14 [1,3,13,0,0,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106311 : Forces 17 181 16 [1,3,0,13,0,12,8,11,0,10,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106312 : Forces 17 181 16 [1,3,15,13,0,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step106313 : Forces 17 181 16 [1,3,0,13,15,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step106314 : Forces 17 181 16 [1,3,0,13,0,12,8,11,15,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(209,p 0x2141ac3662d431691e314824418820c2),(208,p 0xe9ad619316a1a294824418820c2),(1042,p 0x5ad6)] ?_
  decide +kernel

theorem step106315 : Forces 17 181 16 [1,3,0,13,0,12,8,11,0,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step106316 : Forces 17 181 16 [1,3,0,13,0,12,8,11,0,10,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step86055 : Forces 17 181 15 [1,3,0,13,0,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106312⟩, True.intro⟩, step106313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106314⟩, True.intro⟩, step106315⟩, True.intro⟩, step106316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70129 : Forces 17 181 14 [1,3,0,13,0,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86055
  decide +kernel

theorem step70130 : Forces 17 181 14 [1,3,0,0,13,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(244,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(203,p 0x2141ac4272d464c4a0624e29261492913c718838c2),(244,p 0x10a0d61b316a2e5250292712930d2c418820c2),(41,p 0x8506b0d98b515292812938d24418820c2),(447,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step70131 : Forces 17 181 14 [1,3,0,0,0,12,8,11,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70132 : Forces 17 181 14 [1,3,0,0,0,12,8,11,0,10,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70133 : Forces 17 181 14 [1,3,0,0,0,12,8,11,0,10,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step50739 : Forces 17 181 13 [1,3,0,0,0,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step70127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70128⟩, step70129⟩, step70130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70131⟩, True.intro⟩, step70132⟩, True.intro⟩, step70133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50740 : Forces 17 181 13 [1,3,0,0,0,0,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(94,p 0x42835874d5a862d2316818b3954cf2c518828c2),(282,p 0x42835874d5a862d2316816b3954cf2c518828c2),(93,p 0x2141ac3662d4316916b4154cf2c518828c2),(94,p 0x2141ac3662d4316916b41544f2c518828c2),(282,p 0x2141ac3662d4316916b41344d2c518828c2),(282,p 0x109ad619316a16b4913cb24418820c2),(235,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step50741 : Forces 17 181 13 [1,3,0,0,0,0,8,11,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 10006 [(417,p 0x42835841ab20d51b31281893974d13c718838c2),(119,p 0x42835841ab20d51b312818939544f2c518828c2),(893,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step50742 : Forces 17 181 13 [1,3,0,0,0,0,8,11,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step27781 : Forces 17 181 12 [1,3,0,0,0,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step50735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50736⟩, step50737⟩, step50738⟩, step50739⟩, True.intro⟩, True.intro⟩, step50740⟩, True.intro⟩, step50741⟩, True.intro⟩, step50742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50743 : Forces 17 181 13 [1,3,0,0,0,0,8,0,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step50744 : Forces 17 181 13 [1,3,12,0,0,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step50745 : Forces 17 181 13 [1,3,0,12,0,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(145,p 0x4283588505a86ad264c41cba641483c718838c2),(725,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(144,p 0x4273586cc5a862d254a41c89e31482c418820c2),(290,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step50746 : Forces 17 181 13 [1,3,0,0,12,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x4283588505a872d264c41ca9462913c718838c2),(555,p 0x4283586cc5a862d254a41c990628d2c518828c2),(278,p 0x62d621080c63091c318818c2)] ?_
  decide +kernel

theorem step50747 : Forces 17 181 13 [1,3,0,0,0,12,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(157,p 0x4283588505a872d264c41c5a0c5513c718838c2),(104,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(78,p 0x4283586cc5a862d254a41c4a0c44f2c518828c2),(235,p 0x4283586cc5a862d254a41c4a0c3cf2c518828c2),(288,p 0x4283586cc5a862d254a41c4a0c3cd2c418820c2),(417,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step50748 : Forces 17 181 13 [1,3,0,0,0,0,8,12,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(94,p 0x42835874d5a862d2316818b3954cf2c518828c2),(282,p 0x42835874d5a862d2316816b3954cf2c518828c2),(93,p 0x2141ac3662d4316916b4154cf2c518828c2),(94,p 0x2141ac3662d4316916b41544f2c518828c2),(282,p 0x2141ac3662d4316916b41344d2c518828c2),(282,p 0x109ad619316a16b4913cb24418820c2),(235,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step50749 : Forces 17 181 13 [1,3,0,0,0,0,8,0,11,10,12,6,0,9,5,2] [] Required := by
  refine priced 10001 [(189,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(70,p 0x42835841ab20d50d6a4c9883954d13c718838c2),(190,p 0x42835841ab20d50d6a4c9883954cf3c618830c2),(50,p 0x2141ac20d58d6a8c96839344f2c518828c2),(89,p 0x2141ac1cd58d6a8c96839344f2c518828c2),(50,p 0x2141ac1cd58d6a8c9483933cf2c518828c2),(648,p 0x10840d2c91c318818c2)] ?_
  decide +kernel

theorem step50750 : Forces 17 181 13 [1,3,0,0,0,0,8,0,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step27782 : Forces 17 181 12 [1,3,0,0,0,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step50743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50744⟩, step50745⟩, step50746⟩, step50747⟩, True.intro⟩, step50748⟩, True.intro⟩, True.intro⟩, step50749⟩, True.intro⟩, step50750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27783 : Forces 17 181 12 [1,3,0,0,0,0,8,0,0,10,11,6,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b0835641aa36c9883974d13c718838c2),(1,p 0x8506b0835635aa32c94839344f2c518828c2),(2,p 0x35ad2a890838f2c91c318818c2),(1,p 0xd6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step27784 : Forces 17 181 12 [1,3,0,0,0,0,8,0,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11170 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step27776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27777⟩, step27778⟩, step27779⟩, step27780⟩, True.intro⟩, step27781⟩, step27782⟩, True.intro⟩, step27783⟩, True.intro⟩, step27784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11171 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 10 12 13 16 16 ?_
  decide +kernel

theorem step11172 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 11 13 13 16 16 ?_
  decide +kernel

theorem step3849 : Forces 17 181 10 [1,3,0,0,0,0,0,8,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x86141ac42db262505d54cf34618830c2),(4,p 0x86141ac42db25a505d544f34618830c2),(12,p 0x86141ac3adb25a5055344f34518828c2),(8,p 0x86135ac32cae52504d13cb24418820c2),(4,p 0x84d6b4cae525244f3491c318818c2),(2,p 0x84d6b4baa4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11173 : Forces 17 181 11 [1,3,9,0,0,0,0,8,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d6216d931282eaa678c41862083102),(4,p 0x430a0d6216d92d282eaa278c41862083102),(12,p 0x430a0d61d6d92d282a9a278c41852082902),(8,p 0x4309ad61965729282689e58841842082102),(4,p 0x426b5a65729292279a2108),(2,p 0x426b5a5d525291e6962108)] ?_
  decide +kernel

theorem step11174 : Forces 17 181 11 [1,3,9,10,0,0,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x218506b0eb6c9694154d11ca40c51852882942),(769,p 0x10b66b586575494a089e314a)] ?_
  decide +kernel

theorem step11175 : Forces 17 181 11 [1,3,9,0,10,0,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(69,p 0x218506b10b6c98941754931488e41862083102),(252,p 0x218506b10b6c98941754931478c41862083102),(46,p 0x218506b10b6c9894154c931478c41862083102),(138,p 0x218506b0eb6c9694154c831468c41852082902),(137,p 0x218506b0db2c9694154c831468a41852082902),(138,p 0x218506b0db2c96941544831468a41852082902),(137,p 0x218506b0db2b94941544831468a41852082902),(505,p 0x1ce717294a1e318c)] ?_
  decide +kernel

end Pure17L181
