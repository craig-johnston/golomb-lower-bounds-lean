import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27497 : Forces 17 181 12 [1,3,0,0,0,8,10,0,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41c520c4cf34618830c2),(4,p 0x218506b109ab5195cb41c520c44f34618830c2),(12,p 0x218506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x2184d6b0c98b51754941c420c3cb24418820c2),(4,p 0x426b5a64b5a8aa2420e3491c318818c2),(2,p 0x426b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step50169 : Forces 17 181 13 [1,3,11,0,0,8,10,0,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step50170 : Forces 17 181 13 [1,3,11,12,0,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step50171 : Forces 17 181 13 [1,3,11,0,12,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(377,p 0x86141ac4272d46d92d0714830a41488e41872083902),(189,p 0x86141ac426ad4659290714830941478e41872083902),(566,p 0x85b35ac18b59544841c2108),(377,p 0x10b66b582d6b264210)] ?_
  decide +kernel

theorem step69422 : Forces 17 181 14 [1,3,11,0,0,8,10,12,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69423 : Forces 17 181 14 [1,3,11,13,0,8,10,12,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step69424 : Forces 17 181 14 [1,3,11,0,13,8,10,12,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0x430a0d621396a3262502d2714930a49488e41872083902),(435,p 0x430a0d621356a3262502d2714930949478c41862083102),(652,p 0x85b35ac16b5894a42108)] ?_
  decide +kernel

theorem step69425 : Forces 17 181 14 [1,3,11,0,0,8,10,12,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step69426 : Forces 17 181 14 [1,3,11,0,0,8,10,12,0,9,13,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step69427 : Forces 17 181 14 [1,3,11,0,0,8,10,12,0,9,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step69428 : Forces 17 181 14 [1,3,11,0,0,8,10,12,0,9,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 18 ?_
  decide +kernel

theorem step50172 : Forces 17 181 13 [1,3,11,0,0,8,10,12,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69423⟩, step69424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69425⟩, True.intro⟩, step69426⟩, True.intro⟩, step69427⟩, step69428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69429 : Forces 17 181 14 [1,3,11,0,0,8,10,0,12,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step69430 : Forces 17 181 14 [1,3,11,13,0,8,10,0,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(111,p 0x430a0d621356a1ab4992d071483111ca40e51862883142),(778,p 0x430a0d61b356a18b497290714830f1ca40c51852882942),(111,p 0x85b35ac3262d44c841c314a),(444,p 0x2135ad18b588420294a)] ?_
  decide +kernel

theorem step69431 : Forces 17 181 14 [1,3,11,0,13,8,10,0,12,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step69432 : Forces 17 181 14 [1,3,11,0,0,8,10,13,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(279,p 0x218506b109cb50d5a462d031672688e41872083902),(209,p 0x10c283586cd5a862d22d682268a41852082902),(244,p 0x86141ac3662d431692268a41852082902),(139,p 0x42d9ad6192d6a1a48841842082102),(627,p 0x10b66b58316b162108)] ?_
  decide +kernel

theorem step69433 : Forces 17 181 14 [1,3,11,0,0,8,10,0,12,9,13,6,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(303,p 0x430a0d6106ac735435a9325a0e29062278c41862083102),(23,p 0x218506b0735635aa32520e25062278c41862083102),(186,p 0x42d9ad61321071a58841842082102),(117,p 0x109ad69121071a2108),(361,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step69434 : Forces 17 181 14 [1,3,11,0,0,8,10,0,12,9,0,6,13,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x42839a41cc426ad4356932520e29062678c41862083102),(322,p 0x42839a41cc3a6ad431692a520e25062268a41852082902),(323,p 0x42839a41cc366ad431692a520e25061e68a41852082902)] ?_
  decide +kernel

theorem step69435 : Forces 17 181 14 [1,3,11,0,0,8,10,0,12,9,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 18 ?_
  decide +kernel

theorem step50173 : Forces 17 181 13 [1,3,11,0,0,8,10,0,12,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69430⟩, step69431⟩, True.intro⟩, True.intro⟩, step69432⟩, True.intro⟩, True.intro⟩, step69433⟩, True.intro⟩, step69434⟩, step69435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50174 : Forces 17 181 13 [1,3,11,0,0,8,10,0,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50175 : Forces 17 181 13 [1,3,11,0,0,8,10,0,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step50176 : Forces 17 181 13 [1,3,11,0,0,8,10,0,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step27498 : Forces 17 181 12 [1,3,11,0,0,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50170⟩, step50171⟩, True.intro⟩, True.intro⟩, step50172⟩, step50173⟩, True.intro⟩, step50174⟩, True.intro⟩, step50175⟩, step50176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50177 : Forces 17 181 13 [1,3,0,11,0,8,10,0,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e290626394834618830c2),(4,p 0x10c2835884d5a8cae5a0e290622394834618830c2),(12,p 0x10c2835874d5a8cae520e250622394834518828c2),(8,p 0x10c26b5864c5a8baa4a0e21061e294824418820c2),(4,p 0x84d6b4c96b51544841c314a1c318818c2),(2,p 0x84d6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step50178 : Forces 17 181 13 [1,3,12,11,0,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step50179 : Forces 17 181 13 [1,3,0,11,12,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x86141ac4282d46d9310716830941442083c718838c2),(41,p 0x430a0d621396a32c96838a4184a0a34618830c2),(16,p 0x430a0d621396a32c96838a418420a34618830c2),(106,p 0x430a0d621396a32c94838a418420a34618830c2),(58,p 0x430a0d621356a32c94838a418420a34618830c2),(90,p 0x430a0d61f356a32c94838a418420a34618830c2),(16,p 0x430a0d61f356a32c94838a418420a34518828c2),(344,p 0x430a0d61b316a32a948389418420a2c518828c2),(24,p 0x218506b0d98b51954a41c4a0c2c418820c2),(115,p 0x10b66b5864b5a8aa6420e24318818c2),(24,p 0x109ad68c5acaa2420e24318818c2),(33,p 0x109ad68c5acaa2420e1c318818c2),(25,p 0x20e70c5ac9a2420e1c318818c2),(90,p 0x839c2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step50180 : Forces 17 181 13 [1,3,0,11,0,8,10,12,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(249,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(290,p 0x86141ac366ad464b4a0524e292622394834518828c2),(125,p 0x86141ac3662d45ca4a0524e25261e31482c418820c2),(166,p 0x4309cd619316a2a525025271e314824418820c2),(249,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step50181 : Forces 17 181 13 [1,3,0,11,0,8,10,0,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(168,p 0x86141ac4282d4356932620e2d062641483c718838c2),(92,p 0x86141ac4272d4356932620e2d062641483c718838c2),(433,p 0x86141ac3662d431692a520e25061e39482c518828c2),(162,p 0x86141ac3662d431692a520e25061e314824418820c2),(206,p 0x42d9ad619316a26420e21061a294824418820c2)] ?_
  decide +kernel

theorem step50182 : Forces 17 181 13 [1,3,0,11,0,8,10,0,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50183 : Forces 17 181 13 [1,3,0,11,0,8,10,0,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step69436 : Forces 17 181 14 [1,3,0,11,0,8,10,0,0,9,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step69437 : Forces 17 181 14 [1,3,13,11,0,8,10,0,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step69438 : Forces 17 181 14 [1,3,0,11,13,8,10,0,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step69439 : Forces 17 181 14 [1,3,0,11,0,8,10,13,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 10004 [(109,p 0x2141ac4282d46cc4a0624e2d262641483c718838c2),(543,p 0x2141ac3a6ad464b4a0524e292622394834518828c2),(109,p 0x2141ac3a6ad464b4a0524e29262239482c518828c2),(326,p 0x74d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step85782 : Forces 17 181 15 [1,3,0,11,0,8,10,0,13,9,0,6,0,12,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85783 : Forces 17 181 15 [1,3,14,11,0,8,10,0,13,9,0,6,0,12,5,2] [] Required := by
  refine collision 1 3 13 15 17 ?_
  decide +kernel

theorem step85784 : Forces 17 181 15 [1,3,0,11,14,8,10,0,13,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step85785 : Forces 17 181 15 [1,3,0,11,0,8,10,14,13,9,0,6,0,12,5,2] [] Required := by
  refine priced 10003 [(94,p 0x10a0d621416a1ab48c5a062ce31662641483c718838c2),(496,p 0x42835874d5a862d2316822394834618830c2),(271,p 0x2141ac3662d431691e314824418820c2),(169,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85786 : Forces 17 181 15 [1,3,0,11,0,8,10,0,13,9,14,6,0,12,5,2] [] Required := by
  refine priced 10002 [(365,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(229,p 0x8506b0835635aa2e5a0e290622394834618830c2),(91,p 0x42835835ab2a4a0e25061e314824418820c2),(411,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step85787 : Forces 17 181 15 [1,3,0,11,0,8,10,0,13,9,0,6,14,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step69440 : Forces 17 181 14 [1,3,0,11,0,8,10,0,13,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step85782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85783⟩, True.intro⟩, step85784⟩, True.intro⟩, True.intro⟩, step85785⟩, True.intro⟩, True.intro⟩, step85786⟩, True.intro⟩, step85787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69441 : Forces 17 181 14 [1,3,0,11,0,8,10,0,0,9,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step69442 : Forces 17 181 14 [1,3,0,11,0,8,10,0,0,9,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step50184 : Forces 17 181 13 [1,3,0,11,0,8,10,0,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step69436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69437⟩, True.intro⟩, step69438⟩, True.intro⟩, True.intro⟩, step69439⟩, step69440⟩, True.intro⟩, step69441⟩, True.intro⟩, step69442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27499 : Forces 17 181 12 [1,3,0,11,0,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50178⟩, True.intro⟩, step50179⟩, True.intro⟩, True.intro⟩, step50180⟩, step50181⟩, True.intro⟩, step50182⟩, True.intro⟩, step50183⟩, step50184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27500 : Forces 17 181 12 [1,3,0,0,11,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(465,p 0x10c2835884f5a8db25a0e29061482913c718838c2),(233,p 0x10c283586cc5a8caa520e250610828d2c418820c2),(465,p 0x109ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step50185 : Forces 17 181 13 [1,3,0,0,0,8,10,11,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69443 : Forces 17 181 14 [1,3,12,0,0,8,10,11,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69444 : Forces 17 181 14 [1,3,12,13,0,8,10,11,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step69445 : Forces 17 181 14 [1,3,12,0,13,8,10,11,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step69446 : Forces 17 181 14 [1,3,12,0,0,8,10,11,13,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69447 : Forces 17 181 14 [1,3,12,0,0,8,10,11,0,9,13,6,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x430a0d6106ac83546cc4a0624e2d262688e41872083902),(303,p 0x430a0d6106ac73546cc4a05a4e29262278c41862083102),(23,p 0x430a0d60e6ac6b5464c4a0524e25262278c41862083102),(186,p 0x42d9ad61525281a58841842082102),(117,p 0x426b5a29291a2108),(361,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step69448 : Forces 17 181 14 [1,3,12,0,0,8,10,11,0,9,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step69449 : Forces 17 181 14 [1,3,12,0,0,8,10,11,0,9,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 18 ?_
  decide +kernel

theorem step50186 : Forces 17 181 13 [1,3,12,0,0,8,10,11,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69444⟩, step69445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69446⟩, True.intro⟩, step69447⟩, True.intro⟩, step69448⟩, step69449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50187 : Forces 17 181 13 [1,3,0,12,0,8,10,11,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(249,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(290,p 0x86141ac366ad464b4a0524e292622394834518828c2),(125,p 0x86141ac3662d45ca4a0524e25261e31482c418820c2),(166,p 0x4309cd619316a2a525025271e314824418820c2),(249,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step50188 : Forces 17 181 13 [1,3,0,0,12,8,10,11,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(432,p 0x86141ac427ad46cc4a05a4e29261492913c718838c2),(109,p 0x86141ac3a6ad464b4a0524e292612928f34618830c2),(108,p 0x430a0d61b316a2e5250292712930d2c418820c2),(216,p 0x10ba6b5864b5a8a9294091c318818c2),(270,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step50189 : Forces 17 181 13 [1,3,0,0,0,8,10,11,12,9,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step50190 : Forces 17 181 13 [1,3,0,0,0,8,10,11,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50191 : Forces 17 181 13 [1,3,0,0,0,8,10,11,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step69450 : Forces 17 181 14 [1,3,0,0,0,8,10,11,0,9,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69451 : Forces 17 181 14 [1,3,13,0,0,8,10,11,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step85788 : Forces 17 181 15 [1,3,0,13,0,8,10,11,0,9,0,6,0,12,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step85789 : Forces 17 181 15 [1,3,14,13,0,8,10,11,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 1 3 13 15 17 ?_
  decide +kernel

theorem step85790 : Forces 17 181 15 [1,3,0,13,14,8,10,11,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step85791 : Forces 17 181 15 [1,3,0,13,0,8,10,11,14,9,0,6,0,12,5,2] [] Required := by
  refine priced 10003 [(94,p 0x10a0d621416a1ab48c5a062ce31662641483c718838c2),(496,p 0x42835874d5a862d2316822394834618830c2),(271,p 0x2141ac3662d431691e314824418820c2),(169,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85792 : Forces 17 181 15 [1,3,0,13,0,8,10,11,0,9,14,6,0,12,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step85793 : Forces 17 181 15 [1,3,0,13,0,8,10,11,0,9,0,6,14,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step69452 : Forces 17 181 14 [1,3,0,13,0,8,10,11,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step85788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85789⟩, True.intro⟩, step85790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85791⟩, True.intro⟩, step85792⟩, True.intro⟩, step85793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69453 : Forces 17 181 14 [1,3,0,0,13,8,10,11,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step69454 : Forces 17 181 14 [1,3,0,0,0,8,10,11,13,9,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(690,p 0x8506b0e9ab50c5a45ad044f34518828c2),(344,p 0x42735864c5a862d23cd24418820c2),(345,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step69455 : Forces 17 181 14 [1,3,0,0,0,8,10,11,0,9,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step69456 : Forces 17 181 14 [1,3,0,0,0,8,10,11,0,9,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step50192 : Forces 17 181 13 [1,3,0,0,0,8,10,11,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step69450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69451⟩, step69452⟩, step69453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69454⟩, True.intro⟩, step69455⟩, True.intro⟩, step69456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27501 : Forces 17 181 12 [1,3,0,0,0,8,10,11,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50186⟩, step50187⟩, step50188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50189⟩, True.intro⟩, step50190⟩, True.intro⟩, step50191⟩, step50192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50193 : Forces 17 181 13 [1,3,0,0,0,8,10,0,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41c520c4cf34618830c2),(4,p 0x10c2835884d5a862d25cb41c520c44f34618830c2),(12,p 0x10c2835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x10c26b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x109ad6992d6a22420e3491c318818c2),(2,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69457 : Forces 17 181 14 [1,3,12,0,0,8,10,0,11,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step69458 : Forces 17 181 14 [1,3,12,13,0,8,10,0,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(111,p 0x430a0d621356a1ab4992d071483111ca40e51862883142),(778,p 0x430a0d61b356a18b497290714830f1ca40c51852882942),(111,p 0x85b35ac3262d44c841c314a),(444,p 0x2135ad18b588420294a)] ?_
  decide +kernel

theorem step69459 : Forces 17 181 14 [1,3,12,0,13,8,10,0,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x430a0d621356a18b499290714830941478c41862083102),(1,p 0x739c)] ?_
  decide +kernel

theorem step69460 : Forces 17 181 14 [1,3,12,0,0,8,10,13,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69461 : Forces 17 181 14 [1,3,12,0,0,8,10,0,11,9,13,6,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(303,p 0x430a0d6106ac735435a9325a0e29062278c41862083102),(23,p 0x218506b0735635aa32520e25062278c41862083102),(186,p 0x42d9ad61321071a58841842082102),(117,p 0x109ad69121071a2108),(361,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step69462 : Forces 17 181 14 [1,3,12,0,0,8,10,0,11,9,0,6,13,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x42839a41cc426ad4356932520e29062678c41862083102),(322,p 0x42839a41cc3a6ad431692a520e25062268a41852082902),(323,p 0x42839a41cc366ad431692a520e25061e68a41852082902)] ?_
  decide +kernel

theorem step69463 : Forces 17 181 14 [1,3,12,0,0,8,10,0,11,9,0,6,0,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step50194 : Forces 17 181 13 [1,3,12,0,0,8,10,0,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69458⟩, step69459⟩, True.intro⟩, True.intro⟩, step69460⟩, True.intro⟩, True.intro⟩, step69461⟩, True.intro⟩, step69462⟩, step69463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50195 : Forces 17 181 13 [1,3,0,12,0,8,10,0,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(291,p 0x86141ac427ad4356932620e2d062641483c718838c2),(36,p 0x86141ac3a6ad4316932520e290622394834618830c2),(334,p 0x86141ac3662d431692a520e25061e39482c518828c2),(212,p 0x86141ac3662d431692a520e25061e31482c418820c2),(19,p 0x85b35ac325ad44c841c294a24418820c2),(200,p 0x20e70b5ac42101c318818c2)] ?_
  decide +kernel

theorem step50196 : Forces 17 181 13 [1,3,0,0,12,8,10,0,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step50197 : Forces 17 181 13 [1,3,0,0,0,8,10,12,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step50198 : Forces 17 181 13 [1,3,0,0,0,8,10,0,11,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50199 : Forces 17 181 13 [1,3,0,0,0,8,10,0,11,9,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step69464 : Forces 17 181 14 [1,3,0,0,0,8,10,0,11,9,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69465 : Forces 17 181 14 [1,3,13,0,0,8,10,0,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step85794 : Forces 17 181 15 [1,3,0,13,0,8,10,0,11,9,0,6,0,12,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85795 : Forces 17 181 15 [1,3,14,13,0,8,10,0,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 1 3 13 15 17 ?_
  decide +kernel

theorem step85796 : Forces 17 181 15 [1,3,0,13,14,8,10,0,11,9,0,6,0,12,5,2] [] Required := by
  refine priced 10001 [(123,p 0x10a0d621416a1ab499310716830941442083c718838c2),(41,p 0x8506b109cb50c5a4c96838a4184a0a34618830c2),(16,p 0x8506b109cb50c5a4c96838a418420a34618830c2),(106,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(58,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(90,p 0x8506b0f9ab50c5a4c94838a418420a34618830c2),(16,p 0x8506b0f9ab50c5a4c94838a418420a34518828c2),(344,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(24,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(115,p 0xd9ad6192d6a26420e24318818c2),(24,p 0x6b5a316b22420e24318818c2),(33,p 0x6b5a316b22420e1c318818c2),(25,p 0x316b22420e1c318818c2),(90,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step85797 : Forces 17 181 15 [1,3,0,13,0,8,10,14,11,9,0,6,0,12,5,2] [] Required := by
  refine priced 10003 [(94,p 0x10a0d621416a1ab48c5a062ce31662641483c718838c2),(496,p 0x42835874d5a862d2316822394834618830c2),(271,p 0x2141ac3662d431691e314824418820c2),(169,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85798 : Forces 17 181 15 [1,3,0,13,0,8,10,0,11,9,14,6,0,12,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step85799 : Forces 17 181 15 [1,3,0,13,0,8,10,0,11,9,0,6,14,12,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step69466 : Forces 17 181 14 [1,3,0,13,0,8,10,0,11,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step85794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85795⟩, True.intro⟩, step85796⟩, True.intro⟩, True.intro⟩, step85797⟩, True.intro⟩, True.intro⟩, step85798⟩, True.intro⟩, step85799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69467 : Forces 17 181 14 [1,3,0,0,13,8,10,0,11,9,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(84,p 0x2141ac4282d4396932620e29061482913c718838c2),(335,p 0x2141ac4282d43569325a0e29061482913c718838c2),(210,p 0x2141ac3662d431692a520e290612828f2c518828c2),(42,p 0x2141ac3662d431692a520e250610828d24418820c2),(524,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step69468 : Forces 17 181 14 [1,3,0,0,0,8,10,13,11,9,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(690,p 0x8506b0e9ab50c5a45ad044f34518828c2),(344,p 0x42735864c5a862d23cd24418820c2),(345,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step69469 : Forces 17 181 14 [1,3,0,0,0,8,10,0,11,9,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step69470 : Forces 17 181 14 [1,3,0,0,0,8,10,0,11,9,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step50200 : Forces 17 181 13 [1,3,0,0,0,8,10,0,11,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step69464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69465⟩, step69466⟩, step69467⟩, True.intro⟩, True.intro⟩, step69468⟩, True.intro⟩, True.intro⟩, step69469⟩, True.intro⟩, step69470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27502 : Forces 17 181 12 [1,3,0,0,0,8,10,0,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50194⟩, step50195⟩, step50196⟩, True.intro⟩, True.intro⟩, step50197⟩, True.intro⟩, True.intro⟩, step50198⟩, True.intro⟩, step50199⟩, step50200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27503 : Forces 17 181 12 [1,3,0,0,0,8,10,0,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c2835841ab20d51b6cc41c620c4d13c718838c2),(1,p 0x10c2835841ab1ad5195cb41c520c44f34618830c2),(2,p 0x2135ad2642102c91c318818c2)] ?_
  decide +kernel

theorem step27504 : Forces 17 181 12 [1,3,0,0,0,8,10,0,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 122 [(1,p 0x10a0e69073109ab51964b41c520c4cf34618830c2),(9,p 0x10a0e690730e9ab5195ca41c4a0c44f34518828c2),(2,p 0x10a0e690730e9ab51954a41c4a0c3cb24418820c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step27505 : Forces 17 181 12 [1,3,0,0,0,8,10,0,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step11087 : Forces 17 181 11 [1,3,0,0,0,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27498⟩, step27499⟩, step27500⟩, True.intro⟩, True.intro⟩, step27501⟩, step27502⟩, True.intro⟩, step27503⟩, True.intro⟩, step27504⟩, step27505⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
