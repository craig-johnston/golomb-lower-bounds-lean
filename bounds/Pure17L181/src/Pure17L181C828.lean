import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27398 : Forces 17 181 12 [1,3,0,0,0,8,9,0,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41c520c4cf34618830c2),(4,p 0x218506b109ab5195cb41c520c44f34618830c2),(12,p 0x218506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x2184d6b0c98b51754941c420c3cb24418820c2),(4,p 0x426b5a64b5a8aa2420e3491c318818c2),(2,p 0x426b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step49961 : Forces 17 181 13 [1,3,11,0,0,8,9,0,0,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step49962 : Forces 17 181 13 [1,3,11,12,0,8,9,0,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step49963 : Forces 17 181 13 [1,3,11,0,12,8,9,0,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(377,p 0x86141ac4272d46d92d0714830a41488e41872083902),(189,p 0x86141ac426ad4659290714830941478e41872083902),(566,p 0x85b35ac18b59544841c2108),(377,p 0x10b66b582d6b264210)] ?_
  decide +kernel

theorem step69260 : Forces 17 181 14 [1,3,11,0,0,8,9,12,0,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69261 : Forces 17 181 14 [1,3,11,13,0,8,9,12,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(279,p 0x430a0d621396a366250312714931320a40e51872883942),(209,p 0x430a0d61b356a325a50292712931118a40a51852882942),(244,p 0x430a0d61b316a325250292712931118a40a51852882942),(139,p 0x85b35ac325ad45494a0314a),(209,p 0x216cd6b062d64c94a0294a),(418,p 0x85b35ac18b5894a4294a)] ?_
  decide +kernel

theorem step69262 : Forces 17 181 14 [1,3,11,0,13,8,9,12,0,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step69263 : Forces 17 181 14 [1,3,11,0,0,8,9,12,13,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69264 : Forces 17 181 14 [1,3,11,0,0,8,9,12,0,10,13,6,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step69265 : Forces 17 181 14 [1,3,11,0,0,8,9,12,0,10,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step69266 : Forces 17 181 14 [1,3,11,0,0,8,9,12,0,10,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step49964 : Forces 17 181 13 [1,3,11,0,0,8,9,12,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69261⟩, step69262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69263⟩, True.intro⟩, step69264⟩, True.intro⟩, step69265⟩, step69266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69267 : Forces 17 181 14 [1,3,11,0,0,8,9,0,12,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step69268 : Forces 17 181 14 [1,3,11,13,0,8,9,0,12,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(84,p 0x430a0d621356a1ab49929071483131ca40c51862883142),(84,p 0x430a0d621356a1ab49929071483111ca40c51862883142),(336,p 0x430a0d61f356a18b49929071483111ca40c51862883142),(252,p 0x430a0d61b316a18b495290712830f18a40a51852882942),(505,p 0x85b35ac325ad44c841c314a),(168,p 0x85b35ac18b589420314a)] ?_
  decide +kernel

theorem step69269 : Forces 17 181 14 [1,3,11,0,13,8,9,0,12,10,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x430a0d621356a18b499290714830941478c41862083102),(1,p 0x739c)] ?_
  decide +kernel

theorem step69270 : Forces 17 181 14 [1,3,11,0,0,8,9,13,12,10,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step69271 : Forces 17 181 14 [1,3,11,0,0,8,9,0,12,10,13,6,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(303,p 0x430a0d6106ac735435a9325a0e29062278c41862083102),(23,p 0x218506b0735635aa32520e25062278c41862083102),(186,p 0x42d9ad61321071a58841842082102),(117,p 0x109ad69121071a2108),(361,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step69272 : Forces 17 181 14 [1,3,11,0,0,8,9,0,12,10,0,6,13,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x42839a41cc426ad4356932520e29062678c41862083102),(322,p 0x42839a41cc3a6ad431692a520e25062268a41852082902),(323,p 0x42839a41cc366ad431692a520e25061e68a41852082902)] ?_
  decide +kernel

theorem step69273 : Forces 17 181 14 [1,3,11,0,0,8,9,0,12,10,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step49965 : Forces 17 181 13 [1,3,11,0,0,8,9,0,12,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69268⟩, step69269⟩, True.intro⟩, True.intro⟩, step69270⟩, True.intro⟩, True.intro⟩, step69271⟩, True.intro⟩, step69272⟩, step69273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49966 : Forces 17 181 13 [1,3,11,0,0,8,9,0,0,10,12,6,0,0,5,2] [] Required := by
  refine priced 10004 [(132,p 0x86141ac20d5906a8eb6620e31062688e41872083902),(526,p 0x86141ac20d58d6a8cae5a0e29062278c41862083102),(131,p 0x10b66b5855321071a48841842082102),(132,p 0x426b5a55121071a2108),(132,p 0x426b5a5512107162108),(131,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step49967 : Forces 17 181 13 [1,3,11,0,0,8,9,0,0,10,0,6,12,0,5,2] [] Required := by
  refine priced 10000 [(54,p 0x85073483988505a8db6620e2d062678e41862083102),(28,p 0x850734839884d5a8cae5a0e29062278c41862083102),(681,p 0x850734839874d5a8cae520e25062278c41852082902),(82,p 0x85073483986cd5a8caa520e25062268a41842082102),(54,p 0x85073483986cd5a8baa520e25062268a41842082102),(82,p 0x85073483986cd5a8baa520e25061e58841842082102),(27,p 0x41ce325ad455121071a2108)] ?_
  decide +kernel

theorem step49968 : Forces 17 181 13 [1,3,11,0,0,8,9,0,0,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 15 17 ?_
  decide +kernel

theorem step27399 : Forces 17 181 12 [1,3,11,0,0,8,9,0,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step49961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49962⟩, step49963⟩, True.intro⟩, True.intro⟩, step49964⟩, step49965⟩, True.intro⟩, step49966⟩, True.intro⟩, step49967⟩, step49968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49969 : Forces 17 181 13 [1,3,0,11,0,8,9,0,0,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e290626394834618830c2),(4,p 0x10c2835884d5a8cae5a0e290622394834618830c2),(12,p 0x10c2835874d5a8cae520e250622394834518828c2),(8,p 0x10c26b5864c5a8baa4a0e21061e294824418820c2),(4,p 0x84d6b4c96b51544841c314a1c318818c2),(2,p 0x84d6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step49970 : Forces 17 181 13 [1,3,12,11,0,8,9,0,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step49971 : Forces 17 181 13 [1,3,0,11,12,8,9,0,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x86141ac4282d46d9310716830941442083c718838c2),(41,p 0x430a0d621396a32c96838a4184a0a34618830c2),(16,p 0x430a0d621396a32c96838a418420a34618830c2),(106,p 0x430a0d621396a32c94838a418420a34618830c2),(58,p 0x430a0d621356a32c94838a418420a34618830c2),(90,p 0x430a0d61f356a32c94838a418420a34618830c2),(16,p 0x430a0d61f356a32c94838a418420a34518828c2),(344,p 0x430a0d61b316a32a948389418420a2c518828c2),(24,p 0x218506b0d98b51954a41c4a0c2c418820c2),(115,p 0x10b66b5864b5a8aa6420e24318818c2),(24,p 0x109ad68c5acaa2420e24318818c2),(33,p 0x109ad68c5acaa2420e1c318818c2),(25,p 0x20e70c5ac9a2420e1c318818c2),(90,p 0x839c2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step49972 : Forces 17 181 13 [1,3,0,11,0,8,9,12,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(249,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(290,p 0x86141ac366ad464b4a0524e292622394834518828c2),(125,p 0x86141ac3662d45ca4a0524e25261e31482c418820c2),(166,p 0x4309cd619316a2a525025271e314824418820c2),(249,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step49973 : Forces 17 181 13 [1,3,0,11,0,8,9,0,12,10,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(168,p 0x86141ac4282d4356932620e2d062641483c718838c2),(92,p 0x86141ac4272d4356932620e2d062641483c718838c2),(433,p 0x86141ac3662d431692a520e25061e39482c518828c2),(162,p 0x86141ac3662d431692a520e25061e314824418820c2),(206,p 0x42d9ad619316a26420e21061a294824418820c2)] ?_
  decide +kernel

theorem step49974 : Forces 17 181 13 [1,3,0,11,0,8,9,0,0,10,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x86141ac20d5906a8db2620e31062641483c718838c2),(769,p 0x426b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step49975 : Forces 17 181 13 [1,3,0,11,0,8,9,0,0,10,0,6,12,0,5,2] [] Required := by
  refine priced 10003 [(96,p 0x85073483988505a8db25a0e290622394834618830c2),(769,p 0x850734839874d5a8cae520e250622394834518828c2),(97,p 0x85073483986cd5a8aaa4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step49976 : Forces 17 181 13 [1,3,0,11,0,8,9,0,0,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 15 17 ?_
  decide +kernel

theorem step27400 : Forces 17 181 12 [1,3,0,11,0,8,9,0,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step49969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49970⟩, True.intro⟩, step49971⟩, True.intro⟩, True.intro⟩, step49972⟩, step49973⟩, True.intro⟩, step49974⟩, True.intro⟩, step49975⟩, step49976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27401 : Forces 17 181 12 [1,3,0,0,11,8,9,0,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(465,p 0x10c2835884f5a8db25a0e29061482913c718838c2),(233,p 0x10c283586cc5a8caa520e250610828d2c418820c2),(465,p 0x109ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step49977 : Forces 17 181 13 [1,3,0,0,0,8,9,11,0,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69274 : Forces 17 181 14 [1,3,12,0,0,8,9,11,0,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69275 : Forces 17 181 14 [1,3,12,13,0,8,9,11,0,10,0,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step69276 : Forces 17 181 14 [1,3,12,0,13,8,9,11,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(279,p 0x430a0d621396a366250312714930949488e41872083902),(209,p 0x218506b0d9ab5192d2814938949868a41852082902),(244,p 0x218506b0d98b519292814938949868a41852082902),(139,p 0x85b35ac325ad45494a048841842082102),(209,p 0x216cd6b062d64c94a02108),(418,p 0x85b35ac18b5894a42108)] ?_
  decide +kernel

theorem step69277 : Forces 17 181 14 [1,3,12,0,0,8,9,11,13,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69278 : Forces 17 181 14 [1,3,12,0,0,8,9,11,0,10,13,6,0,0,5,2] [] Required := by
  refine priced 10000 [(326,p 0x430a0d6106ac83546cc4a0624e29262688e41872083902),(109,p 0x430a0d60e6ac6b5464b4a0524e25262268a41852082902),(217,p 0x218506b06b5635aa325a5029272268a41852082902),(218,p 0x42d9ad61525281a48841842082102),(326,p 0x42d9ad60a4a45922106),(434,p 0x1ce7094a4294a)] ?_
  decide +kernel

theorem step69279 : Forces 17 181 14 [1,3,12,0,0,8,9,11,0,10,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step69280 : Forces 17 181 14 [1,3,12,0,0,8,9,11,0,10,0,6,0,13,5,2] [] Required := by
  refine collision 6 8 13 16 20 ?_
  decide +kernel

theorem step49978 : Forces 17 181 13 [1,3,12,0,0,8,9,11,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69275⟩, step69276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69277⟩, True.intro⟩, step69278⟩, True.intro⟩, step69279⟩, step69280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49979 : Forces 17 181 13 [1,3,0,12,0,8,9,11,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(249,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(290,p 0x86141ac366ad464b4a0524e292622394834518828c2),(125,p 0x86141ac3662d45ca4a0524e25261e31482c418820c2),(166,p 0x4309cd619316a2a525025271e314824418820c2),(249,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step49980 : Forces 17 181 13 [1,3,0,0,12,8,9,11,0,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step49981 : Forces 17 181 13 [1,3,0,0,0,8,9,11,12,10,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step49982 : Forces 17 181 13 [1,3,0,0,0,8,9,11,0,10,12,6,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step49983 : Forces 17 181 13 [1,3,0,0,0,8,9,11,0,10,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step49984 : Forces 17 181 13 [1,3,0,0,0,8,9,11,0,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 15 17 ?_
  decide +kernel

theorem step27402 : Forces 17 181 12 [1,3,0,0,0,8,9,11,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step49977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49978⟩, step49979⟩, step49980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49981⟩, True.intro⟩, step49982⟩, True.intro⟩, step49983⟩, step49984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49985 : Forces 17 181 13 [1,3,0,0,0,8,9,0,11,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41c520c4cf34618830c2),(4,p 0x10c2835884d5a862d25cb41c520c44f34618830c2),(12,p 0x10c2835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x10c26b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x109ad6992d6a22420e3491c318818c2),(2,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69281 : Forces 17 181 14 [1,3,12,0,0,8,9,0,11,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step69282 : Forces 17 181 14 [1,3,12,13,0,8,9,0,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(111,p 0x430a0d621356a1ab4992d071483111ca40e51862883142),(778,p 0x430a0d61b356a18b497290714830f1ca40c51852882942),(111,p 0x85b35ac3262d44c841c314a),(444,p 0x2135ad18b588420294a)] ?_
  decide +kernel

theorem step69283 : Forces 17 181 14 [1,3,12,0,13,8,9,0,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step69284 : Forces 17 181 14 [1,3,12,0,0,8,9,13,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69285 : Forces 17 181 14 [1,3,12,0,0,8,9,0,11,10,13,6,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(303,p 0x430a0d6106ac735435a9325a0e29062278c41862083102),(23,p 0x218506b0735635aa32520e25062278c41862083102),(186,p 0x42d9ad61321071a58841842082102),(117,p 0x109ad69121071a2108),(361,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step69286 : Forces 17 181 14 [1,3,12,0,0,8,9,0,11,10,0,6,13,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x42839a41cc426ad4356932520e29062678c41862083102),(322,p 0x42839a41cc3a6ad431692a520e25062268a41852082902),(323,p 0x42839a41cc366ad431692a520e25061e68a41852082902)] ?_
  decide +kernel

theorem step69287 : Forces 17 181 14 [1,3,12,0,0,8,9,0,11,10,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step49986 : Forces 17 181 13 [1,3,12,0,0,8,9,0,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69282⟩, step69283⟩, True.intro⟩, True.intro⟩, step69284⟩, True.intro⟩, True.intro⟩, step69285⟩, True.intro⟩, step69286⟩, step69287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49987 : Forces 17 181 13 [1,3,0,12,0,8,9,0,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(168,p 0x86141ac4282d4356932620e2d062641483c718838c2),(92,p 0x86141ac4272d4356932620e2d062641483c718838c2),(433,p 0x86141ac3662d431692a520e25061e39482c518828c2),(162,p 0x86141ac3662d431692a520e25061e314824418820c2),(206,p 0x42d9ad619316a26420e21061a294824418820c2)] ?_
  decide +kernel

theorem step49988 : Forces 17 181 13 [1,3,0,0,12,8,9,0,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x86141ac426ad43169325a0e290612828f34618830c2),(1,p 0x86141ac3a6ad431692e520e250610828f34518828c2),(1,p 0x426b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step49989 : Forces 17 181 13 [1,3,0,0,0,8,9,12,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step49990 : Forces 17 181 13 [1,3,0,0,0,8,9,0,11,10,12,6,0,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x86141ac20d5906a873526cc41c620c4d13c718838c2),(732,p 0x84d6b442102c91c318818c2),(487,p 0x1218c6)] ?_
  decide +kernel

theorem step49991 : Forces 17 181 13 [1,3,0,0,0,8,9,0,11,10,0,6,12,0,5,2] [] Required := by
  refine priced 147 [(2,p 0x850734839884d5a862d264b41c520c4cf34618830c2),(10,p 0x850734839874d5a862d25ca41c4a0c44f34518828c2),(2,p 0x850734839874d5a862d254a41c4a0c3cb24418820c2),(1,p 0x20e70b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step49992 : Forces 17 181 13 [1,3,0,0,0,8,9,0,11,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 15 17 ?_
  decide +kernel

theorem step27403 : Forces 17 181 12 [1,3,0,0,0,8,9,0,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step49985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49986⟩, step49987⟩, step49988⟩, True.intro⟩, True.intro⟩, step49989⟩, True.intro⟩, True.intro⟩, step49990⟩, True.intro⟩, step49991⟩, step49992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27404 : Forces 17 181 12 [1,3,0,0,0,8,9,0,0,10,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step27405 : Forces 17 181 12 [1,3,0,0,0,8,9,0,0,10,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step49993 : Forces 17 181 13 [1,3,0,0,0,8,9,0,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step49994 : Forces 17 181 13 [1,3,12,0,0,8,9,0,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step69288 : Forces 17 181 14 [1,3,0,12,0,8,9,0,0,10,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step69289 : Forces 17 181 14 [1,3,13,12,0,8,9,0,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step69290 : Forces 17 181 14 [1,3,0,12,13,8,9,0,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step85702 : Forces 17 181 15 [1,3,0,12,0,8,9,13,0,10,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step85703 : Forces 17 181 15 [1,3,14,12,0,8,9,13,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step85704 : Forces 17 181 15 [1,3,0,12,14,8,9,13,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step85705 : Forces 17 181 15 [1,3,0,12,0,8,9,13,14,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(244,p 0x10a0d621396a18b48c5a062ce2d662641483c718838c2),(265,p 0x4283586cc5a862d22d6822394834518828c2),(424,p 0x2141ac3662d431691e314824418820c2),(191,p 0xd9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85706 : Forces 17 181 15 [1,3,0,12,0,8,9,13,0,10,14,6,0,11,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step85707 : Forces 17 181 15 [1,3,0,12,0,8,9,13,0,10,0,6,14,11,5,2] [] Required := by
  refine collision 5 8 12 15 30 ?_
  decide +kernel

theorem step69291 : Forces 17 181 14 [1,3,0,12,0,8,9,13,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step85702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85703⟩, True.intro⟩, step85704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85705⟩, True.intro⟩, step85706⟩, True.intro⟩, step85707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85708 : Forces 17 181 15 [1,3,0,12,0,8,9,0,13,10,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85709 : Forces 17 181 15 [1,3,14,12,0,8,9,0,13,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step85710 : Forces 17 181 15 [1,3,0,12,14,8,9,0,13,10,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x10a0d621416a1ab499310716830941442083c718838c2),(41,p 0x8506b109cb50c5a4c96838a4184a0a34618830c2),(16,p 0x8506b109cb50c5a4c96838a418420a34618830c2),(106,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(58,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(90,p 0x8506b0f9ab50c5a4c94838a418420a34618830c2),(16,p 0x8506b0f9ab50c5a4c94838a418420a34518828c2),(344,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(24,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(115,p 0xd9ad6192d6a26420e24318818c2),(24,p 0x6b5a316b22420e24318818c2),(33,p 0x6b5a316b22420e1c318818c2),(25,p 0x316b22420e1c318818c2),(90,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step85711 : Forces 17 181 15 [1,3,0,12,0,8,9,14,13,10,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step85712 : Forces 17 181 15 [1,3,0,12,0,8,9,0,13,10,14,6,0,11,5,2] [] Required := by
  refine priced 10002 [(365,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(229,p 0x8506b0835635aa2e5a0e290622394834618830c2),(91,p 0x42835835ab2a4a0e25061e314824418820c2),(411,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step85713 : Forces 17 181 15 [1,3,0,12,0,8,9,0,13,10,0,6,14,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step69292 : Forces 17 181 14 [1,3,0,12,0,8,9,0,13,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step85708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85709⟩, True.intro⟩, step85710⟩, True.intro⟩, True.intro⟩, step85711⟩, True.intro⟩, True.intro⟩, step85712⟩, True.intro⟩, step85713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69293 : Forces 17 181 14 [1,3,0,12,0,8,9,0,0,10,13,6,0,11,5,2] [] Required := by
  refine priced 10007 [(489,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(35,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(122,p 0x10a0d60d6acbaa4a0e21061e314824418820c2),(471,p 0x2642101c318818c2)] ?_
  decide +kernel

theorem step69294 : Forces 17 181 14 [1,3,0,12,0,8,9,0,0,10,0,6,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step49995 : Forces 17 181 13 [1,3,0,12,0,8,9,0,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step69288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69289⟩, True.intro⟩, step69290⟩, True.intro⟩, True.intro⟩, step69291⟩, step69292⟩, True.intro⟩, step69293⟩, True.intro⟩, step69294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49996 : Forces 17 181 13 [1,3,0,0,12,8,9,0,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(493,p 0x42835884e5a8db25a0e29061482913c718838c2),(98,p 0x42835874d5a8cae520e250610828f34518828c2),(197,p 0x109cd619316a2a99083891c318818c2),(345,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step69295 : Forces 17 181 14 [1,3,0,0,0,8,9,12,0,10,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69296 : Forces 17 181 14 [1,3,13,0,0,8,9,12,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step85714 : Forces 17 181 15 [1,3,0,13,0,8,9,12,0,10,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step85715 : Forces 17 181 15 [1,3,14,13,0,8,9,12,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step85716 : Forces 17 181 15 [1,3,0,13,14,8,9,12,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step85717 : Forces 17 181 15 [1,3,0,13,0,8,9,12,14,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(244,p 0x10a0d621396a18b48c5a062ce2d662641483c718838c2),(265,p 0x4283586cc5a862d22d6822394834518828c2),(424,p 0x2141ac3662d431691e314824418820c2),(191,p 0xd9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85718 : Forces 17 181 15 [1,3,0,13,0,8,9,12,0,10,14,6,0,11,5,2] [] Required := by
  refine priced 9999 [(317,p 0x10a0d6106ac83546cc4a0624e31262641483c718838c2),(318,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(159,p 0x1ad6894a4294a1c318818c2),(317,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step85719 : Forces 17 181 15 [1,3,0,13,0,8,9,12,0,10,0,6,14,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step69297 : Forces 17 181 14 [1,3,0,13,0,8,9,12,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step85714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85715⟩, True.intro⟩, step85716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85717⟩, True.intro⟩, step85718⟩, True.intro⟩, step85719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69298 : Forces 17 181 14 [1,3,0,0,13,8,9,12,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step69299 : Forces 17 181 14 [1,3,0,0,0,8,9,12,13,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(690,p 0x8506b0e9ab50c5a45ad044f34518828c2),(344,p 0x42735864c5a862d23cd24418820c2),(345,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step69300 : Forces 17 181 14 [1,3,0,0,0,8,9,12,0,10,13,6,0,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step69301 : Forces 17 181 14 [1,3,0,0,0,8,9,12,0,10,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 12 15 29 ?_
  decide +kernel

theorem step49997 : Forces 17 181 13 [1,3,0,0,0,8,9,12,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step69295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69296⟩, step69297⟩, step69298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69299⟩, True.intro⟩, step69300⟩, True.intro⟩, step69301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69302 : Forces 17 181 14 [1,3,0,0,0,8,9,0,12,10,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69303 : Forces 17 181 14 [1,3,13,0,0,8,9,0,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step85720 : Forces 17 181 15 [1,3,0,13,0,8,9,0,12,10,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85721 : Forces 17 181 15 [1,3,14,13,0,8,9,0,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step85722 : Forces 17 181 15 [1,3,0,13,14,8,9,0,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step85723 : Forces 17 181 15 [1,3,0,13,0,8,9,14,12,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(244,p 0x10a0d621396a18b48c5a062ce2d662641483c718838c2),(265,p 0x4283586cc5a862d22d6822394834518828c2),(424,p 0x2141ac3662d431691e314824418820c2),(191,p 0xd9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85724 : Forces 17 181 15 [1,3,0,13,0,8,9,0,12,10,14,6,0,11,5,2] [] Required := by
  refine priced 10002 [(365,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(229,p 0x8506b0835635aa2e5a0e290622394834618830c2),(91,p 0x42835835ab2a4a0e25061e314824418820c2),(411,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step85725 : Forces 17 181 15 [1,3,0,13,0,8,9,0,12,10,0,6,14,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step69304 : Forces 17 181 14 [1,3,0,13,0,8,9,0,12,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step85720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85721⟩, True.intro⟩, step85722⟩, True.intro⟩, True.intro⟩, step85723⟩, True.intro⟩, True.intro⟩, step85724⟩, True.intro⟩, step85725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69305 : Forces 17 181 14 [1,3,0,0,13,8,9,0,12,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(84,p 0x2141ac4282d4396932620e29061482913c718838c2),(335,p 0x2141ac4282d43569325a0e29061482913c718838c2),(210,p 0x2141ac3662d431692a520e290612828f2c518828c2),(42,p 0x2141ac3662d431692a520e250610828d24418820c2),(524,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step69306 : Forces 17 181 14 [1,3,0,0,0,8,9,13,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step69307 : Forces 17 181 14 [1,3,0,0,0,8,9,0,12,10,13,6,0,11,5,2] [] Required := by
  refine priced 9999 [(196,p 0x2141ac20d5906a883526cc41c620c4d13c718838c2),(392,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(785,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step69308 : Forces 17 181 14 [1,3,0,0,0,8,9,0,12,10,0,6,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step49998 : Forces 17 181 13 [1,3,0,0,0,8,9,0,12,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step69302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69303⟩, step69304⟩, step69305⟩, True.intro⟩, True.intro⟩, step69306⟩, True.intro⟩, True.intro⟩, step69307⟩, True.intro⟩, step69308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49999 : Forces 17 181 13 [1,3,0,0,0,8,9,0,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step50000 : Forces 17 181 13 [1,3,0,0,0,8,9,0,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step27406 : Forces 17 181 12 [1,3,0,0,0,8,9,0,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step49993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49994⟩, step49995⟩, step49996⟩, True.intro⟩, True.intro⟩, step49997⟩, step49998⟩, True.intro⟩, step49999⟩, True.intro⟩, step50000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11059 : Forces 17 181 11 [1,3,0,0,0,8,9,0,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27399⟩, step27400⟩, step27401⟩, True.intro⟩, True.intro⟩, step27402⟩, step27403⟩, True.intro⟩, step27404⟩, True.intro⟩, step27405⟩, step27406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11060 : Forces 17 181 11 [1,3,0,0,0,8,9,0,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(101,p 0x218506b0835685b64c41c620c4d13c718838c2),(234,p 0x218506b083566d964b41c520c4cf34618830c2),(335,p 0x218506b083566d95cb41c520c44f34618830c2),(30,p 0x218506b083566d95ca41c4a0c3cb24418820c2),(61,p 0x10b66b586554c841c420c2c924418820c2),(370,p 0x84d6b4aa642102c91c318818c2)] ?_
  decide +kernel

theorem step11061 : Forces 17 181 11 [1,3,0,0,0,8,9,0,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 10002 [(92,p 0x2141cd20e6216d964b41c520c4cf34618830c2),(737,p 0x2141cd20e61d6d95ca41c4a0c44f34518828c2),(93,p 0x2141cd20e61d6d954a41c4a0c3cb24418820c2),(46,p 0x2141cd20e61b6d754a41c4a0c3c924418820c2),(46,p 0x10738caeaa2420e3491c318818c2),(46,p 0xe738baa9a2420e1c318818c2),(46,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step11062 : Forces 17 181 11 [1,3,0,0,0,8,9,0,0,0,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step11063 : Forces 17 181 11 [1,3,0,0,0,8,0,9,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d6216d931282e51cc4cf34618830c2),(4,p 0x430a0d6216d92d282e51cc44f34618830c2),(12,p 0x430a0d61d6d92d282a49cc44f34518828c2),(8,p 0x4309ad61965729282641cc3cb24418820c2),(4,p 0x426b5a65729292239cc3491c318818c2),(2,p 0x109ad6975494a439ce2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
