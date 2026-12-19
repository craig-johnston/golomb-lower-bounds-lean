import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28163 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41c520c4cf34618830c2),(4,p 0x218506b109ab5195cb41c520c44f34618830c2),(12,p 0x218506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x2184d6b0c98b51754941c420c3cb24418820c2),(4,p 0x426b5a64b5a8aa2420e3491c318818c2),(2,p 0x426b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step51273 : Forces 17 181 13 [1,3,11,0,0,10,9,0,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step51274 : Forces 17 181 13 [1,3,11,12,0,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step51275 : Forces 17 181 13 [1,3,11,0,12,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10007 [(108,p 0x86141ac4282d46d9310714830a41488e41872083902),(430,p 0x86141ac3a6ad4657290714830841478c41862083102),(215,p 0x86141ac366ad4655290712830841468a41852082902),(645,p 0x216cd6b0c96b51544841c2108),(215,p 0x39ce264210)] ?_
  decide +kernel

theorem step70620 : Forces 17 181 14 [1,3,11,0,0,10,9,12,0,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70621 : Forces 17 181 14 [1,3,11,13,0,10,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70622 : Forces 17 181 14 [1,3,11,0,13,10,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70623 : Forces 17 181 14 [1,3,11,0,0,10,9,12,13,8,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step70624 : Forces 17 181 14 [1,3,11,0,0,10,9,12,0,8,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70625 : Forces 17 181 14 [1,3,11,0,0,10,9,12,0,8,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step70626 : Forces 17 181 14 [1,3,11,0,0,10,9,12,0,8,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step51276 : Forces 17 181 13 [1,3,11,0,0,10,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70621⟩, step70622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70623⟩, True.intro⟩, step70624⟩, True.intro⟩, step70625⟩, step70626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70627 : Forces 17 181 14 [1,3,11,0,0,10,9,0,12,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step70628 : Forces 17 181 14 [1,3,11,13,0,10,9,0,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(133,p 0x430a0d6213d6a1ab499310716831320a40e51872883942),(134,p 0x430a0d621396a1ab4992d071483131ca40e51872883942),(533,p 0x430a0d61b316a18b495290712830f1ca40a51852882942),(533,p 0x85b35ac325ad44c841c294a)] ?_
  decide +kernel

theorem step70629 : Forces 17 181 14 [1,3,11,0,13,10,9,0,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(100,p 0x430a0d621416a1ab499310714830a41488e41872083902),(298,p 0x430a0d621356a1ab4992d0714830a41488e41872083902),(100,p 0x430a0d621356a1ab4992d0714830a41478e41872083902),(99,p 0x430a0d621356a1ab497290714830941478c41862083102),(348,p 0x85b35ac16b5884202108),(150,p 0x42d9ad60b5ac4210),(348,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step70630 : Forces 17 181 14 [1,3,11,0,0,10,9,13,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step70631 : Forces 17 181 14 [1,3,11,0,0,10,9,0,12,8,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70632 : Forces 17 181 14 [1,3,11,0,0,10,9,0,12,8,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step70633 : Forces 17 181 14 [1,3,11,0,0,10,9,0,12,8,0,6,0,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step51277 : Forces 17 181 13 [1,3,11,0,0,10,9,0,12,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70628⟩, step70629⟩, True.intro⟩, True.intro⟩, step70630⟩, True.intro⟩, True.intro⟩, step70631⟩, True.intro⟩, step70632⟩, step70633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51278 : Forces 17 181 13 [1,3,11,0,0,10,9,0,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 10004 [(132,p 0x86141ac20d5906a8eb6620e31062688e41872083902),(526,p 0x86141ac20d58d6a8cae5a0e29062278c41862083102),(131,p 0x10b66b5855321071a48841842082102),(132,p 0x426b5a55121071a2108),(132,p 0x426b5a5512107162108),(131,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step51279 : Forces 17 181 13 [1,3,11,0,0,10,9,0,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10002 [(18,p 0x85073483988505a90b66a0e31062a88e41872083902),(806,p 0x850734839874d5a8cae520e25062278c41852082902),(144,p 0x85073483986cd5a8caa520e25061e58841842082102),(107,p 0x41ce325ad455121071a2108)] ?_
  decide +kernel

theorem step51280 : Forces 17 181 13 [1,3,11,0,0,10,9,0,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step28164 : Forces 17 181 12 [1,3,11,0,0,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51274⟩, step51275⟩, True.intro⟩, True.intro⟩, step51276⟩, step51277⟩, True.intro⟩, step51278⟩, True.intro⟩, step51279⟩, step51280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51281 : Forces 17 181 13 [1,3,0,11,0,10,9,0,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e290626394834618830c2),(4,p 0x10c2835884d5a8cae5a0e290622394834618830c2),(12,p 0x10c2835874d5a8cae520e250622394834518828c2),(8,p 0x10c26b5864c5a8baa4a0e21061e294824418820c2),(4,p 0x84d6b4c96b51544841c314a1c318818c2),(2,p 0x84d6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51282 : Forces 17 181 13 [1,3,12,11,0,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step51283 : Forces 17 181 13 [1,3,0,11,12,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x86141ac4282d46d9310716830941442083c718838c2),(41,p 0x430a0d621396a32c96838a4184a0a34618830c2),(16,p 0x430a0d621396a32c96838a418420a34618830c2),(106,p 0x430a0d621396a32c94838a418420a34618830c2),(58,p 0x430a0d621356a32c94838a418420a34618830c2),(90,p 0x430a0d61f356a32c94838a418420a34618830c2),(16,p 0x430a0d61f356a32c94838a418420a34518828c2),(344,p 0x430a0d61b316a32a948389418420a2c518828c2),(24,p 0x218506b0d98b51954a41c4a0c2c418820c2),(115,p 0x10b66b5864b5a8aa6420e24318818c2),(24,p 0x109ad68c5acaa2420e24318818c2),(33,p 0x109ad68c5acaa2420e1c318818c2),(25,p 0x20e70c5ac9a2420e1c318818c2),(90,p 0x839c2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step51284 : Forces 17 181 13 [1,3,0,11,0,10,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step51285 : Forces 17 181 13 [1,3,0,11,0,10,9,0,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(168,p 0x86141ac4282d4356932620e2d062641483c718838c2),(21,p 0x86141ac3a6ad431692e520e29061e394834518828c2),(650,p 0x86141ac366ad431692e520e29061e394834518828c2),(21,p 0x86141ac366ad431692a4a0e21061a294824418820c2),(104,p 0x85b35ac3262d44c841c314a24418820c2),(21,p 0xe73818c6)] ?_
  decide +kernel

theorem step51286 : Forces 17 181 13 [1,3,0,11,0,10,9,0,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x86141ac20d5906a8db2620e31062641483c718838c2),(769,p 0x426b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51287 : Forces 17 181 13 [1,3,0,11,0,10,9,0,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10003 [(96,p 0x85073483988505a8db25a0e290622394834618830c2),(769,p 0x850734839874d5a8cae520e250622394834518828c2),(97,p 0x85073483986cd5a8aaa4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step51288 : Forces 17 181 13 [1,3,0,11,0,10,9,0,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step28165 : Forces 17 181 12 [1,3,0,11,0,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51282⟩, True.intro⟩, step51283⟩, True.intro⟩, True.intro⟩, step51284⟩, step51285⟩, True.intro⟩, step51286⟩, True.intro⟩, step51287⟩, step51288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28166 : Forces 17 181 12 [1,3,0,0,11,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(465,p 0x10c2835884f5a8db25a0e29061482913c718838c2),(233,p 0x10c283586cc5a8caa520e250610828d2c418820c2),(465,p 0x109ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step51289 : Forces 17 181 13 [1,3,0,0,0,10,9,11,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70634 : Forces 17 181 14 [1,3,12,0,0,10,9,11,0,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70635 : Forces 17 181 14 [1,3,12,13,0,10,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70636 : Forces 17 181 14 [1,3,12,0,13,10,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70637 : Forces 17 181 14 [1,3,12,0,0,10,9,11,13,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step70638 : Forces 17 181 14 [1,3,12,0,0,10,9,11,0,8,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70639 : Forces 17 181 14 [1,3,12,0,0,10,9,11,0,8,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step70640 : Forces 17 181 14 [1,3,12,0,0,10,9,11,0,8,0,6,0,13,5,2] [] Required := by
  refine collision 6 8 13 16 20 ?_
  decide +kernel

theorem step51290 : Forces 17 181 13 [1,3,12,0,0,10,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70635⟩, step70636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70637⟩, True.intro⟩, step70638⟩, True.intro⟩, step70639⟩, step70640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51291 : Forces 17 181 13 [1,3,0,12,0,10,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step51292 : Forces 17 181 13 [1,3,0,0,12,10,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(432,p 0x86141ac427ad46cc4a05a4e29261492913c718838c2),(109,p 0x86141ac3a6ad464b4a0524e292612928f34618830c2),(108,p 0x430a0d61b316a2e5250292712930d2c418820c2),(216,p 0x10ba6b5864b5a8a9294091c318818c2),(270,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step51293 : Forces 17 181 13 [1,3,0,0,0,10,9,11,12,8,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step51294 : Forces 17 181 13 [1,3,0,0,0,10,9,11,0,8,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step51295 : Forces 17 181 13 [1,3,0,0,0,10,9,11,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step51296 : Forces 17 181 13 [1,3,0,0,0,10,9,11,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step28167 : Forces 17 181 12 [1,3,0,0,0,10,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51290⟩, step51291⟩, step51292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51293⟩, True.intro⟩, step51294⟩, True.intro⟩, step51295⟩, step51296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28168 : Forces 17 181 12 [1,3,0,0,0,10,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step28169 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step28170 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 122 [(1,p 0x10a0e69073109ab51964b41c520c4cf34618830c2),(9,p 0x10a0e690730e9ab5195ca41c4a0c44f34518828c2),(2,p 0x10a0e690730e9ab51954a41c4a0c3cb24418820c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step51297 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step51298 : Forces 17 181 13 [1,3,12,0,0,10,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step70641 : Forces 17 181 14 [1,3,0,12,0,10,9,0,0,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70642 : Forces 17 181 14 [1,3,13,12,0,10,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step70643 : Forces 17 181 14 [1,3,0,12,13,10,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step86313 : Forces 17 181 15 [1,3,0,12,0,10,9,13,0,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86314 : Forces 17 181 15 [1,3,14,12,0,10,9,13,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86315 : Forces 17 181 15 [1,3,0,12,14,10,9,13,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86316 : Forces 17 181 15 [1,3,0,12,0,10,9,13,14,8,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step86317 : Forces 17 181 15 [1,3,0,12,0,10,9,13,0,8,14,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step86318 : Forces 17 181 15 [1,3,0,12,0,10,9,13,0,8,0,6,14,11,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step70644 : Forces 17 181 14 [1,3,0,12,0,10,9,13,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86314⟩, True.intro⟩, step86315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86316⟩, True.intro⟩, step86317⟩, True.intro⟩, step86318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86319 : Forces 17 181 15 [1,3,0,12,0,10,9,0,13,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step86320 : Forces 17 181 15 [1,3,14,12,0,10,9,0,13,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86321 : Forces 17 181 15 [1,3,0,12,14,10,9,0,13,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(385,p 0x10a0d6213d6a1ab4992d0714830941442083c718838c2),(192,p 0x8506b0e9ab50c5a4b94838a4184a0a34618830c2),(192,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step86322 : Forces 17 181 15 [1,3,0,12,0,10,9,14,13,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(198,p 0x10a0d621416a1ab48c5a062ce2d662641483c718838c2),(355,p 0x4283586cc5a862d22d682239482c518828c2),(277,p 0x2141ac3662d431691e39482c418820c2),(316,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86323 : Forces 17 181 15 [1,3,0,12,0,10,9,0,13,8,14,6,0,11,5,2] [] Required := by
  refine priced 10002 [(365,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(229,p 0x8506b0835635aa2e5a0e290622394834618830c2),(91,p 0x42835835ab2a4a0e25061e314824418820c2),(411,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step86324 : Forces 17 181 15 [1,3,0,12,0,10,9,0,13,8,0,6,14,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step70645 : Forces 17 181 14 [1,3,0,12,0,10,9,0,13,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86320⟩, True.intro⟩, step86321⟩, True.intro⟩, True.intro⟩, step86322⟩, True.intro⟩, True.intro⟩, step86323⟩, True.intro⟩, step86324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70646 : Forces 17 181 14 [1,3,0,12,0,10,9,0,0,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70647 : Forces 17 181 14 [1,3,0,12,0,10,9,0,0,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step51299 : Forces 17 181 13 [1,3,0,12,0,10,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70642⟩, True.intro⟩, step70643⟩, True.intro⟩, True.intro⟩, step70644⟩, step70645⟩, True.intro⟩, step70646⟩, True.intro⟩, step70647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51300 : Forces 17 181 13 [1,3,0,0,12,10,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(341,p 0x4283588505a8db2620e29061482913c718838c2),(151,p 0x42835874d5a8cae520e290610828f34518828c2),(152,p 0x4283586cc5a8caa520e250610828f2c518828c2),(76,p 0x4283586cc5a8baa520e250610828d2c418820c2),(492,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step70648 : Forces 17 181 14 [1,3,0,0,0,10,9,12,0,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70649 : Forces 17 181 14 [1,3,13,0,0,10,9,12,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step86325 : Forces 17 181 15 [1,3,0,13,0,10,9,12,0,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86326 : Forces 17 181 15 [1,3,14,13,0,10,9,12,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86327 : Forces 17 181 15 [1,3,0,13,14,10,9,12,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86328 : Forces 17 181 15 [1,3,0,13,0,10,9,12,14,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(198,p 0x10a0d621416a1ab48c5a062ce2d662641483c718838c2),(355,p 0x4283586cc5a862d22d682239482c518828c2),(277,p 0x2141ac3662d431691e39482c418820c2),(316,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86329 : Forces 17 181 15 [1,3,0,13,0,10,9,12,0,8,14,6,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a0624e292622414834618830c2),(666,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86330 : Forces 17 181 15 [1,3,0,13,0,10,9,12,0,8,0,6,14,11,5,2] [] Required := by
  refine collision 5 8 11 14 31 ?_
  decide +kernel

theorem step70650 : Forces 17 181 14 [1,3,0,13,0,10,9,12,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86326⟩, True.intro⟩, step86327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86328⟩, True.intro⟩, step86329⟩, True.intro⟩, step86330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70651 : Forces 17 181 14 [1,3,0,0,13,10,9,12,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(371,p 0x10a0d61b316a325250292712930d2c518828c2),(370,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step70652 : Forces 17 181 14 [1,3,0,0,0,10,9,12,13,8,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step70653 : Forces 17 181 14 [1,3,0,0,0,10,9,12,0,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70654 : Forces 17 181 14 [1,3,0,0,0,10,9,12,0,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step51301 : Forces 17 181 13 [1,3,0,0,0,10,9,12,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70649⟩, step70650⟩, step70651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70652⟩, True.intro⟩, step70653⟩, True.intro⟩, step70654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70655 : Forces 17 181 14 [1,3,0,0,0,10,9,0,12,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step70656 : Forces 17 181 14 [1,3,13,0,0,10,9,0,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step70657 : Forces 17 181 14 [1,3,0,13,0,10,9,0,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10009 [(28,p 0x2141ac4282d4396932620e2d062a41483c718838c2),(215,p 0x2141ac4282d4356932620e2d062a41483c718838c2),(28,p 0x2141ac4282d4356932620e2d062641483c718838c2),(307,p 0x2141ac3662d431692a520e25061e39482c518828c2),(290,p 0x2141ac3662d431692a520e25061e31482c418820c2),(382,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step70658 : Forces 17 181 14 [1,3,0,0,13,10,9,0,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac4282d4396932620e29061482913c718838c2),(351,p 0x2141ac3662d431692a520e290610828f2c518828c2),(526,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step70659 : Forces 17 181 14 [1,3,0,0,0,10,9,13,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70660 : Forces 17 181 14 [1,3,0,0,0,10,9,0,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70661 : Forces 17 181 14 [1,3,0,0,0,10,9,0,12,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step51302 : Forces 17 181 13 [1,3,0,0,0,10,9,0,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70656⟩, step70657⟩, step70658⟩, True.intro⟩, True.intro⟩, step70659⟩, True.intro⟩, True.intro⟩, step70660⟩, True.intro⟩, step70661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51303 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step51304 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step28171 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step51297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51298⟩, step51299⟩, step51300⟩, True.intro⟩, True.intro⟩, step51301⟩, step51302⟩, True.intro⟩, step51303⟩, True.intro⟩, step51304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11297 : Forces 17 181 11 [1,3,0,0,0,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28164⟩, step28165⟩, step28166⟩, True.intro⟩, True.intro⟩, step28167⟩, step28168⟩, True.intro⟩, step28169⟩, True.intro⟩, step28170⟩, step28171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28172 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931281693954cf34618830c2),(4,p 0x218506b109ab5192d2816939544f34618830c2),(12,p 0x218506b0e9ab5192d2814939344f34518828c2),(8,p 0x2184d6b0c98b51729281293913cb24418820c2),(4,p 0x109ad6992d6a14948f3491c318818c2),(2,p 0x426b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51305 : Forces 17 181 13 [1,3,11,0,0,0,9,10,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step51306 : Forces 17 181 13 [1,3,11,12,0,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step51307 : Forces 17 181 13 [1,3,11,0,12,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0x86141ac4282d46cc4a0624e54a31488e41872083902),(108,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(108,p 0x86141ac366ad464b4a0524e4c831468a41852082902),(217,p 0x86141ac366ad464a4a0524e4c831468a41852082902),(108,p 0x86141ac3662d464a4a0524e4c831468a41852082902),(324,p 0x839c2d6b1294863182108)] ?_
  decide +kernel

theorem step70662 : Forces 17 181 14 [1,3,11,0,0,12,9,10,0,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70663 : Forces 17 181 14 [1,3,11,13,0,12,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70664 : Forces 17 181 14 [1,3,11,0,13,12,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70665 : Forces 17 181 14 [1,3,11,0,0,12,9,10,13,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step70666 : Forces 17 181 14 [1,3,11,0,0,12,9,10,0,8,13,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70667 : Forces 17 181 14 [1,3,11,0,0,12,9,10,0,8,0,6,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step70668 : Forces 17 181 14 [1,3,11,0,0,12,9,10,0,8,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step51308 : Forces 17 181 13 [1,3,11,0,0,12,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70663⟩, step70664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70665⟩, True.intro⟩, step70666⟩, True.intro⟩, step70667⟩, step70668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51309 : Forces 17 181 13 [1,3,11,0,0,0,9,10,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x86141ac426ad4316918b40b59caa678c41862083102),(244,p 0x86141ac3a6ad4316918b40b59caa268a41852082902),(182,p 0x218506b0d98b50c5a4aa268a41852082902),(243,p 0x218506b0d98b50c5a49a258a41852082902),(365,p 0x10ba6b5864c5a889e58841842082102),(30,p 0x426b5a64b5a879a2108),(152,p 0x294a)] ?_
  decide +kernel

theorem step51310 : Forces 17 181 13 [1,3,11,0,0,0,9,10,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x86141ac20d58e6a8d98940c49caa288e41862083102),(1,p 0x109ad6894a46962108)] ?_
  decide +kernel

theorem step51311 : Forces 17 181 13 [1,3,11,0,0,0,9,10,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 9997 [(317,p 0x850734839874d5a8c96940a49caa278c41852082902),(318,p 0x850734839874d5a8c96940a49c9a278c41852082902),(317,p 0x850734839874d5a8c96940a49c9a268a41852082902),(159,p 0x10738c96b5094a47962108)] ?_
  decide +kernel

theorem step51312 : Forces 17 181 13 [1,3,11,0,0,0,9,10,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step28173 : Forces 17 181 12 [1,3,11,0,0,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51306⟩, step51307⟩, step51308⟩, True.intro⟩, True.intro⟩, step51309⟩, True.intro⟩, step51310⟩, True.intro⟩, step51311⟩, step51312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28174 : Forces 17 181 12 [1,3,0,11,0,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(230,p 0x10c2835884e5a8c98940b49caa2414834618830c2),(575,p 0x10c283586cd5a8c96940a49c9a239482c518828c2),(115,p 0x10ba6b5864c5a8a94940949c89a294824418820c2),(229,p 0x85d35ac3262d45494a089a294824418820c2),(230,p 0xe738318c)] ?_
  decide +kernel

theorem step28175 : Forces 17 181 12 [1,3,0,0,11,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(115,p 0x10c283588505a8d98940c49ca9462913c718838c2),(230,p 0x10c283588505a8d98940c49ca9262913c718838c2),(345,p 0x10c283586cc5a8c96940a49c990628d2c518828c2),(115,p 0x10c283586cc5a8b94940a49c990628d2c518828c2),(689,p 0xe73818c6)] ?_
  decide +kernel

theorem step51313 : Forces 17 181 13 [1,3,0,0,0,11,9,10,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70669 : Forces 17 181 14 [1,3,12,0,0,11,9,10,0,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70670 : Forces 17 181 14 [1,3,12,13,0,11,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70671 : Forces 17 181 14 [1,3,12,0,13,11,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70672 : Forces 17 181 14 [1,3,12,0,0,11,9,10,13,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step70673 : Forces 17 181 14 [1,3,12,0,0,11,9,10,0,8,13,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70674 : Forces 17 181 14 [1,3,12,0,0,11,9,10,0,8,0,6,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step70675 : Forces 17 181 14 [1,3,12,0,0,11,9,10,0,8,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step51314 : Forces 17 181 13 [1,3,12,0,0,11,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70670⟩, step70671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70672⟩, True.intro⟩, step70673⟩, True.intro⟩, step70674⟩, step70675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51315 : Forces 17 181 13 [1,3,0,12,0,11,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step51316 : Forces 17 181 13 [1,3,0,0,12,11,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(432,p 0x86141ac427ad46cc4a05a4e29261492913c718838c2),(109,p 0x86141ac3a6ad464b4a0524e292612928f34618830c2),(108,p 0x430a0d61b316a2e5250292712930d2c418820c2),(216,p 0x10ba6b5864b5a8a9294091c318818c2),(270,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step51317 : Forces 17 181 13 [1,3,0,0,0,11,9,10,12,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step51318 : Forces 17 181 13 [1,3,0,0,0,11,9,10,0,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step51319 : Forces 17 181 13 [1,3,0,0,0,11,9,10,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step51320 : Forces 17 181 13 [1,3,0,0,0,11,9,10,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step28176 : Forces 17 181 12 [1,3,0,0,0,11,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51314⟩, step51315⟩, step51316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51317⟩, True.intro⟩, step51318⟩, True.intro⟩, step51319⟩, step51320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28177 : Forces 17 181 12 [1,3,0,0,0,0,9,10,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step28178 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step28179 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x10a0e6907310a0b51b35281893955513c618830c2),(72,p 0x10a0e690730f9ab5192d2814939344f34518828c2),(686,p 0x10a0e690730e9ab5192d2814939344f34518828c2),(72,p 0x10a0e690730e9ab5192d2814939344b24418820c2),(19,p 0x10a0e690730d98b517292814939344b24418820c2),(72,p 0x10a0e690730d98b51729281493933cb24418820c2)] ?_
  decide +kernel

theorem step51321 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51322 : Forces 17 181 13 [1,3,12,0,0,0,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step51323 : Forces 17 181 13 [1,3,0,12,0,0,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(230,p 0x42835884e5a8c98940b49caa2414834618830c2),(575,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(115,p 0x3a6b5864c5a8a94940949c89a294824418820c2),(229,p 0x1d35ac3262d45494a089a294824418820c2)] ?_
  decide +kernel

theorem step51324 : Forces 17 181 13 [1,3,0,0,12,0,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(311,p 0x4283588505a8d98940c49ca9462913c718838c2),(124,p 0x42835874d5a8c96940a49c990628d2c518828c2),(248,p 0x4283586cc5a8c94940a49c990628d2c518828c2),(124,p 0x4283586cc5a8c94940a49c890628d2c518828c2),(249,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step70676 : Forces 17 181 14 [1,3,0,0,0,12,9,10,0,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70677 : Forces 17 181 14 [1,3,13,0,0,12,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step86331 : Forces 17 181 15 [1,3,0,13,0,12,9,10,0,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86332 : Forces 17 181 15 [1,3,14,13,0,12,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86333 : Forces 17 181 15 [1,3,0,13,14,12,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86334 : Forces 17 181 15 [1,3,0,13,0,12,9,10,14,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(198,p 0x10a0d621416a1ab48c5a062ce2d662641483c718838c2),(355,p 0x4283586cc5a862d22d682239482c518828c2),(277,p 0x2141ac3662d431691e39482c418820c2),(316,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86335 : Forces 17 181 15 [1,3,0,13,0,12,9,10,0,8,14,6,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a0624e292622414834618830c2),(666,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86336 : Forces 17 181 15 [1,3,0,13,0,12,9,10,0,8,0,6,14,11,5,2] [] Required := by
  refine collision 5 8 11 14 31 ?_
  decide +kernel

theorem step70678 : Forces 17 181 14 [1,3,0,13,0,12,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86332⟩, True.intro⟩, step86333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86334⟩, True.intro⟩, step86335⟩, True.intro⟩, step86336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70679 : Forces 17 181 14 [1,3,0,0,13,12,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(371,p 0x10a0d61b316a325250292712930d2c518828c2),(370,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step70680 : Forces 17 181 14 [1,3,0,0,0,12,9,10,13,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step70681 : Forces 17 181 14 [1,3,0,0,0,12,9,10,0,8,13,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70682 : Forces 17 181 14 [1,3,0,0,0,12,9,10,0,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step51325 : Forces 17 181 13 [1,3,0,0,0,12,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70677⟩, step70678⟩, step70679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70680⟩, True.intro⟩, step70681⟩, True.intro⟩, step70682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51326 : Forces 17 181 13 [1,3,0,0,0,0,9,10,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(94,p 0x42835874d5a862d2316818b3954cf2c518828c2),(282,p 0x42835874d5a862d2316816b3954cf2c518828c2),(93,p 0x2141ac3662d4316916b4154cf2c518828c2),(94,p 0x2141ac3662d4316916b41544f2c518828c2),(282,p 0x2141ac3662d4316916b41344d2c518828c2),(282,p 0x109ad619316a16b4913cb24418820c2),(235,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step51327 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step51328 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step28180 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step51321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51322⟩, step51323⟩, step51324⟩, step51325⟩, True.intro⟩, True.intro⟩, step51326⟩, True.intro⟩, step51327⟩, True.intro⟩, step51328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11298 : Forces 17 181 11 [1,3,0,0,0,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28173⟩, step28174⟩, step28175⟩, step28176⟩, True.intro⟩, True.intro⟩, step28177⟩, True.intro⟩, step28178⟩, True.intro⟩, step28179⟩, step28180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11299 : Forces 17 181 11 [1,3,0,0,0,0,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(252,p 0x218506b10a0b50d5a4c9883975513c718838c2),(62,p 0x218506b0d9ab50c5a4b94839544f2c518828c2),(32,p 0x218506b0d98b50c5a4a94839344d2c518828c2),(503,p 0x218506b0d98b50c5a4a9483933cd2c518828c2),(94,p 0x426b5a64b5a8990838f2c91c318818c2),(189,p 0x426b5a316b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step11300 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 10001 [(389,p 0x218506b0835641aa36c9883974513c718838c2),(250,p 0x218506b0735635aa32c96839344f2c518828c2),(55,p 0x85b35ac2a990838f34924418820c2),(28,p 0x85b35ac2a990838f2c924418820c2),(56,p 0x2135ad2a890838f2c91c318818c2),(416,p 0x84d6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11301 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x2141cd20e61d356a32b94839344f34518828c2),(167,p 0x2141cd20e61d356a32b9483933cb24418820c2),(167,p 0x10840631818c6)] ?_
  decide +kernel

end Pure17L181
