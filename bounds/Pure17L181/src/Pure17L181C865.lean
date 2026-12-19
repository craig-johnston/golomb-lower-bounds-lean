import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28109 : Forces 17 181 12 [1,3,0,0,0,9,10,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41c520c4cf34618830c2),(4,p 0x218506b109ab5195cb41c520c44f34618830c2),(12,p 0x218506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x2184d6b0c98b51754941c420c3cb24418820c2),(4,p 0x426b5a64b5a8aa2420e3491c318818c2),(2,p 0x426b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step51137 : Forces 17 181 13 [1,3,11,0,0,9,10,0,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step51138 : Forces 17 181 13 [1,3,11,12,0,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step51139 : Forces 17 181 13 [1,3,11,0,12,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(426,p 0x86141ac427ad46d92d0714830a41488e41872083902),(212,p 0x86141ac3a6ad4657290714830941478c41862083102),(639,p 0x426b5a2d6b264210)] ?_
  decide +kernel

theorem step70449 : Forces 17 181 14 [1,3,11,0,0,9,10,12,0,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70450 : Forces 17 181 14 [1,3,11,13,0,9,10,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70451 : Forces 17 181 14 [1,3,11,0,13,9,10,12,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step70452 : Forces 17 181 14 [1,3,11,0,0,9,10,12,13,8,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(279,p 0x218506b109cb50d5a462d031672688e41872083902),(209,p 0x10c283586cd5a862d22d682268a41852082902),(244,p 0x86141ac3662d431692268a41852082902),(139,p 0x42d9ad6192d6a1a48841842082102),(627,p 0x10b66b58316b162108)] ?_
  decide +kernel

theorem step70453 : Forces 17 181 14 [1,3,11,0,0,9,10,12,0,8,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70454 : Forces 17 181 14 [1,3,11,0,0,9,10,12,0,8,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step70455 : Forces 17 181 14 [1,3,11,0,0,9,10,12,0,8,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step51140 : Forces 17 181 13 [1,3,11,0,0,9,10,12,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70450⟩, step70451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70452⟩, True.intro⟩, step70453⟩, True.intro⟩, step70454⟩, step70455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70456 : Forces 17 181 14 [1,3,11,0,0,9,10,0,12,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step70457 : Forces 17 181 14 [1,3,11,13,0,9,10,0,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(133,p 0x430a0d6213d6a1ab499310716831320a40e51872883942),(134,p 0x430a0d621396a1ab4992d071483131ca40e51872883942),(533,p 0x430a0d61b316a18b495290712830f1ca40a51852882942),(533,p 0x85b35ac325ad44c841c294a)] ?_
  decide +kernel

theorem step70458 : Forces 17 181 14 [1,3,11,0,13,9,10,0,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(100,p 0x430a0d621416a1ab499310714830a41488e41872083902),(298,p 0x430a0d621356a1ab4992d0714830a41488e41872083902),(100,p 0x430a0d621356a1ab4992d0714830a41478e41872083902),(99,p 0x430a0d621356a1ab497290714830941478c41862083102),(348,p 0x85b35ac16b5884202108),(150,p 0x42d9ad60b5ac4210),(348,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step70459 : Forces 17 181 14 [1,3,11,0,0,9,10,13,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(279,p 0x218506b109cb50d5a462d031672688e41872083902),(209,p 0x10c283586cd5a862d22d682268a41852082902),(244,p 0x86141ac3662d431692268a41852082902),(139,p 0x42d9ad6192d6a1a48841842082102),(627,p 0x10b66b58316b162108)] ?_
  decide +kernel

theorem step70460 : Forces 17 181 14 [1,3,11,0,0,9,10,0,12,8,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70461 : Forces 17 181 14 [1,3,11,0,0,9,10,0,12,8,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step70462 : Forces 17 181 14 [1,3,11,0,0,9,10,0,12,8,0,6,0,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step51141 : Forces 17 181 13 [1,3,11,0,0,9,10,0,12,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70457⟩, step70458⟩, True.intro⟩, True.intro⟩, step70459⟩, True.intro⟩, True.intro⟩, step70460⟩, True.intro⟩, step70461⟩, step70462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51142 : Forces 17 181 13 [1,3,11,0,0,9,10,0,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 10004 [(132,p 0x86141ac20d5906a8eb6620e31062688e41872083902),(526,p 0x86141ac20d58d6a8cae5a0e29062278c41862083102),(131,p 0x10b66b5855321071a48841842082102),(132,p 0x426b5a55121071a2108),(132,p 0x426b5a5512107162108),(131,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step51143 : Forces 17 181 13 [1,3,11,0,0,9,10,0,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10002 [(18,p 0x85073483988505a90b66a0e31062a88e41872083902),(806,p 0x850734839874d5a8cae520e25062278c41852082902),(144,p 0x85073483986cd5a8caa520e25061e58841842082102),(107,p 0x41ce325ad455121071a2108)] ?_
  decide +kernel

theorem step51144 : Forces 17 181 13 [1,3,11,0,0,9,10,0,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step28110 : Forces 17 181 12 [1,3,11,0,0,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51138⟩, step51139⟩, True.intro⟩, True.intro⟩, step51140⟩, step51141⟩, True.intro⟩, step51142⟩, True.intro⟩, step51143⟩, step51144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51145 : Forces 17 181 13 [1,3,0,11,0,9,10,0,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e290626394834618830c2),(4,p 0x10c2835884d5a8cae5a0e290622394834618830c2),(12,p 0x10c2835874d5a8cae520e250622394834518828c2),(8,p 0x10c26b5864c5a8baa4a0e21061e294824418820c2),(4,p 0x84d6b4c96b51544841c314a1c318818c2),(2,p 0x84d6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51146 : Forces 17 181 13 [1,3,12,11,0,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step51147 : Forces 17 181 13 [1,3,0,11,12,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x86141ac4282d46d9310716830941442083c718838c2),(41,p 0x430a0d621396a32c96838a4184a0a34618830c2),(16,p 0x430a0d621396a32c96838a418420a34618830c2),(106,p 0x430a0d621396a32c94838a418420a34618830c2),(58,p 0x430a0d621356a32c94838a418420a34618830c2),(90,p 0x430a0d61f356a32c94838a418420a34618830c2),(16,p 0x430a0d61f356a32c94838a418420a34518828c2),(344,p 0x430a0d61b316a32a948389418420a2c518828c2),(24,p 0x218506b0d98b51954a41c4a0c2c418820c2),(115,p 0x10b66b5864b5a8aa6420e24318818c2),(24,p 0x109ad68c5acaa2420e24318818c2),(33,p 0x109ad68c5acaa2420e1c318818c2),(25,p 0x20e70c5ac9a2420e1c318818c2),(90,p 0x839c2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step51148 : Forces 17 181 13 [1,3,0,11,0,9,10,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step51149 : Forces 17 181 13 [1,3,0,11,0,9,10,0,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(168,p 0x86141ac4282d4356932620e2d062641483c718838c2),(21,p 0x86141ac3a6ad431692e520e29061e394834518828c2),(650,p 0x86141ac366ad431692e520e29061e394834518828c2),(21,p 0x86141ac366ad431692a4a0e21061a294824418820c2),(104,p 0x85b35ac3262d44c841c314a24418820c2),(21,p 0xe73818c6)] ?_
  decide +kernel

theorem step51150 : Forces 17 181 13 [1,3,0,11,0,9,10,0,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x86141ac20d5906a8db2620e31062641483c718838c2),(769,p 0x426b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51151 : Forces 17 181 13 [1,3,0,11,0,9,10,0,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10003 [(96,p 0x85073483988505a8db25a0e290622394834618830c2),(769,p 0x850734839874d5a8cae520e250622394834518828c2),(97,p 0x85073483986cd5a8aaa4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step51152 : Forces 17 181 13 [1,3,0,11,0,9,10,0,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step28111 : Forces 17 181 12 [1,3,0,11,0,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51146⟩, True.intro⟩, step51147⟩, True.intro⟩, True.intro⟩, step51148⟩, step51149⟩, True.intro⟩, step51150⟩, True.intro⟩, step51151⟩, step51152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28112 : Forces 17 181 12 [1,3,0,0,11,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(465,p 0x10c2835884f5a8db25a0e29061482913c718838c2),(233,p 0x10c283586cc5a8caa520e250610828d2c418820c2),(465,p 0x109ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step51153 : Forces 17 181 13 [1,3,0,0,0,9,10,11,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70463 : Forces 17 181 14 [1,3,12,0,0,9,10,11,0,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70464 : Forces 17 181 14 [1,3,12,13,0,9,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70465 : Forces 17 181 14 [1,3,12,0,13,9,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70466 : Forces 17 181 14 [1,3,12,0,0,9,10,11,13,8,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step70467 : Forces 17 181 14 [1,3,12,0,0,9,10,11,0,8,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70468 : Forces 17 181 14 [1,3,12,0,0,9,10,11,0,8,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step86194 : Forces 17 181 15 [1,3,12,0,0,9,10,11,0,8,0,6,0,13,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step86195 : Forces 17 181 15 [1,3,12,14,0,9,10,11,0,8,0,6,0,13,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step86196 : Forces 17 181 15 [1,3,12,0,14,9,10,11,0,8,0,6,0,13,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0d621416a366250312714930a49488e41872083902),(308,p 0x8506b0d9ab5192d2814938a49878c41862083102),(307,p 0x8506b0d9ab519292814938949868a41852082902),(616,p 0x6cd6b0c96b50a4a42108)] ?_
  decide +kernel

theorem step86197 : Forces 17 181 15 [1,3,12,0,0,9,10,11,14,8,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step86198 : Forces 17 181 15 [1,3,12,0,0,9,10,11,0,8,14,6,0,13,5,2] [] Required := by
  refine collision 10 12 13 16 20 ?_
  decide +kernel

theorem step86199 : Forces 17 181 15 [1,3,12,0,0,9,10,11,0,8,0,6,14,13,5,2] [] Required := by
  refine collision 11 13 13 16 20 ?_
  decide +kernel

theorem step70469 : Forces 17 181 14 [1,3,12,0,0,9,10,11,0,8,0,6,0,13,5,2] [] Required := by
  refine splitGap ?_ step86194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86195⟩, step86196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86197⟩, True.intro⟩, step86198⟩, True.intro⟩, step86199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51154 : Forces 17 181 13 [1,3,12,0,0,9,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70464⟩, step70465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70466⟩, True.intro⟩, step70467⟩, True.intro⟩, step70468⟩, step70469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51155 : Forces 17 181 13 [1,3,0,12,0,9,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step51156 : Forces 17 181 13 [1,3,0,0,12,9,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step51157 : Forces 17 181 13 [1,3,0,0,0,9,10,11,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step51158 : Forces 17 181 13 [1,3,0,0,0,9,10,11,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x86141ac20d5906a8d9a940c49c624c4d13c718838c2),(1,p 0x86141ac20d58d6a8c96940b49c524c44f34618830c2),(2,p 0x84d6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step51159 : Forces 17 181 13 [1,3,0,0,0,9,10,11,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step51160 : Forces 17 181 13 [1,3,0,0,0,9,10,11,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step28113 : Forces 17 181 12 [1,3,0,0,0,9,10,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51154⟩, step51155⟩, step51156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51157⟩, True.intro⟩, step51158⟩, True.intro⟩, step51159⟩, step51160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28114 : Forces 17 181 12 [1,3,0,0,0,9,10,0,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step28115 : Forces 17 181 12 [1,3,0,0,0,9,10,0,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step28116 : Forces 17 181 12 [1,3,0,0,0,9,10,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 122 [(1,p 0x10a0e69073109ab51964b41c520c4cf34618830c2),(9,p 0x10a0e690730e9ab5195ca41c4a0c44f34518828c2),(2,p 0x10a0e690730e9ab51954a41c4a0c3cb24418820c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step51161 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step51162 : Forces 17 181 13 [1,3,12,0,0,9,10,0,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step70470 : Forces 17 181 14 [1,3,0,12,0,9,10,0,0,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70471 : Forces 17 181 14 [1,3,13,12,0,9,10,0,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step70472 : Forces 17 181 14 [1,3,0,12,13,9,10,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step86200 : Forces 17 181 15 [1,3,0,12,0,9,10,13,0,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86201 : Forces 17 181 15 [1,3,14,12,0,9,10,13,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86202 : Forces 17 181 15 [1,3,0,12,14,9,10,13,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step86203 : Forces 17 181 15 [1,3,0,12,0,9,10,13,14,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(198,p 0x10a0d621416a1ab48c5a062ce2d662641483c718838c2),(355,p 0x4283586cc5a862d22d682239482c518828c2),(277,p 0x2141ac3662d431691e39482c418820c2),(316,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86204 : Forces 17 181 15 [1,3,0,12,0,9,10,13,0,8,14,6,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a0624e292622414834618830c2),(666,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86205 : Forces 17 181 15 [1,3,0,12,0,9,10,13,0,8,0,6,14,11,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step70473 : Forces 17 181 14 [1,3,0,12,0,9,10,13,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86201⟩, True.intro⟩, step86202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86203⟩, True.intro⟩, step86204⟩, True.intro⟩, step86205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86206 : Forces 17 181 15 [1,3,0,12,0,9,10,0,13,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step86207 : Forces 17 181 15 [1,3,14,12,0,9,10,0,13,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86208 : Forces 17 181 15 [1,3,0,12,14,9,10,0,13,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x10a0d621416a1ab499310716830941442083c718838c2),(41,p 0x8506b109cb50c5a4c96838a4184a0a34618830c2),(16,p 0x8506b109cb50c5a4c96838a418420a34618830c2),(106,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(58,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(90,p 0x8506b0f9ab50c5a4c94838a418420a34618830c2),(16,p 0x8506b0f9ab50c5a4c94838a418420a34518828c2),(344,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(24,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(115,p 0xd9ad6192d6a26420e24318818c2),(24,p 0x6b5a316b22420e24318818c2),(33,p 0x6b5a316b22420e1c318818c2),(25,p 0x316b22420e1c318818c2),(90,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step86209 : Forces 17 181 15 [1,3,0,12,0,9,10,14,13,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(198,p 0x10a0d621416a1ab48c5a062ce2d662641483c718838c2),(355,p 0x4283586cc5a862d22d682239482c518828c2),(277,p 0x2141ac3662d431691e39482c418820c2),(316,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86210 : Forces 17 181 15 [1,3,0,12,0,9,10,0,13,8,14,6,0,11,5,2] [] Required := by
  refine priced 10002 [(365,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(229,p 0x8506b0835635aa2e5a0e290622394834618830c2),(91,p 0x42835835ab2a4a0e25061e314824418820c2),(411,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step86211 : Forces 17 181 15 [1,3,0,12,0,9,10,0,13,8,0,6,14,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step70474 : Forces 17 181 14 [1,3,0,12,0,9,10,0,13,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86207⟩, True.intro⟩, step86208⟩, True.intro⟩, True.intro⟩, step86209⟩, True.intro⟩, True.intro⟩, step86210⟩, True.intro⟩, step86211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70475 : Forces 17 181 14 [1,3,0,12,0,9,10,0,0,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70476 : Forces 17 181 14 [1,3,0,12,0,9,10,0,0,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step51163 : Forces 17 181 13 [1,3,0,12,0,9,10,0,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70471⟩, True.intro⟩, step70472⟩, True.intro⟩, True.intro⟩, step70473⟩, step70474⟩, True.intro⟩, step70475⟩, True.intro⟩, step70476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51164 : Forces 17 181 13 [1,3,0,0,12,9,10,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(341,p 0x4283588505a8db2620e29061482913c718838c2),(151,p 0x42835874d5a8cae520e290610828f34518828c2),(152,p 0x4283586cc5a8caa520e250610828f2c518828c2),(76,p 0x4283586cc5a8baa520e250610828d2c418820c2),(492,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step70477 : Forces 17 181 14 [1,3,0,0,0,9,10,12,0,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70478 : Forces 17 181 14 [1,3,13,0,0,9,10,12,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step86212 : Forces 17 181 15 [1,3,0,13,0,9,10,12,0,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86213 : Forces 17 181 15 [1,3,14,13,0,9,10,12,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86214 : Forces 17 181 15 [1,3,0,13,14,9,10,12,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86215 : Forces 17 181 15 [1,3,0,13,0,9,10,12,14,8,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step86216 : Forces 17 181 15 [1,3,0,13,0,9,10,12,0,8,14,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step86217 : Forces 17 181 15 [1,3,0,13,0,9,10,12,0,8,0,6,14,11,5,2] [] Required := by
  refine collision 5 8 11 14 31 ?_
  decide +kernel

theorem step70479 : Forces 17 181 14 [1,3,0,13,0,9,10,12,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86213⟩, True.intro⟩, step86214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86215⟩, True.intro⟩, step86216⟩, True.intro⟩, step86217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70480 : Forces 17 181 14 [1,3,0,0,13,9,10,12,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step70481 : Forces 17 181 14 [1,3,0,0,0,9,10,12,13,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70482 : Forces 17 181 14 [1,3,0,0,0,9,10,12,0,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70483 : Forces 17 181 14 [1,3,0,0,0,9,10,12,0,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step51165 : Forces 17 181 13 [1,3,0,0,0,9,10,12,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70478⟩, step70479⟩, step70480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70481⟩, True.intro⟩, step70482⟩, True.intro⟩, step70483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70484 : Forces 17 181 14 [1,3,0,0,0,9,10,0,12,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step70485 : Forces 17 181 14 [1,3,13,0,0,9,10,0,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step86218 : Forces 17 181 15 [1,3,0,13,0,9,10,0,12,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step86219 : Forces 17 181 15 [1,3,14,13,0,9,10,0,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86220 : Forces 17 181 15 [1,3,0,13,14,9,10,0,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x10a0d621416a1ab499310716830941442083c718838c2),(41,p 0x8506b109cb50c5a4c96838a4184a0a34618830c2),(16,p 0x8506b109cb50c5a4c96838a418420a34618830c2),(106,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(58,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(90,p 0x8506b0f9ab50c5a4c94838a418420a34618830c2),(16,p 0x8506b0f9ab50c5a4c94838a418420a34518828c2),(344,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(24,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(115,p 0xd9ad6192d6a26420e24318818c2),(24,p 0x6b5a316b22420e24318818c2),(33,p 0x6b5a316b22420e1c318818c2),(25,p 0x316b22420e1c318818c2),(90,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step86221 : Forces 17 181 15 [1,3,0,13,0,9,10,14,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(198,p 0x10a0d621416a1ab48c5a062ce2d662641483c718838c2),(355,p 0x4283586cc5a862d22d682239482c518828c2),(277,p 0x2141ac3662d431691e39482c418820c2),(316,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86222 : Forces 17 181 15 [1,3,0,13,0,9,10,0,12,8,14,6,0,11,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step86223 : Forces 17 181 15 [1,3,0,13,0,9,10,0,12,8,0,6,14,11,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step70486 : Forces 17 181 14 [1,3,0,13,0,9,10,0,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86219⟩, True.intro⟩, step86220⟩, True.intro⟩, True.intro⟩, step86221⟩, True.intro⟩, True.intro⟩, step86222⟩, True.intro⟩, step86223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70487 : Forces 17 181 14 [1,3,0,0,13,9,10,0,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac4282d4396932620e29061482913c718838c2),(351,p 0x2141ac3662d431692a520e290610828f2c518828c2),(526,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step70488 : Forces 17 181 14 [1,3,0,0,0,9,10,13,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70489 : Forces 17 181 14 [1,3,0,0,0,9,10,0,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70490 : Forces 17 181 14 [1,3,0,0,0,9,10,0,12,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step51166 : Forces 17 181 13 [1,3,0,0,0,9,10,0,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70485⟩, step70486⟩, step70487⟩, True.intro⟩, True.intro⟩, step70488⟩, True.intro⟩, True.intro⟩, step70489⟩, True.intro⟩, step70490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51167 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step51168 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step28117 : Forces 17 181 12 [1,3,0,0,0,9,10,0,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step51161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51162⟩, step51163⟩, step51164⟩, True.intro⟩, True.intro⟩, step51165⟩, step51166⟩, True.intro⟩, step51167⟩, True.intro⟩, step51168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11287 : Forces 17 181 11 [1,3,0,0,0,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28110⟩, step28111⟩, step28112⟩, True.intro⟩, True.intro⟩, step28113⟩, step28114⟩, True.intro⟩, step28115⟩, True.intro⟩, step28116⟩, step28117⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
