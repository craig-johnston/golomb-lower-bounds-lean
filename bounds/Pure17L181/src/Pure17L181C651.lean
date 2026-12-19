import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24512 : Forces 17 181 12 [1,3,9,0,0,0,8,0,0,6,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51964b41caa678c41862083102),(4,p 0x21861418b1ac5195cb41caa278c41862083102),(12,p 0x21861398b1ac5195ca41c9a278c41852082902),(8,p 0x2185b318b18c51754941c89e58841842082102),(4,p 0x10b6c98c59544841c79a2108),(2,p 0x10b663184c84206962108)] ?_
  decide +kernel

theorem step24513 : Forces 17 181 12 [1,3,9,11,0,0,8,0,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x10c30a0c590628db25a0e5d51ca40e51872883942),(129,p 0x10c30a0c58e628db25a0e5511ca40e51862883142),(42,p 0x10c309cc58d628cae520e4d11ca40c51862883142),(428,p 0x10c309ac58d628cae520e4d118a40c51852882942),(256,p 0x430b66316318a2ea9083913c52902946),(43,p 0x85d6cc62c6314555210722314a),(299,p 0x10b6631855121071e294a),(171,p 0xeb6631821081a294a)] ?_
  decide +kernel

theorem step24514 : Forces 17 181 12 [1,3,9,0,11,0,8,0,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(218,p 0x10c30a0c590628db2620e5ca31488e41872083902),(73,p 0x10c30a0c590628db25a0e54931488e41872083902),(73,p 0x10c309ac58d628cae520e44831468a41852082902),(509,p 0x10c2d9ac58c628baa4a0e44731458a41852082902),(327,p 0x216cc63099084063182108),(945,p 0xeb663184c8420318c)] ?_
  decide +kernel

theorem step24515 : Forces 17 181 12 [1,3,9,0,0,11,8,0,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(233,p 0x10c30a0c590628db2620e2d062688e41872083902),(77,p 0x10c30a0c58e628db2620e2d062688e41872083902),(155,p 0x10c30a0c58e628db25a0e2d062288e41872083902),(310,p 0x10c2d98c58c628baa4a0e21061e58841842082102),(543,p 0x42d98c6132108162108)] ?_
  decide +kernel

theorem step24516 : Forces 17 181 12 [1,3,9,0,0,0,8,11,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x3ad98c6094a46962108)] ?_
  decide +kernel

theorem step24517 : Forces 17 181 12 [1,3,9,0,0,0,8,0,11,6,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x3ad98c6084206962108)] ?_
  decide +kernel

theorem step24518 : Forces 17 181 12 [1,3,9,0,0,0,8,0,0,6,10,11,0,0,5,2] [] Required := by
  refine priced 10005 [(133,p 0x10c2835841ab20d51b64c41cba688e41872083902),(134,p 0x10c2835841ab1ed51b64c41cba688e41872083902),(133,p 0x10c2835841ab1ed51b64c41caa278c41862083102),(267,p 0x10c2835839ab1ad5195ca41c9a278c41852082902),(266,p 0x426b5a55121071a5922106),(267,p 0x426b5a4c84206962108),(133,p 0x4210)] ?_
  decide +kernel

theorem step24519 : Forces 17 181 12 [1,3,9,0,0,0,8,0,0,6,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(116,p 0x10a0e6a1418b20c51b64c41cbaa88e41872083902),(173,p 0x10a0e6a1418b20c51b5cb41caa288e41872083902),(116,p 0x10a0e69d358b1ac51754a41c89e68a41852082902),(809,p 0x10a0e69b358b18c51754941c89e58841842082102),(694,p 0x294a)] ?_
  decide +kernel

theorem step24520 : Forces 17 181 12 [1,3,9,0,0,0,8,0,0,6,10,0,0,11,5,2] [] Required := by
  refine collision 9 11 13 15 16 ?_
  decide +kernel

theorem step10059 : Forces 17 181 11 [1,3,9,0,0,0,8,0,0,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24513⟩, step24514⟩, step24515⟩, True.intro⟩, step24516⟩, step24517⟩, True.intro⟩, True.intro⟩, step24518⟩, step24519⟩, step24520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24521 : Forces 17 181 12 [1,3,9,0,0,0,8,0,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step24522 : Forces 17 181 12 [1,3,9,11,0,0,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step82441 : Forces 17 181 15 [1,3,9,0,11,0,8,0,0,6,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e54931478c41862083102),(4,p 0x10c2835884d5a8cae5a0e54831478c41862083102),(12,p 0x10c2835874d5a8cae520e4c831478c41852082902),(8,p 0x10c26b5864c5a8baa4a0e44731458841842082102),(4,p 0x426b5a64b5a8aa2420e3c63142108),(2,p 0x109ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step82442 : Forces 17 181 15 [1,3,9,14,11,0,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x86141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x218506b0e9ab5195ca41c99062873103186),(8,p 0x86135ac3262d45d5250722398a),(4,p 0x2135ad325ad455121071e318a),(2,p 0x84d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step82443 : Forces 17 181 15 [1,3,9,0,11,14,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(330,p 0x86141ac4282d46d9310714830a41488e41872083902),(219,p 0x86141ac366ad4657290714830841478c41852082902),(220,p 0x86141ac366ad4655290712830841468a41852082902)] ?_
  decide +kernel

theorem step82444 : Forces 17 181 15 [1,3,9,0,11,0,8,14,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0x86141ac4282d46cc4a0624e54a31488e41872083902),(271,p 0x86141ac366ad464b4a0524e4c831478c41852082902),(270,p 0x86141ac366ad464b4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step82445 : Forces 17 181 15 [1,3,9,0,11,0,8,0,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0x86141ac4282d4356932620e54a31488e41872083902),(271,p 0x86141ac366ad431692e520e4c831478c41852082902),(270,p 0x86141ac366ad431692e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step82446 : Forces 17 181 15 [1,3,9,0,11,0,8,0,0,6,14,10,0,0,5,2] [] Required := by
  refine priced 10003 [(67,p 0x86141ac20d5906a8db2620e5ca31488e41872083902),(333,p 0x86141ac20d5906a8db2620e54931488e41872083902),(267,p 0x86141ac1ad58d6a8cae520e44831468a41852082902),(266,p 0x84d6b4aa2420e1cc6122106),(267,p 0x2135ad2a89083863182108)] ?_
  decide +kernel

theorem step82447 : Forces 17 181 15 [1,3,9,0,11,0,8,0,0,6,0,10,14,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x85073483988505a8db25a0e54a31478e41872083902),(1,p 0x85073483986cd5a8cae520e4c831468a41852082902),(1,p 0x85073483986cd5a8baa520e44831468a41852082902),(1,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step103384 : Forces 17 181 16 [1,3,9,0,11,0,8,0,0,6,0,10,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e54931478c41862083102),(4,p 0x42835884d5a8cae5a0e54831478c41862083102),(12,p 0x42835874d5a8cae520e4c831478c41852082902),(8,p 0x426b5864c5a8baa4a0e44731458841842082102),(4,p 0x6b5a64b5a8aa2420e3c63142108),(2,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step103385 : Forces 17 181 16 [1,3,9,15,11,0,8,0,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x2141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x8506b0e9ab5195ca41c99062873103186),(8,p 0x2135ac3262d45d5250722398a),(4,p 0x35ad325ad455121071e318a),(2,p 0xd6b45ad64c8420318c)] ?_
  decide +kernel

theorem step103386 : Forces 17 181 16 [1,3,9,0,11,15,8,0,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 9999 [(270,p 0x2141ac4282d46d9310714830a41488e41872083902),(541,p 0x2141ac3662d4655290710830841468a41852082902),(540,p 0xd6b4b96b51544841c2108)] ?_
  decide +kernel

theorem step130587 : Forces 17 181 17 [1,3,9,0,11,0,8,15,0,6,0,10,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x2141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x2141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x2135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x6b5a64b5a852523c63142108),(2,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step130588 : Forces 17 181 17 [1,3,9,16,11,0,8,15,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a8c96940a49c99062873103186),(769,p 0x6cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step156798 : Forces 17 181 18 [1,3,9,0,11,16,8,15,0,6,0,10,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156799 : Forces 17 181 18 [1,3,9,17,11,16,8,15,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step156800 : Forces 17 181 18 [1,3,9,0,11,16,8,15,17,6,0,10,0,14,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step156801 : Forces 17 181 18 [1,3,9,0,11,16,8,15,0,6,17,10,0,14,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step156802 : Forces 17 181 18 [1,3,9,0,11,16,8,15,0,6,0,10,17,14,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step130589 : Forces 17 181 17 [1,3,9,0,11,16,8,15,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step156798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156800⟩, True.intro⟩, step156801⟩, True.intro⟩, step156802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130590 : Forces 17 181 17 [1,3,9,0,11,0,8,15,16,6,0,10,0,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0d98b50c5a45ad04c831468a41852082902),(1,p 0xd6b4b96b5073182108)] ?_
  decide +kernel

theorem step130591 : Forces 17 181 17 [1,3,9,0,11,0,8,15,0,6,16,10,0,14,5,2] [] Required := by
  refine priced 10003 [(337,p 0x10a0d6106ac83546cc4a0624e54a31488e41872083902),(225,p 0x10a0d60d6ac6b5464b4a0524e44831468a41852082902),(225,p 0x84f6b06b5664a4a0524e44831468a41852082902),(224,p 0x35ad1494873182108)] ?_
  decide +kernel

theorem step130592 : Forces 17 181 17 [1,3,9,0,11,0,8,15,0,6,0,10,16,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step103387 : Forces 17 181 16 [1,3,9,0,11,0,8,15,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step130587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130588⟩, True.intro⟩, step130589⟩, True.intro⟩, True.intro⟩, step130590⟩, True.intro⟩, step130591⟩, True.intro⟩, step130592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103388 : Forces 17 181 16 [1,3,9,0,11,0,8,0,15,6,0,10,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step103389 : Forces 17 181 16 [1,3,9,0,11,0,8,0,0,6,15,10,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step103390 : Forces 17 181 16 [1,3,9,0,11,0,8,0,0,6,0,10,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8caa520e44731468a41852082902),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step82448 : Forces 17 181 15 [1,3,9,0,11,0,8,0,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step103384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103385⟩, True.intro⟩, step103386⟩, True.intro⟩, step103387⟩, step103388⟩, True.intro⟩, step103389⟩, True.intro⟩, step103390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66247 : Forces 17 181 14 [1,3,9,0,11,0,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step82441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82442⟩, True.intro⟩, step82443⟩, True.intro⟩, step82444⟩, step82445⟩, True.intro⟩, step82446⟩, True.intro⟩, step82447⟩, step82448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45535 : Forces 17 181 13 [1,3,9,0,11,0,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step66247
  decide +kernel

theorem step24523 : Forces 17 181 12 [1,3,9,0,11,0,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step45535
  decide +kernel

theorem step82449 : Forces 17 181 15 [1,3,9,0,0,11,8,0,0,6,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step82450 : Forces 17 181 15 [1,3,9,14,0,11,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step82451 : Forces 17 181 15 [1,3,9,0,14,11,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x86141ac4282d46d92d0714830a41488e41872083902),(166,p 0x86141ac4272d46d92d0714830941488e41872083902),(223,p 0x86141ac366ad4657290714830841478c41862083102),(55,p 0x86141ac366ad4655290712830841468a41852082902),(945,p 0x216cd6b0b96b51544841c2108)] ?_
  decide +kernel

theorem step103391 : Forces 17 181 16 [1,3,9,0,0,11,8,14,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step103392 : Forces 17 181 16 [1,3,9,15,0,11,8,14,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step103393 : Forces 17 181 16 [1,3,9,0,15,11,8,14,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x430a0d621416a366250312716930a49488e41872083902),(322,p 0x218506b0d9ab5192d2814938a49878c41862083102),(323,p 0x216cd6b0b96b50a4a42108),(645,p 0x3a6b5a)] ?_
  decide +kernel

theorem step103394 : Forces 17 181 16 [1,3,9,0,0,11,8,14,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d22d682268c41852082902),(477,p 0x109ad6992d6a162108)] ?_
  decide +kernel

theorem step103395 : Forces 17 181 16 [1,3,9,0,0,11,8,14,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 9999 [(69,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(417,p 0x430a0d6106ac83546cc4a0624e29262688e41872083902),(278,p 0x42d9ad61525281a48841842082102),(555,p 0x10b66b582929162108),(70,p 0x426b5a2929162108)] ?_
  decide +kernel

theorem step130593 : Forces 17 181 17 [1,3,9,0,0,11,8,14,0,6,0,10,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step130594 : Forces 17 181 17 [1,3,9,16,0,11,8,14,0,6,0,10,15,0,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step130595 : Forces 17 181 17 [1,3,9,0,16,11,8,14,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x2141cd20e621416a366250312716930a49488e41872083902),(555,p 0x10a0e690730d9ab517292814938949868a41852082902),(278,p 0x10738b96b50a4a42108)] ?_
  decide +kernel

theorem step130596 : Forces 17 181 17 [1,3,9,0,0,11,8,14,16,6,0,10,15,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step130597 : Forces 17 181 17 [1,3,9,0,0,11,8,14,0,6,16,10,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step130598 : Forces 17 181 17 [1,3,9,0,0,11,8,14,0,6,0,10,15,16,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad464a4a0524e25262268a41852082902),(1,p 0x2e5ad42529162108)] ?_
  decide +kernel

theorem step103396 : Forces 17 181 16 [1,3,9,0,0,11,8,14,0,6,0,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step130593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130594⟩, step130595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130596⟩, True.intro⟩, step130597⟩, True.intro⟩, True.intro⟩, step130598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103397 : Forces 17 181 16 [1,3,9,0,0,11,8,14,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step82452 : Forces 17 181 15 [1,3,9,0,0,11,8,14,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step103391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103392⟩, step103393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103394⟩, True.intro⟩, step103395⟩, True.intro⟩, step103396⟩, step103397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103398 : Forces 17 181 16 [1,3,9,0,0,11,8,0,14,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step103399 : Forces 17 181 16 [1,3,9,15,0,11,8,0,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1111,p 0x85b35ac3262d44c841c314a),(555,p 0x2135ad16b588420294a)] ?_
  decide +kernel

theorem step103400 : Forces 17 181 16 [1,3,9,0,15,11,8,0,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(157,p 0x430a0d621416a1ab499310716830a41488e41872083902),(157,p 0x430a0d621416a1ab4992d0714830a41478e41872083902),(392,p 0x430a0d61b356a18b497290714830841478c41852082902),(510,p 0x2135ad16b5884202108),(235,p 0x3a6b5a)] ?_
  decide +kernel

theorem step103401 : Forces 17 181 16 [1,3,9,0,0,11,8,15,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d22d682268c41852082902),(477,p 0x109ad6992d6a162108)] ?_
  decide +kernel

theorem step103402 : Forces 17 181 16 [1,3,9,0,0,11,8,0,14,6,15,10,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(247,p 0x42d9ad61321071a48841842082102),(617,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step103403 : Forces 17 181 16 [1,3,9,0,0,11,8,0,14,6,0,10,15,0,5,2] [] Required := by
  refine priced 9999 [(171,p 0x42839a41cc4282d4356932620e2d062a88e41872083902),(85,p 0x42839a41cc366ad431692e520e29062268a41852082902),(342,p 0x42839a41cc366ad431692a520e25062268a41852082902),(342,p 0x42839a41cc366ad431692a520e25061e68a41852082902),(171,p 0x41ce2e5ad42108162108)] ?_
  decide +kernel

theorem step103404 : Forces 17 181 16 [1,3,9,0,0,11,8,0,14,6,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step82453 : Forces 17 181 15 [1,3,9,0,0,11,8,0,14,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step103398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103399⟩, step103400⟩, True.intro⟩, True.intro⟩, step103401⟩, True.intro⟩, True.intro⟩, step103402⟩, True.intro⟩, step103403⟩, step103404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82454 : Forces 17 181 15 [1,3,9,0,0,11,8,0,0,6,14,10,0,0,5,2] [] Required := by
  refine priced 10005 [(233,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(77,p 0x86141ac20d5906a8db25a0e29062288e41872083902),(19,p 0x86141ac20d58f6a8db25a0e29062288e41872083902),(214,p 0x86141ac20d58f6a8db25a0e29062278c41862083102),(310,p 0x10b66b5855321071a48841842082102),(387,p 0x426b5a55121071a2108)] ?_
  decide +kernel

theorem step82455 : Forces 17 181 15 [1,3,9,0,0,11,8,0,0,6,0,10,14,0,5,2] [] Required := by
  refine priced 9999 [(45,p 0x85073483988505a8db2620e2d062a88e41872083902),(180,p 0x85073483988505a8db25a0e29062678e41872083902),(496,p 0x85073483986cd5a8caa520e25062268a41852082902),(135,p 0x85073483986cd5a8caa520e25061e68a41852082902),(135,p 0x85073473986cc5a8baa4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step82456 : Forces 17 181 15 [1,3,9,0,0,11,8,0,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step66248 : Forces 17 181 14 [1,3,9,0,0,11,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step82449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82450⟩, step82451⟩, True.intro⟩, True.intro⟩, step82452⟩, step82453⟩, True.intro⟩, step82454⟩, True.intro⟩, step82455⟩, step82456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45536 : Forces 17 181 13 [1,3,9,0,0,11,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step66248
  decide +kernel

theorem step24524 : Forces 17 181 12 [1,3,9,0,0,11,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step45536
  decide +kernel

theorem step82457 : Forces 17 181 15 [1,3,9,0,0,0,8,11,0,6,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step82458 : Forces 17 181 15 [1,3,9,14,0,0,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step103405 : Forces 17 181 16 [1,3,9,0,14,0,8,11,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step103406 : Forces 17 181 16 [1,3,9,15,14,0,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c96940a49c99062873103186),(769,p 0x216cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step103407 : Forces 17 181 16 [1,3,9,0,14,15,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9998 [(248,p 0x430a0d621416a366250312716930a49489041872083902),(165,p 0x218506b0d9ab5192d2814938949878c41852082902),(331,p 0x218506b0d9ab5192d2814938949868a41852082902),(82,p 0x10c283586cd5a8b94940a49c68a41852082902)] ?_
  decide +kernel

theorem step103408 : Forces 17 181 16 [1,3,9,0,14,0,8,11,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x430a0d61d356a18b48b5a05ace54831478c41852082902),(334,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(333,p 0x10c26b5864c5a85ad244731458841842082102),(333,p 0x10be6b5864c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step103409 : Forces 17 181 16 [1,3,9,0,14,0,8,11,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 10000 [(241,p 0x430a0d6106ac83546cc4a0624e5ca31488e41872083902),(542,p 0x430a0d60d6ac6b5464b4a0524e44831468a41852082902),(181,p 0x85b35ac2a4a503c631458841842082102),(120,p 0x2135ad1494873182108),(603,p 0xe738318c)] ?_
  decide +kernel

theorem step103410 : Forces 17 181 16 [1,3,9,0,14,0,8,11,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x42839a41cc4282d46cd4a0624e5ca31488e41872083902),(333,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(167,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(333,p 0x42839a41cc366ad45ca4a0524e44831458a41852082902)] ?_
  decide +kernel

theorem step130599 : Forces 17 181 17 [1,3,9,0,14,0,8,11,0,6,0,10,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x2141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x2141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x2135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x6b5a64b5a852523c63142108),(2,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step130600 : Forces 17 181 17 [1,3,9,16,14,0,8,11,0,6,0,10,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a8c96940a49c99062873103186),(769,p 0x6cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step156803 : Forces 17 181 18 [1,3,9,0,14,16,8,11,0,6,0,10,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156804 : Forces 17 181 18 [1,3,9,17,14,16,8,11,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 0 4 4 6 30 ?_
  decide +kernel

theorem step156805 : Forces 17 181 18 [1,3,9,0,14,16,8,11,17,6,0,10,0,15,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0d98b50c5a468a41852082902),(2,p 0x6b5a5cb5a82108)] ?_
  decide +kernel

theorem step156806 : Forces 17 181 18 [1,3,9,0,14,16,8,11,0,6,17,10,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step156807 : Forces 17 181 18 [1,3,9,0,14,16,8,11,0,6,0,10,17,15,5,2] [] Required := by
  refine collision 4 8 11 16 49 ?_
  decide +kernel

theorem step130601 : Forces 17 181 17 [1,3,9,0,14,16,8,11,0,6,0,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step156803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156805⟩, True.intro⟩, step156806⟩, True.intro⟩, step156807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130602 : Forces 17 181 17 [1,3,9,0,14,0,8,11,16,6,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step130603 : Forces 17 181 17 [1,3,9,0,14,0,8,11,0,6,16,10,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step130604 : Forces 17 181 17 [1,3,9,0,14,0,8,11,0,6,0,10,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step103411 : Forces 17 181 16 [1,3,9,0,14,0,8,11,0,6,0,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step130599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130600⟩, True.intro⟩, step130601⟩, True.intro⟩, True.intro⟩, step130602⟩, True.intro⟩, step130603⟩, True.intro⟩, step130604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82459 : Forces 17 181 15 [1,3,9,0,14,0,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step103405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103406⟩, True.intro⟩, step103407⟩, True.intro⟩, True.intro⟩, step103408⟩, True.intro⟩, step103409⟩, True.intro⟩, step103410⟩, step103411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103412 : Forces 17 181 16 [1,3,9,0,0,14,8,11,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step103413 : Forces 17 181 16 [1,3,9,15,0,14,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step130605 : Forces 17 181 17 [1,3,9,0,15,14,8,11,0,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step130606 : Forces 17 181 17 [1,3,9,16,15,14,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step130607 : Forces 17 181 17 [1,3,9,0,15,14,8,11,16,6,0,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step130608 : Forces 17 181 17 [1,3,9,0,15,14,8,11,0,6,16,10,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step130609 : Forces 17 181 17 [1,3,9,0,15,14,8,11,0,6,0,10,16,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x2141cd20e621416a366250312716930a49488e41872083902),(555,p 0x10a0e690730d9ab517292814938949868a41852082902),(278,p 0x10738b96b50a4a42108)] ?_
  decide +kernel

theorem step156808 : Forces 17 181 18 [1,3,9,0,15,14,8,11,0,6,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156809 : Forces 17 181 18 [1,3,9,17,15,14,8,11,0,6,0,10,0,16,5,2] [] Required := by
  refine collision 1 4 4 6 29 ?_
  decide +kernel

theorem step156810 : Forces 17 181 18 [1,3,9,0,15,14,8,11,17,6,0,10,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step156811 : Forces 17 181 18 [1,3,9,0,15,14,8,11,0,6,17,10,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156812 : Forces 17 181 18 [1,3,9,0,15,14,8,11,0,6,0,10,17,16,5,2] [] Required := by
  refine collision 5 8 12 14 33 ?_
  decide +kernel

theorem step130610 : Forces 17 181 17 [1,3,9,0,15,14,8,11,0,6,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step156808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156810⟩, True.intro⟩, step156811⟩, True.intro⟩, step156812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103414 : Forces 17 181 16 [1,3,9,0,15,14,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step130605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130607⟩, True.intro⟩, step130608⟩, True.intro⟩, step130609⟩, step130610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103415 : Forces 17 181 16 [1,3,9,0,0,14,8,11,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d22d682268c41852082902),(477,p 0x109ad6992d6a162108)] ?_
  decide +kernel

theorem step103416 : Forces 17 181 16 [1,3,9,0,0,14,8,11,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 9999 [(69,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(417,p 0x430a0d6106ac83546cc4a0624e29262688e41872083902),(278,p 0x42d9ad61525281a48841842082102),(555,p 0x10b66b582929162108),(70,p 0x426b5a2929162108)] ?_
  decide +kernel

theorem step103417 : Forces 17 181 16 [1,3,9,0,0,14,8,11,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42839a41cc366ad464b4a0524e25262268a41852082902),(555,p 0x2141cd20e61b356a2e5a5029272268a41852082902)] ?_
  decide +kernel

theorem step103418 : Forces 17 181 16 [1,3,9,0,0,14,8,11,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step82460 : Forces 17 181 15 [1,3,9,0,0,14,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step103412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103413⟩, step103414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103415⟩, True.intro⟩, step103416⟩, True.intro⟩, step103417⟩, step103418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82461 : Forces 17 181 15 [1,3,9,0,0,0,8,11,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(860,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(215,p 0x2184d6b0c98b50b5a489e58841842082102),(215,p 0x426b5a64c5a879a58841842082102),(108,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step82462 : Forces 17 181 15 [1,3,9,0,0,0,8,11,0,6,14,10,0,0,5,2] [] Required := by
  refine priced 9996 [(254,p 0x86141ac20d5906a8d98940c49cbaa89041872083902),(458,p 0x86141ac1ad58d6a8c96940a49c8a268a41852082902),(153,p 0x10ba6b585494a089a48841842082102),(153,p 0x10b66b5829291e5922106),(51,p 0x426b5a29291e5922106),(152,p 0x109ad68a4a47962108),(128,p 0x109ad6894a46962108)] ?_
  decide +kernel

theorem step82463 : Forces 17 181 15 [1,3,9,0,0,0,8,11,0,6,0,10,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a8c96940a49c9a268a41852082902),(555,p 0x85073483986cd5a8b96940a49c8a268a41852082902),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step82464 : Forces 17 181 15 [1,3,9,0,0,0,8,11,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step66249 : Forces 17 181 14 [1,3,9,0,0,0,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step82457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82458⟩, step82459⟩, step82460⟩, True.intro⟩, True.intro⟩, step82461⟩, True.intro⟩, step82462⟩, True.intro⟩, step82463⟩, step82464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45537 : Forces 17 181 13 [1,3,9,0,0,0,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step66249
  decide +kernel

theorem step24525 : Forces 17 181 12 [1,3,9,0,0,0,8,11,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step45537
  decide +kernel

theorem step24526 : Forces 17 181 12 [1,3,9,0,0,0,8,0,11,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(46,p 0x10c283588505a86ad264c41cbaa88e41872083902),(104,p 0x10c2835884e5a86ad264b41caa678e41872083902),(255,p 0x10c283586cd5a862d25ca41caa278c41852082902),(277,p 0x10c283586cd5a862d25ca41c9a268a41852082902),(139,p 0x10c283586cd5a862d25ca41c99e68a41852082902),(58,p 0x10c27b586cc5a862d254a41c89e68a41852082902),(485,p 0x84d6b4b96b5084207962108)] ?_
  decide +kernel

theorem step24527 : Forces 17 181 12 [1,3,9,0,0,0,8,0,0,6,11,10,0,0,5,2] [] Required := by
  refine priced 10005 [(133,p 0x10c2835841ab20d51b64c41cba688e41872083902),(134,p 0x10c2835841ab1ed51b64c41cba688e41872083902),(133,p 0x10c2835841ab1ed51b64c41caa278c41862083102),(267,p 0x10c2835839ab1ad5195ca41c9a278c41852082902),(266,p 0x426b5a55121071a5922106),(267,p 0x426b5a4c84206962108),(133,p 0x4210)] ?_
  decide +kernel

theorem step24528 : Forces 17 181 12 [1,3,9,0,0,0,8,0,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 10000 [(110,p 0x10a0e6907310a0b51b6cc41cbaa88e41872083902),(73,p 0x10a0e6907310a0b51b64b41caa678e41872083902),(513,p 0x10a0e690730d9ab51954a41c9a268a41852082902),(220,p 0x10a0e690730d9ab51954a41c89e68a41852082902),(73,p 0x10a0e690730d9ab51754941c89e58841842082102)] ?_
  decide +kernel

theorem step24529 : Forces 17 181 12 [1,3,9,0,0,0,8,0,0,6,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step10060 : Forces 17 181 11 [1,3,9,0,0,0,8,0,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24522⟩, step24523⟩, step24524⟩, True.intro⟩, step24525⟩, step24526⟩, True.intro⟩, step24527⟩, True.intro⟩, step24528⟩, step24529⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
