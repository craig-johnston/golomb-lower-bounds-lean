import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28145 : Forces 17 181 12 [1,3,10,0,0,0,9,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step28146 : Forces 17 181 12 [1,3,10,11,0,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step28147 : Forces 17 181 12 [1,3,10,0,11,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x10c283588505a8db2620e54a31488e41872083902),(571,p 0x10c283586cc5a8caa520e44831468a41852082902),(572,p 0xe7385ad64c8420318c)] ?_
  decide +kernel

theorem step51241 : Forces 17 181 13 [1,3,10,0,0,11,9,0,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step51242 : Forces 17 181 13 [1,3,10,12,0,11,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step51243 : Forces 17 181 13 [1,3,10,0,12,11,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10007 [(108,p 0x86141ac4282d46d9310714830a41488e41872083902),(430,p 0x86141ac3a6ad4657290714830841478c41862083102),(215,p 0x86141ac366ad4655290712830841468a41852082902),(645,p 0x216cd6b0c96b51544841c2108),(215,p 0x39ce264210)] ?_
  decide +kernel

theorem step106533 : Forces 17 181 16 [1,3,10,0,0,11,9,12,0,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106534 : Forces 17 181 16 [1,3,10,15,0,11,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step106535 : Forces 17 181 16 [1,3,10,0,15,11,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(268,p 0x430a0d621416a366250312714930a49489041872083902),(89,p 0x218506b0e9ab519312814938a49878c41862083102),(402,p 0x218506b0d9ab5192d2814938949868a41852082902),(45,p 0x218506b0d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step106536 : Forces 17 181 16 [1,3,10,0,0,11,9,12,15,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0e9ab50c5a462d02d672278c41862083102),(2,p 0x10c283586cd5a862d22d682268a41852082902),(1,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step106537 : Forces 17 181 16 [1,3,10,0,0,11,9,12,0,8,15,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step106538 : Forces 17 181 16 [1,3,10,0,0,11,9,12,0,8,0,6,15,0,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step106539 : Forces 17 181 16 [1,3,10,0,0,11,9,12,0,8,0,6,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step86304 : Forces 17 181 15 [1,3,10,0,0,11,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106534⟩, step106535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106536⟩, True.intro⟩, step106537⟩, True.intro⟩, step106538⟩, step106539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70610 : Forces 17 181 14 [1,3,10,0,0,11,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step86304
  decide +kernel

theorem step51244 : Forces 17 181 13 [1,3,10,0,0,11,9,12,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step70610
  decide +kernel

theorem step51245 : Forces 17 181 13 [1,3,10,0,0,11,9,0,12,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step51246 : Forces 17 181 13 [1,3,10,0,0,11,9,0,0,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step51247 : Forces 17 181 13 [1,3,10,0,0,11,9,0,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10002 [(18,p 0x85073483988505a90b66a0e31062a88e41872083902),(806,p 0x850734839874d5a8cae520e25062278c41852082902),(144,p 0x85073483986cd5a8caa520e25061e58841842082102),(107,p 0x41ce325ad455121071a2108)] ?_
  decide +kernel

theorem step51248 : Forces 17 181 13 [1,3,10,0,0,11,9,0,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step28148 : Forces 17 181 12 [1,3,10,0,0,11,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51242⟩, step51243⟩, True.intro⟩, True.intro⟩, step51244⟩, step51245⟩, True.intro⟩, step51246⟩, True.intro⟩, step51247⟩, step51248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51249 : Forces 17 181 13 [1,3,10,0,0,0,9,11,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step51250 : Forces 17 181 13 [1,3,10,12,0,0,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step51251 : Forces 17 181 13 [1,3,10,0,12,0,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(289,p 0x86141ac4282d46cc4a0624e54a31488e41872083902),(25,p 0x86141ac4272d464c4a0624e54a31488e41872083902),(175,p 0x86141ac366ad464b4a0524e4c831468a41852082902),(126,p 0x86141ac366ad464a4a0524e4c831468a41852082902),(175,p 0x86141ac3662d464a4a0524e4c831468a41852082902),(76,p 0x42d9ad619316a2a4a503c631458841842082102),(828,p 0x739c)] ?_
  decide +kernel

theorem step106540 : Forces 17 181 16 [1,3,10,0,0,12,9,11,0,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106541 : Forces 17 181 16 [1,3,10,15,0,12,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step106542 : Forces 17 181 16 [1,3,10,0,15,12,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(268,p 0x430a0d621416a366250312714930a49489041872083902),(89,p 0x218506b0e9ab519312814938a49878c41862083102),(402,p 0x218506b0d9ab5192d2814938949868a41852082902),(45,p 0x218506b0d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step106543 : Forces 17 181 16 [1,3,10,0,0,12,9,11,15,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0e9ab50c5a462d02d672278c41862083102),(2,p 0x10c283586cd5a862d22d682268a41852082902),(1,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step106544 : Forces 17 181 16 [1,3,10,0,0,12,9,11,0,8,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106545 : Forces 17 181 16 [1,3,10,0,0,12,9,11,0,8,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step106546 : Forces 17 181 16 [1,3,10,0,0,12,9,11,0,8,0,6,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step86305 : Forces 17 181 15 [1,3,10,0,0,12,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106541⟩, step106542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106543⟩, True.intro⟩, step106544⟩, True.intro⟩, step106545⟩, step106546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70611 : Forces 17 181 14 [1,3,10,0,0,12,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step86305
  decide +kernel

theorem step51252 : Forces 17 181 13 [1,3,10,0,0,12,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step70611
  decide +kernel

theorem step51253 : Forces 17 181 13 [1,3,10,0,0,0,9,11,12,8,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step51254 : Forces 17 181 13 [1,3,10,0,0,0,9,11,0,8,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step51255 : Forces 17 181 13 [1,3,10,0,0,0,9,11,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 9997 [(317,p 0x850734839874d5a8c96940a49caa278c41852082902),(318,p 0x850734839874d5a8c96940a49c9a278c41852082902),(317,p 0x850734839874d5a8c96940a49c9a268a41852082902),(159,p 0x10738c96b5094a47962108)] ?_
  decide +kernel

theorem step51256 : Forces 17 181 13 [1,3,10,0,0,0,9,11,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step28149 : Forces 17 181 12 [1,3,10,0,0,0,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51250⟩, step51251⟩, step51252⟩, True.intro⟩, True.intro⟩, step51253⟩, True.intro⟩, step51254⟩, True.intro⟩, step51255⟩, step51256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51257 : Forces 17 181 13 [1,3,10,0,0,0,9,0,11,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step51258 : Forces 17 181 13 [1,3,10,12,0,0,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692e520e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51321071e314a)] ?_
  decide +kernel

theorem step51259 : Forces 17 181 13 [1,3,10,0,12,0,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(146,p 0x86141ac4282d4356932620e54a31488e41872083902),(49,p 0x86141ac4282d4356932620e54a31478e41872083902),(146,p 0x86141ac4272d4356932620e54a31478e41872083902),(196,p 0x86141ac366ad431692e520e4c831468a41852082902),(195,p 0x86141ac3662d431692a520e4c831468a41852082902),(97,p 0x8613dac3662d431692a520e44731468a41852082902),(878,p 0x739c)] ?_
  decide +kernel

theorem step106547 : Forces 17 181 16 [1,3,10,0,0,12,9,0,11,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step106548 : Forces 17 181 16 [1,3,10,15,0,12,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step106549 : Forces 17 181 16 [1,3,10,0,15,12,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 303 [(8,p 0x430a0d621416a1ab499310716830a41488e41872083902),(1,p 0x430a0d621416a1ab499310714830a41478e41872083902),(4,p 0x430a0d61b356a18b497290714830841478c41862083102),(11,p 0x430a0d61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step106550 : Forces 17 181 16 [1,3,10,0,0,12,9,15,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0e9ab50c5a462d02d672278c41862083102),(2,p 0x10c283586cd5a862d22d682268a41852082902),(1,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step106551 : Forces 17 181 16 [1,3,10,0,0,12,9,0,11,8,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106552 : Forces 17 181 16 [1,3,10,0,0,12,9,0,11,8,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step134128 : Forces 17 181 17 [1,3,10,0,0,12,9,0,11,8,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e29062678c41862083102),(4,p 0x2141ac426ad431692e5a0e29062278c41862083102),(12,p 0x2141ac3a6ad431692e520e25062278c41852082902),(8,p 0x2135ac3262d42d692a4a0e21061e58841842082102),(4,p 0xd6b4c96b51121071a2108),(2,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step134129 : Forces 17 181 17 [1,3,10,16,0,12,9,0,11,8,0,6,0,15,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d61b356a18b495290712830f1ca40c51852882942),(1429,p 0x1b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step159026 : Forces 17 181 18 [1,3,10,0,16,12,9,0,11,8,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step159027 : Forces 17 181 18 [1,3,10,17,16,12,9,0,11,8,0,6,0,15,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab50c5a4b948389418420a),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step159028 : Forces 17 181 18 [1,3,10,0,16,12,9,17,11,8,0,6,0,15,5,2] [] Required := by
  refine collision 4 6 7 9 28 ?_
  decide +kernel

theorem step159029 : Forces 17 181 18 [1,3,10,0,16,12,9,0,11,8,17,6,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step159030 : Forces 17 181 18 [1,3,10,0,16,12,9,0,11,8,0,6,17,15,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step134130 : Forces 17 181 17 [1,3,10,0,16,12,9,0,11,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step159026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159028⟩, True.intro⟩, True.intro⟩, step159029⟩, True.intro⟩, step159030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134131 : Forces 17 181 17 [1,3,10,0,0,12,9,16,11,8,0,6,0,15,5,2] [] Required := by
  refine priced 10001 [(286,p 0x42835874d5a862d231682278c41862083102),(571,p 0x4283586cd5a862d22d682268a41852082902),(572,p 0x366b5864b5a86922106)] ?_
  decide +kernel

theorem step134132 : Forces 17 181 17 [1,3,10,0,0,12,9,0,11,8,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step134133 : Forces 17 181 17 [1,3,10,0,0,12,9,0,11,8,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106553 : Forces 17 181 16 [1,3,10,0,0,12,9,0,11,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step134128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134129⟩, step134130⟩, True.intro⟩, True.intro⟩, step134131⟩, True.intro⟩, True.intro⟩, step134132⟩, True.intro⟩, step134133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86306 : Forces 17 181 15 [1,3,10,0,0,12,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106548⟩, step106549⟩, True.intro⟩, True.intro⟩, step106550⟩, True.intro⟩, True.intro⟩, step106551⟩, True.intro⟩, step106552⟩, step106553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70612 : Forces 17 181 14 [1,3,10,0,0,12,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step86306
  decide +kernel

theorem step51260 : Forces 17 181 13 [1,3,10,0,0,12,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step70612
  decide +kernel

theorem step51261 : Forces 17 181 13 [1,3,10,0,0,0,9,12,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x86141ac426ad4316918b40b59caa678c41862083102),(244,p 0x86141ac3a6ad4316918b40b59caa268a41852082902),(182,p 0x218506b0d98b50c5a4aa268a41852082902),(243,p 0x218506b0d98b50c5a49a258a41852082902),(365,p 0x10ba6b5864c5a889e58841842082102),(30,p 0x426b5a64b5a879a2108),(152,p 0x294a)] ?_
  decide +kernel

theorem step51262 : Forces 17 181 13 [1,3,10,0,0,0,9,0,11,8,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x86141ac20d5906a86b5264c41cba688e41872083902),(351,p 0x430a0d60d6ac6b545ca41c99e78a41852082902),(526,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step51263 : Forces 17 181 13 [1,3,10,0,0,0,9,0,11,8,0,6,12,0,5,2] [] Required := by
  refine priced 9998 [(34,p 0x850734839884d5a86ad264b41caaa78c41852082902),(102,p 0x850734839874d5a86ad25ca41c9a278c41852082902),(701,p 0x850734839874d5a862d25ca41c9a278c41852082902),(57,p 0x850734839874d5a862d25ca41c9a258841842082102),(45,p 0x850734839874d5a862d25ca41c99e58841842082102),(56,p 0x85073483986cc5a85ad254a41c99e58841842082102),(34,p 0x739c21081a294a)] ?_
  decide +kernel

theorem step51264 : Forces 17 181 13 [1,3,10,0,0,0,9,0,11,8,0,6,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step28150 : Forces 17 181 12 [1,3,10,0,0,0,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51258⟩, step51259⟩, step51260⟩, True.intro⟩, step51261⟩, True.intro⟩, True.intro⟩, step51262⟩, True.intro⟩, step51263⟩, step51264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28151 : Forces 17 181 12 [1,3,10,0,0,0,9,0,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 9999 [(340,p 0x10c2835841ab20d51b64c41cba688e41872083902),(171,p 0x10c2835839ab1ad5195ca41c9a278c41852082902),(170,p 0x10c2835835ab1ad5195ca41c99e68a41852082902),(85,p 0x42d9ad6174c841c79648841842082102),(468,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step28152 : Forces 17 181 12 [1,3,10,0,0,0,9,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10002 [(35,p 0x10a0e690730e9ab51b5ca41c9a278c41852082902),(810,p 0x10a0e690730e9ab5195ca41c9a278c41852082902),(35,p 0x10a0e690730e9ab5195ca41c9a258841842082102),(35,p 0x10a0e690730d98b51754a41c9a258841842082102),(36,p 0x10a0e690730d98b51754a41c99e58841842082102),(176,p 0x10738c96b51544841c7962108),(35,p 0x39ce16b59321081a294a),(176,p 0x5ad64c8420318c),(35,p 0x4c8420318c)] ?_
  decide +kernel

theorem step28153 : Forces 17 181 12 [1,3,10,0,0,0,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step11294 : Forces 17 181 11 [1,3,10,0,0,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28146⟩, step28147⟩, step28148⟩, True.intro⟩, step28149⟩, step28150⟩, True.intro⟩, step28151⟩, True.intro⟩, step28152⟩, step28153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28154 : Forces 17 181 12 [1,3,0,10,0,0,9,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa6394834618830c2),(4,p 0x218506b109ab5195cb41caa2394834618830c2),(12,p 0x218506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x2184d6b0c98b51754941c89e294824418820c2),(4,p 0x2135ad325ad455121071e314a1c318818c2),(2,p 0x2135ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step28155 : Forces 17 181 12 [1,3,11,10,0,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step28156 : Forces 17 181 12 [1,3,0,10,11,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(6,p 0x10c2835884d5a8cb25a0e54a314498844818840c2),(90,p 0x10c2835884d5a8cb25a0e549314398834618830c2),(5,p 0x10c2835874d5a8cb25a0e549314398834618830c2),(750,p 0x10c2835874d5a8cae520e4c8314398834518828c2),(5,p 0x10c283586cc5a8cae520e4c8314398834518828c2),(74,p 0x10ba6b5864c5a8cae520e44731431882c518828c2),(180,p 0x2135ad325ad455121071e318a1c318818c2)] ?_
  decide +kernel

theorem step28157 : Forces 17 181 12 [1,3,0,10,0,11,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(204,p 0x10c283588505a8db2620e2d062641483c718838c2),(203,p 0x10c2835874d5a8cae520e29062239482c518828c2),(37,p 0x10c283586cd5a8cae520e29062239482c518828c2),(37,p 0x10c283586cd5a8caa520e25062239482c518828c2),(297,p 0x10c283586cc5a8caa520e25061e39482c518828c2),(296,p 0x10ba6b5864c5a8aa6420e21061a294824418820c2)] ?_
  decide +kernel

theorem step28158 : Forces 17 181 12 [1,3,0,10,0,0,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(42,p 0x10c2835884e5a8c98940c49caa241483c618830c2),(126,p 0x10c2835884e5a8c98940b49caa241483c618830c2),(42,p 0x10c2835884e5a8c98940b49caa2414834618830c2),(378,p 0x10c2835874d5a8c96940a49c9a239482c518828c2),(210,p 0x10c283586cc5a8c96940a49c9a239482c518828c2),(336,p 0x10ba6b5864c5a8a92940949c89a294824418820c2),(253,p 0xe738318c)] ?_
  decide +kernel

theorem step28159 : Forces 17 181 12 [1,3,0,10,0,0,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(39,p 0x10c283588505a882d264c41cba641483c718838c2),(51,p 0x10c2835884f5a86ad264c41cba641483c718838c2),(40,p 0x10c2835884f5a86ad264c41cba2394834618830c2),(841,p 0x10c283586cc5a862d25ca41c99e39482c518828c2),(94,p 0x10b66b5864c5a85ad24c841c79a294824418820c2),(6,p 0x84d6b4c98b51321071e294a24418820c2),(154,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step28160 : Forces 17 181 12 [1,3,0,10,0,0,9,0,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 10001 [(237,p 0x10c2835841ab20d51b64c41cba641483c718838c2),(30,p 0x10c2835841ab20d51b64c41caa2394834518828c2),(445,p 0x10c2835839ab1ad5195ca41c9a2394834518828c2),(30,p 0x10c2835839ab1ad5195ca41c99e39482c518828c2),(237,p 0x426b5a55321071e294a24418820c2),(60,p 0x39ce264210)] ?_
  decide +kernel

theorem step28161 : Forces 17 181 12 [1,3,0,10,0,0,9,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10001 [(877,p 0x10a0e690730e9ab5195ca41c9a2394834518828c2),(16,p 0x10a0e690730e9ab5195ca41c99a294824418820c2),(95,p 0x10a0e690730d9ab5195ca41c99a294824418820c2),(16,p 0x42839a41cc366ad4553210722294a24418820c2),(24,p 0x10738d98b5154c841c418c24418820c2)] ?_
  decide +kernel

theorem step51265 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step51266 : Forces 17 181 13 [1,3,12,10,0,0,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step51267 : Forces 17 181 13 [1,3,0,10,12,0,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(115,p 0x42835884e5a8cb2620e54931441883c718838c2),(72,p 0x42835874d5a8cb25a0e4c8314398834518828c2),(632,p 0x42835874d5a8cae520e4c8314398834518828c2),(72,p 0x4283586cc5a8cae520e4c8314398834518828c2),(86,p 0xc98b5154c841c398c24418820c2)] ?_
  decide +kernel

theorem step70613 : Forces 17 181 14 [1,3,0,10,0,12,9,0,0,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70614 : Forces 17 181 14 [1,3,13,10,0,12,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step70615 : Forces 17 181 14 [1,3,0,10,13,12,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step86307 : Forces 17 181 15 [1,3,0,10,0,12,9,13,0,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86308 : Forces 17 181 15 [1,3,14,10,0,12,9,13,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86309 : Forces 17 181 15 [1,3,0,10,14,12,9,13,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86310 : Forces 17 181 15 [1,3,0,10,0,12,9,13,14,8,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step86311 : Forces 17 181 15 [1,3,0,10,0,12,9,13,0,8,14,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step86312 : Forces 17 181 15 [1,3,0,10,0,12,9,13,0,8,0,6,14,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step70616 : Forces 17 181 14 [1,3,0,10,0,12,9,13,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86308⟩, True.intro⟩, step86309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86310⟩, True.intro⟩, step86311⟩, True.intro⟩, step86312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70617 : Forces 17 181 14 [1,3,0,10,0,12,9,0,13,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step70618 : Forces 17 181 14 [1,3,0,10,0,12,9,0,0,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step70619 : Forces 17 181 14 [1,3,0,10,0,12,9,0,0,8,0,6,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51268 : Forces 17 181 13 [1,3,0,10,0,12,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70614⟩, True.intro⟩, step70615⟩, True.intro⟩, True.intro⟩, step70616⟩, step70617⟩, True.intro⟩, step70618⟩, True.intro⟩, step70619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51269 : Forces 17 181 13 [1,3,0,10,0,0,9,12,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10007 [(78,p 0x4283588505a8d98940c49cba641483c718838c2),(232,p 0x42835874d5a8c96940a49c9a239482c518828c2),(543,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(77,p 0x1d35ac3262d45494a089a294824418820c2),(155,p 0x1b35ac3262d45494a089a294824418820c2),(78,p 0x1b35ac3262d45494a0896294824418820c2)] ?_
  decide +kernel

theorem step51270 : Forces 17 181 13 [1,3,0,10,0,0,9,0,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(145,p 0x4283588505a86ad264c41cba641483c718838c2),(725,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(144,p 0x4273586cc5a862d254a41c89e31482c418820c2),(290,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step51271 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step51272 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step28162 : Forces 17 181 12 [1,3,0,10,0,0,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step51265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51266⟩, True.intro⟩, step51267⟩, step51268⟩, True.intro⟩, step51269⟩, step51270⟩, True.intro⟩, step51271⟩, True.intro⟩, step51272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11295 : Forces 17 181 11 [1,3,0,10,0,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28155⟩, True.intro⟩, step28156⟩, step28157⟩, True.intro⟩, step28158⟩, step28159⟩, True.intro⟩, step28160⟩, True.intro⟩, step28161⟩, step28162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11296 : Forces 17 181 11 [1,3,0,0,10,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x218506b10a0b51b64c41ca9462913c718838c2),(143,p 0x218506b0d98b5195ca41c990628d2c518828c2),(358,p 0x218506b0d98b51954a41c890628d2c518828c2),(215,p 0x107385ad64c8420318c1c318818c2)] ?_
  decide +kernel

end Pure17L181
