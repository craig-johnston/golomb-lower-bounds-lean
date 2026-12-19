import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82001 : Forces 17 181 15 [1,3,8,0,0,13,9,0,0,6,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step82002 : Forces 17 181 15 [1,3,8,14,0,13,9,0,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step102501 : Forces 17 181 16 [1,3,8,0,14,13,9,0,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step102502 : Forces 17 181 16 [1,3,8,15,14,13,9,0,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step129507 : Forces 17 181 17 [1,3,8,0,14,13,9,15,0,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129508 : Forces 17 181 17 [1,3,8,16,14,13,9,15,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step129509 : Forces 17 181 17 [1,3,8,0,14,13,9,15,16,6,0,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step129510 : Forces 17 181 17 [1,3,8,0,14,13,9,15,0,6,16,10,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129511 : Forces 17 181 17 [1,3,8,0,14,13,9,15,0,6,0,10,16,0,5,2] [] Required := by
  refine priced 10003 [(141,p 0x2141cd20e621416a366250312714930a49488e41872083902),(282,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(563,p 0x85073483986cd5a8c94940a49c68a41852082902),(282,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step156140 : Forces 17 181 18 [1,3,8,0,14,13,9,15,0,6,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156141 : Forces 17 181 18 [1,3,8,17,14,13,9,15,0,6,0,10,0,16,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step156142 : Forces 17 181 18 [1,3,8,0,14,13,9,15,17,6,0,10,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step156143 : Forces 17 181 18 [1,3,8,0,14,13,9,15,0,6,17,10,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156144 : Forces 17 181 18 [1,3,8,0,14,13,9,15,0,6,0,10,17,16,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step129512 : Forces 17 181 17 [1,3,8,0,14,13,9,15,0,6,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step156140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156142⟩, True.intro⟩, step156143⟩, True.intro⟩, step156144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102503 : Forces 17 181 16 [1,3,8,0,14,13,9,15,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129509⟩, True.intro⟩, step129510⟩, True.intro⟩, step129511⟩, step129512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129513 : Forces 17 181 17 [1,3,8,0,14,13,9,0,15,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129514 : Forces 17 181 17 [1,3,8,16,14,13,9,0,15,6,0,10,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step129515 : Forces 17 181 17 [1,3,8,0,14,13,9,16,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129516 : Forces 17 181 17 [1,3,8,0,14,13,9,0,15,6,16,10,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129517 : Forces 17 181 17 [1,3,8,0,14,13,9,0,15,6,0,10,16,0,5,2] [] Required := by
  refine priced 9998 [(87,p 0x2141cd20e621416a1ab499310714830a41478e41872083902),(609,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(347,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902),(87,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129518 : Forces 17 181 17 [1,3,8,0,14,13,9,0,15,6,0,10,0,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step102504 : Forces 17 181 16 [1,3,8,0,14,13,9,0,15,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129515⟩, True.intro⟩, True.intro⟩, step129516⟩, True.intro⟩, step129517⟩, step129518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102505 : Forces 17 181 16 [1,3,8,0,14,13,9,0,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x430a0d6106ac83546d9310716830a41488e41872083902),(253,p 0x430a0d6106ac83546d92d0714830941478e41872083902),(126,p 0x430a0d60e6ac6b54657290710830841478c41862083102),(538,p 0x109ad69544841c2108)] ?_
  decide +kernel

theorem step102506 : Forces 17 181 16 [1,3,8,0,14,13,9,0,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x42839a41cc4282d46d92d0714830a41478e41872083902),(2,p 0x42839a41cc366ad4655290712830841468a41852082902)] ?_
  decide +kernel

theorem step102507 : Forces 17 181 16 [1,3,8,0,14,13,9,0,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step82003 : Forces 17 181 15 [1,3,8,0,14,13,9,0,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102503⟩, step102504⟩, True.intro⟩, step102505⟩, True.intro⟩, step102506⟩, step102507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102508 : Forces 17 181 16 [1,3,8,0,0,13,9,14,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102509 : Forces 17 181 16 [1,3,8,15,0,13,9,14,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step129519 : Forces 17 181 17 [1,3,8,0,15,13,9,14,0,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129520 : Forces 17 181 17 [1,3,8,16,15,13,9,14,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step129521 : Forces 17 181 17 [1,3,8,0,15,13,9,14,16,6,0,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step129522 : Forces 17 181 17 [1,3,8,0,15,13,9,14,0,6,16,10,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129523 : Forces 17 181 17 [1,3,8,0,15,13,9,14,0,6,0,10,16,0,5,2] [] Required := by
  refine priced 10003 [(141,p 0x2141cd20e621416a366250312714930a49488e41872083902),(282,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(563,p 0x85073483986cd5a8c94940a49c68a41852082902),(282,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step129524 : Forces 17 181 17 [1,3,8,0,15,13,9,14,0,6,0,10,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102510 : Forces 17 181 16 [1,3,8,0,15,13,9,14,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129521⟩, True.intro⟩, step129522⟩, True.intro⟩, step129523⟩, step129524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102511 : Forces 17 181 16 [1,3,8,0,0,13,9,14,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x10c283586cd5a862d22d682268a41852082902),(715,p 0x85f35ac3262d42d691e58841842082102)] ?_
  decide +kernel

theorem step102512 : Forces 17 181 16 [1,3,8,0,0,13,9,14,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0x430a0d6106ac83546cc4a0624e2d262688e41872083902),(232,p 0x430a0d6106ac83546cc4a0624e2d262678e41872083902),(233,p 0x42e9ad61525281a48841842082102),(697,p 0x42d9ad60a4a46922106)] ?_
  decide +kernel

theorem step102513 : Forces 17 181 16 [1,3,8,0,0,13,9,14,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42839a41cc366ad464b4a0524e25262268a41852082902),(555,p 0x2141cd20e61b356a32525029272268a41852082902)] ?_
  decide +kernel

theorem step102514 : Forces 17 181 16 [1,3,8,0,0,13,9,14,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step82004 : Forces 17 181 15 [1,3,8,0,0,13,9,14,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102509⟩, step102510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102511⟩, True.intro⟩, step102512⟩, True.intro⟩, step102513⟩, step102514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102515 : Forces 17 181 16 [1,3,8,0,0,13,9,0,14,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step102516 : Forces 17 181 16 [1,3,8,15,0,13,9,0,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step129525 : Forces 17 181 17 [1,3,8,0,15,13,9,0,14,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129526 : Forces 17 181 17 [1,3,8,16,15,13,9,0,14,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step129527 : Forces 17 181 17 [1,3,8,0,15,13,9,16,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129528 : Forces 17 181 17 [1,3,8,0,15,13,9,0,14,6,16,10,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129529 : Forces 17 181 17 [1,3,8,0,15,13,9,0,14,6,0,10,16,0,5,2] [] Required := by
  refine priced 9998 [(87,p 0x2141cd20e621416a1ab499310714830a41478e41872083902),(609,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(347,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902),(87,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step156145 : Forces 17 181 18 [1,3,8,0,15,13,9,0,14,6,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step156146 : Forces 17 181 18 [1,3,8,17,15,13,9,0,14,6,0,10,0,16,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step156147 : Forces 17 181 18 [1,3,8,0,15,13,9,17,14,6,0,10,0,16,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step156148 : Forces 17 181 18 [1,3,8,0,15,13,9,0,14,6,17,10,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156149 : Forces 17 181 18 [1,3,8,0,15,13,9,0,14,6,0,10,17,16,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a18b495290712830841468a41852082902),(1,p 0xb96b5084202108)] ?_
  decide +kernel

theorem step129530 : Forces 17 181 17 [1,3,8,0,15,13,9,0,14,6,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step156145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156147⟩, True.intro⟩, True.intro⟩, step156148⟩, True.intro⟩, step156149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102517 : Forces 17 181 16 [1,3,8,0,15,13,9,0,14,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129527⟩, True.intro⟩, True.intro⟩, step129528⟩, True.intro⟩, step129529⟩, step129530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102518 : Forces 17 181 16 [1,3,8,0,0,13,9,15,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x10c283586cd5a862d22d682268a41852082902),(715,p 0x85f35ac3262d42d691e58841842082102)] ?_
  decide +kernel

theorem step102519 : Forces 17 181 16 [1,3,8,0,0,13,9,0,14,6,15,10,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(247,p 0x42d9ad61321071a48841842082102),(617,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step102520 : Forces 17 181 16 [1,3,8,0,0,13,9,0,14,6,0,10,15,0,5,2] [] Required := by
  refine priced 10002 [(64,p 0x42839a41cc4282d4356936620e2d062a78e41872083902),(609,p 0x42839a41cc366ad431692e520e25062268a41852082902),(385,p 0x42839a41cc366ad431692a520e21061e68a41852082902),(32,p 0x10738c96b51121071a2108)] ?_
  decide +kernel

theorem step102521 : Forces 17 181 16 [1,3,8,0,0,13,9,0,14,6,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step82005 : Forces 17 181 15 [1,3,8,0,0,13,9,0,14,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102516⟩, step102517⟩, True.intro⟩, True.intro⟩, step102518⟩, True.intro⟩, True.intro⟩, step102519⟩, True.intro⟩, step102520⟩, step102521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82006 : Forces 17 181 15 [1,3,8,0,0,13,9,0,0,6,14,10,0,0,5,2] [] Required := by
  refine priced 10005 [(233,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(77,p 0x86141ac20d5906a8db25a0e29062288e41872083902),(19,p 0x86141ac20d58f6a8db25a0e29062288e41872083902),(214,p 0x86141ac20d58f6a8db25a0e29062278c41862083102),(310,p 0x10b66b5855321071a48841842082102),(387,p 0x426b5a55121071a2108)] ?_
  decide +kernel

theorem step82007 : Forces 17 181 15 [1,3,8,0,0,13,9,0,0,6,0,10,14,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0x85073483988505a8db25a0e29062278e41872083902),(536,p 0x85073483986cd5a8cae520e25062268a41852082902),(357,p 0x85073483986cd5a8caa520e21061e68a41852082902),(59,p 0x41ce325ad455121071a2108)] ?_
  decide +kernel

theorem step102522 : Forces 17 181 16 [1,3,8,0,0,13,9,0,0,6,0,10,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e29062678c41862083102),(4,p 0x42835884d5a8cae5a0e29062278c41862083102),(12,p 0x42835874d5a8cae520e25062278c41852082902),(8,p 0x426b5864c5a8baa4a0e21061e58841842082102),(4,p 0x35ad325ad455121071a2108),(2,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step102523 : Forces 17 181 16 [1,3,8,15,0,13,9,0,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad465729071283111ca40c51852882942),(769,p 0x6cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step129531 : Forces 17 181 17 [1,3,8,0,15,13,9,0,0,6,0,10,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step129532 : Forces 17 181 17 [1,3,8,16,15,13,9,0,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step156150 : Forces 17 181 18 [1,3,8,0,15,13,9,16,0,6,0,10,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156151 : Forces 17 181 18 [1,3,8,17,15,13,9,16,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156152 : Forces 17 181 18 [1,3,8,0,15,13,9,16,17,6,0,10,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0d98b50c5a468a41852082902),(2,p 0x6b5a5cb5a82108)] ?_
  decide +kernel

theorem step156153 : Forces 17 181 18 [1,3,8,0,15,13,9,16,0,6,17,10,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step156154 : Forces 17 181 18 [1,3,8,0,15,13,9,16,0,6,0,10,17,14,5,2] [] Required := by
  refine collision 5 8 12 16 38 ?_
  decide +kernel

theorem step129533 : Forces 17 181 17 [1,3,8,0,15,13,9,16,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step156150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156152⟩, True.intro⟩, step156153⟩, True.intro⟩, step156154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129534 : Forces 17 181 17 [1,3,8,0,15,13,9,0,16,6,0,10,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step129535 : Forces 17 181 17 [1,3,8,0,15,13,9,0,0,6,16,10,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129536 : Forces 17 181 17 [1,3,8,0,15,13,9,0,0,6,0,10,16,14,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step102524 : Forces 17 181 16 [1,3,8,0,15,13,9,0,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step129531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129533⟩, step129534⟩, True.intro⟩, step129535⟩, True.intro⟩, step129536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129537 : Forces 17 181 17 [1,3,8,0,0,13,9,15,0,6,0,10,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step129538 : Forces 17 181 17 [1,3,8,16,0,13,9,15,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step156155 : Forces 17 181 18 [1,3,8,0,16,13,9,15,0,6,0,10,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156156 : Forces 17 181 18 [1,3,8,17,16,13,9,15,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step156157 : Forces 17 181 18 [1,3,8,0,16,13,9,15,17,6,0,10,0,14,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step156158 : Forces 17 181 18 [1,3,8,0,16,13,9,15,0,6,17,10,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step156159 : Forces 17 181 18 [1,3,8,0,16,13,9,15,0,6,0,10,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step129539 : Forces 17 181 17 [1,3,8,0,16,13,9,15,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step156155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156157⟩, True.intro⟩, step156158⟩, True.intro⟩, step156159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129540 : Forces 17 181 17 [1,3,8,0,0,13,9,15,16,6,0,10,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step129541 : Forces 17 181 17 [1,3,8,0,0,13,9,15,0,6,16,10,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step129542 : Forces 17 181 17 [1,3,8,0,0,13,9,15,0,6,0,10,16,14,5,2] [] Required := by
  refine collision 5 8 12 16 37 ?_
  decide +kernel

theorem step102525 : Forces 17 181 16 [1,3,8,0,0,13,9,15,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step129537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129538⟩, step129539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129540⟩, True.intro⟩, step129541⟩, True.intro⟩, step129542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102526 : Forces 17 181 16 [1,3,8,0,0,13,9,0,15,6,0,10,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step102527 : Forces 17 181 16 [1,3,8,0,0,13,9,0,0,6,15,10,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step102528 : Forces 17 181 16 [1,3,8,0,0,13,9,0,0,6,0,10,15,14,5,2] [] Required := by
  refine priced 10002 [(588,p 0x6cd5a8caa4a0e21061e68a41852082902),(883,p 0x64c5a8baa4a0e21061e58841842082102),(294,p 0x325ad455121071a2108)] ?_
  decide +kernel

theorem step82008 : Forces 17 181 15 [1,3,8,0,0,13,9,0,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step102522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102523⟩, step102524⟩, True.intro⟩, True.intro⟩, step102525⟩, step102526⟩, True.intro⟩, step102527⟩, True.intro⟩, step102528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65617 : Forces 17 181 14 [1,3,8,0,0,13,9,0,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step82001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82002⟩, step82003⟩, True.intro⟩, True.intro⟩, step82004⟩, step82005⟩, True.intro⟩, step82006⟩, True.intro⟩, step82007⟩, step82008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82009 : Forces 17 181 15 [1,3,8,0,0,0,9,13,0,6,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step82010 : Forces 17 181 15 [1,3,8,14,0,0,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step102529 : Forces 17 181 16 [1,3,8,0,14,0,9,13,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step102530 : Forces 17 181 16 [1,3,8,15,14,0,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c96940a49c99062873103186),(769,p 0x216cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step129543 : Forces 17 181 17 [1,3,8,0,14,15,9,13,0,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129544 : Forces 17 181 17 [1,3,8,16,14,15,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129545 : Forces 17 181 17 [1,3,8,0,14,15,9,13,16,6,0,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step129546 : Forces 17 181 17 [1,3,8,0,14,15,9,13,0,6,16,10,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step129547 : Forces 17 181 17 [1,3,8,0,14,15,9,13,0,6,0,10,16,0,5,2] [] Required := by
  refine priced 10003 [(141,p 0x2141cd20e621416a366250312714930a49488e41872083902),(282,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(563,p 0x85073483986cd5a8c94940a49c68a41852082902),(282,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step156160 : Forces 17 181 18 [1,3,8,0,14,15,9,13,0,6,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156161 : Forces 17 181 18 [1,3,8,17,14,15,9,13,0,6,0,10,0,16,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step156162 : Forces 17 181 18 [1,3,8,0,14,15,9,13,17,6,0,10,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step156163 : Forces 17 181 18 [1,3,8,0,14,15,9,13,0,6,17,10,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156164 : Forces 17 181 18 [1,3,8,0,14,15,9,13,0,6,0,10,17,16,5,2] [] Required := by
  refine collision 4 7 12 15 38 ?_
  decide +kernel

theorem step129548 : Forces 17 181 17 [1,3,8,0,14,15,9,13,0,6,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step156160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156162⟩, True.intro⟩, step156163⟩, True.intro⟩, step156164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102531 : Forces 17 181 16 [1,3,8,0,14,15,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129545⟩, True.intro⟩, step129546⟩, True.intro⟩, step129547⟩, step129548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102532 : Forces 17 181 16 [1,3,8,0,14,0,9,13,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102533 : Forces 17 181 16 [1,3,8,0,14,0,9,13,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 10000 [(241,p 0x430a0d6106ac83546cc4a0624e5ca31488e41872083902),(542,p 0x430a0d60d6ac6b5464b4a0524e44831468a41852082902),(181,p 0x85b35ac2a4a503c631458841842082102),(120,p 0x2135ad1494873182108),(603,p 0xe738318c)] ?_
  decide +kernel

theorem step102534 : Forces 17 181 16 [1,3,8,0,14,0,9,13,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 10001 [(206,p 0x42839a41cc4282d46cc4a05a4e54a31488e41872083902),(413,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(309,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(412,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step102535 : Forces 17 181 16 [1,3,8,0,14,0,9,13,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step82011 : Forces 17 181 15 [1,3,8,0,14,0,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102530⟩, True.intro⟩, step102531⟩, True.intro⟩, True.intro⟩, step102532⟩, True.intro⟩, step102533⟩, True.intro⟩, step102534⟩, step102535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102536 : Forces 17 181 16 [1,3,8,0,0,14,9,13,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102537 : Forces 17 181 16 [1,3,8,15,0,14,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step129549 : Forces 17 181 17 [1,3,8,0,15,14,9,13,0,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129550 : Forces 17 181 17 [1,3,8,16,15,14,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab519312816938a4984a4a),(4,p 0x10c2835884d5a8c96940b49c524c),(12,p 0x10c2835874d5a8c96940a49c4a4c),(8,p 0x86135ac3262d45ca4a04a4e),(4,p 0x426b5a64b5a85252),(2,p 0x109ad68b5ac4a52)] ?_
  decide +kernel

theorem step129551 : Forces 17 181 17 [1,3,8,0,15,14,9,13,16,6,0,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step129552 : Forces 17 181 17 [1,3,8,0,15,14,9,13,0,6,16,10,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step129553 : Forces 17 181 17 [1,3,8,0,15,14,9,13,0,6,0,10,16,0,5,2] [] Required := by
  refine priced 10003 [(141,p 0x2141cd20e621416a366250312714930a49488e41872083902),(282,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(563,p 0x85073483986cd5a8c94940a49c68a41852082902),(282,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step129554 : Forces 17 181 17 [1,3,8,0,15,14,9,13,0,6,0,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102538 : Forces 17 181 16 [1,3,8,0,15,14,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129551⟩, True.intro⟩, step129552⟩, True.intro⟩, step129553⟩, step129554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102539 : Forces 17 181 16 [1,3,8,0,0,14,9,13,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x10c283586cd5a862d22d682268a41852082902),(715,p 0x85f35ac3262d42d691e58841842082102)] ?_
  decide +kernel

theorem step102540 : Forces 17 181 16 [1,3,8,0,0,14,9,13,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 9999 [(69,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(417,p 0x430a0d6106ac83546cc4a0624e29262688e41872083902),(278,p 0x42d9ad61525281a48841842082102),(555,p 0x10b66b582929162108),(70,p 0x426b5a2929162108)] ?_
  decide +kernel

theorem step102541 : Forces 17 181 16 [1,3,8,0,0,14,9,13,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42839a41cc366ad464b4a0524e25262268a41852082902),(555,p 0x2141cd20e61b356a32525029272268a41852082902)] ?_
  decide +kernel

theorem step102542 : Forces 17 181 16 [1,3,8,0,0,14,9,13,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step82012 : Forces 17 181 15 [1,3,8,0,0,14,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102537⟩, step102538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102539⟩, True.intro⟩, step102540⟩, True.intro⟩, step102541⟩, step102542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82013 : Forces 17 181 15 [1,3,8,0,0,0,9,13,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(860,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(215,p 0x2184d6b0c98b50b5a489e58841842082102),(215,p 0x426b5a64c5a879a58841842082102),(108,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step82014 : Forces 17 181 15 [1,3,8,0,0,0,9,13,0,6,14,10,0,0,5,2] [] Required := by
  refine priced 99 [(3,p 0x86141ac20d5906a8d98940c49caa688e41872083902),(3,p 0x86141ac1ad58d6a8c96940a49c9a268a41852082902),(1,p 0x86141ac1ad58d6a8c96940a49c8a268a41852082902),(2,p 0x42d9ad60a4a479a48841842082102),(4,p 0x109ad68a4a47962108)] ?_
  decide +kernel

theorem step82015 : Forces 17 181 15 [1,3,8,0,0,0,9,13,0,6,0,10,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a8c96940a49c9a268a41852082902),(555,p 0x85073483986cd5a8b96940a49c8a268a41852082902),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step82016 : Forces 17 181 15 [1,3,8,0,0,0,9,13,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 9999 [(333,p 0x4283586cd5a8c96940a49c9a268a41852082902),(500,p 0x4283586cc5a8b94940a49c8a268a41852082902),(167,p 0x1d35ac3262d45494a079a58841842082102),(1000,p 0xd6b4b96b50a4a47962108),(667,p 0xd6b4b96b5094a47962108)] ?_
  decide +kernel

theorem step65618 : Forces 17 181 14 [1,3,8,0,0,0,9,13,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step82009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82010⟩, step82011⟩, step82012⟩, True.intro⟩, True.intro⟩, step82013⟩, True.intro⟩, step82014⟩, True.intro⟩, step82015⟩, step82016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82017 : Forces 17 181 15 [1,3,8,0,0,0,9,0,13,6,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step82018 : Forces 17 181 15 [1,3,8,14,0,0,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692e520e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51321071e314a)] ?_
  decide +kernel

theorem step102543 : Forces 17 181 16 [1,3,8,0,14,0,9,0,13,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step102544 : Forces 17 181 16 [1,3,8,15,14,0,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d25ca41c99062873103186),(769,p 0x216cd6b0c96b51321071e318a)] ?_
  decide +kernel

theorem step129555 : Forces 17 181 17 [1,3,8,0,14,15,9,0,13,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129556 : Forces 17 181 17 [1,3,8,16,14,15,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129557 : Forces 17 181 17 [1,3,8,0,14,15,9,16,13,6,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step129558 : Forces 17 181 17 [1,3,8,0,14,15,9,0,13,6,16,10,0,0,5,2] [] Required := by
  refine priced 10004 [(116,p 0x218506b0835641aa1ad499310716830a41488e41872083902),(347,p 0x218506b0835641aa1ad499310714830a41478e41872083902),(116,p 0x218506b0835639aa1ad499310714830a41478e41872083902),(39,p 0x10c2835835ab1ad5192d0714830841478e41872083902)] ?_
  decide +kernel

theorem step129559 : Forces 17 181 17 [1,3,8,0,14,15,9,0,13,6,0,10,16,0,5,2] [] Required := by
  refine priced 9998 [(87,p 0x2141cd20e621416a1ab499310714830a41478e41872083902),(609,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(347,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902),(87,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step156165 : Forces 17 181 18 [1,3,8,0,14,15,9,0,13,6,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step156166 : Forces 17 181 18 [1,3,8,17,14,15,9,0,13,6,0,10,0,16,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step172214 : Forces 17 181 19 [1,3,8,0,14,15,9,17,13,6,0,10,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172215 : Forces 17 181 19 [1,3,8,18,14,15,9,17,13,6,0,10,0,16,5,2] [] Required := by
  refine collision 0 4 7 9 30 ?_
  decide +kernel

theorem step172216 : Forces 17 181 19 [1,3,8,0,14,15,9,17,13,6,18,10,0,16,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step172217 : Forces 17 181 19 [1,3,8,0,14,15,9,17,13,6,0,10,18,16,5,2] [] Required := by
  refine collision 5 8 12 16 41 ?_
  decide +kernel

theorem step156167 : Forces 17 181 18 [1,3,8,0,14,15,9,17,13,6,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step172214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172216⟩, True.intro⟩, step172217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156168 : Forces 17 181 18 [1,3,8,0,14,15,9,0,13,6,17,10,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156169 : Forces 17 181 18 [1,3,8,0,14,15,9,0,13,6,0,10,17,16,5,2] [] Required := by
  refine collision 4 7 12 15 38 ?_
  decide +kernel

theorem step129560 : Forces 17 181 17 [1,3,8,0,14,15,9,0,13,6,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step156165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156167⟩, True.intro⟩, True.intro⟩, step156168⟩, True.intro⟩, step156169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102545 : Forces 17 181 16 [1,3,8,0,14,15,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129557⟩, True.intro⟩, True.intro⟩, step129558⟩, True.intro⟩, step129559⟩, step129560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102546 : Forces 17 181 16 [1,3,8,0,14,0,9,15,13,6,0,10,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102547 : Forces 17 181 16 [1,3,8,0,14,0,9,0,13,6,15,10,0,0,5,2] [] Required := by
  refine priced 9999 [(117,p 0x430a0d6106ac835435a932620e5ca31478e41872083902),(217,p 0x430a0d6106ac835435a932620e54931478e41872083902),(201,p 0x218506b06b5635aa2e520e4c831468a41852082902),(268,p 0x10c2735835ab2a520e44731468a41852082902),(434,p 0x84d6b489083873182108)] ?_
  decide +kernel

theorem step102548 : Forces 17 181 16 [1,3,8,0,14,0,9,0,13,6,0,10,15,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x42839a41cc4282d43569325a0e54a31478e41872083902),(619,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(309,p 0x42839a41cc366ad431692a520e44731468a41852082902),(103,p 0x39ce16b588420318c)] ?_
  decide +kernel

theorem step102549 : Forces 17 181 16 [1,3,8,0,14,0,9,0,13,6,0,10,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step82019 : Forces 17 181 15 [1,3,8,0,14,0,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102544⟩, True.intro⟩, step102545⟩, True.intro⟩, step102546⟩, True.intro⟩, True.intro⟩, step102547⟩, True.intro⟩, step102548⟩, step102549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102550 : Forces 17 181 16 [1,3,8,0,0,14,9,0,13,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step102551 : Forces 17 181 16 [1,3,8,15,0,14,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step129561 : Forces 17 181 17 [1,3,8,0,15,14,9,0,13,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129562 : Forces 17 181 17 [1,3,8,16,15,14,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step129563 : Forces 17 181 17 [1,3,8,0,15,14,9,16,13,6,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step129564 : Forces 17 181 17 [1,3,8,0,15,14,9,0,13,6,16,10,0,0,5,2] [] Required := by
  refine priced 10004 [(116,p 0x218506b0835641aa1ad499310716830a41488e41872083902),(347,p 0x218506b0835641aa1ad499310714830a41478e41872083902),(116,p 0x218506b0835639aa1ad499310714830a41478e41872083902),(39,p 0x10c2835835ab1ad5192d0714830841478e41872083902)] ?_
  decide +kernel

theorem step129565 : Forces 17 181 17 [1,3,8,0,15,14,9,0,13,6,0,10,16,0,5,2] [] Required := by
  refine priced 9998 [(87,p 0x2141cd20e621416a1ab499310714830a41478e41872083902),(609,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(347,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902),(87,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129566 : Forces 17 181 17 [1,3,8,0,15,14,9,0,13,6,0,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102552 : Forces 17 181 16 [1,3,8,0,15,14,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129563⟩, True.intro⟩, True.intro⟩, step129564⟩, True.intro⟩, step129565⟩, step129566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102553 : Forces 17 181 16 [1,3,8,0,0,14,9,15,13,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x10c283586cd5a862d22d682268a41852082902),(715,p 0x85f35ac3262d42d691e58841842082102)] ?_
  decide +kernel

theorem step102554 : Forces 17 181 16 [1,3,8,0,0,14,9,0,13,6,15,10,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(247,p 0x42d9ad61321071a48841842082102),(617,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step102555 : Forces 17 181 16 [1,3,8,0,0,14,9,0,13,6,0,10,15,0,5,2] [] Required := by
  refine priced 10002 [(64,p 0x42839a41cc4282d4356936620e2d062a78e41872083902),(609,p 0x42839a41cc366ad431692e520e25062268a41852082902),(385,p 0x42839a41cc366ad431692a520e21061e68a41852082902),(32,p 0x10738c96b51121071a2108)] ?_
  decide +kernel

theorem step102556 : Forces 17 181 16 [1,3,8,0,0,14,9,0,13,6,0,10,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step82020 : Forces 17 181 15 [1,3,8,0,0,14,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102551⟩, step102552⟩, True.intro⟩, True.intro⟩, step102553⟩, True.intro⟩, True.intro⟩, step102554⟩, True.intro⟩, step102555⟩, step102556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82021 : Forces 17 181 15 [1,3,8,0,0,0,9,14,13,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(860,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(215,p 0x2184d6b0c98b50b5a489e58841842082102),(215,p 0x426b5a64c5a879a58841842082102),(108,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step82022 : Forces 17 181 15 [1,3,8,0,0,0,9,0,13,6,14,10,0,0,5,2] [] Required := by
  refine priced 10005 [(370,p 0x86141ac20d5906a873526cc41cbaa78e41872083902),(46,p 0x86141ac20d5906a86b5264b41caa278e41872083902),(92,p 0x430a0d60d6ac6b5454a41c89e68a41852082902),(416,p 0x10b66b5854841c79a58841842082102),(439,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step82023 : Forces 17 181 15 [1,3,8,0,0,0,9,0,13,6,0,10,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x850734839874d5a862d25ca41c9a278c41852082902),(527,p 0x85073483986cd5a862d25ca41c99e58a41852082902)] ?_
  decide +kernel

theorem step82024 : Forces 17 181 15 [1,3,8,0,0,0,9,0,13,6,0,10,0,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step65619 : Forces 17 181 14 [1,3,8,0,0,0,9,0,13,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step82017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82018⟩, step82019⟩, step82020⟩, True.intro⟩, step82021⟩, True.intro⟩, True.intro⟩, step82022⟩, True.intro⟩, step82023⟩, step82024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65620 : Forces 17 181 14 [1,3,8,0,0,0,9,0,0,6,13,10,0,0,5,2] [] Required := by
  refine priced 10006 [(417,p 0x10c2835841ab20d51b64c41caa678e41872083902),(139,p 0x10c2835835ab1ad5195ca41c8a268a41852082902),(416,p 0x42d9ad6154c841c79a48841842082102),(278,p 0x42d9ad61544841c7962108),(139,p 0x109ad69544841c6962108),(417,p 0x8420294a)] ?_
  decide +kernel

theorem step65621 : Forces 17 181 14 [1,3,8,0,0,0,9,0,0,6,0,10,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab51954a41c9a268a41852082902)] ?_
  decide +kernel

theorem step65622 : Forces 17 181 14 [1,3,8,0,0,0,9,0,0,6,0,10,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step65623 : Forces 17 181 14 [1,3,8,0,0,0,9,0,0,6,0,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51964b41caa678c41862083102),(4,p 0x2141cd4309ab5195cb41caa278c41862083102),(12,p 0x2141cd42e9ab5195ca41c9a278c41852082902),(8,p 0x2141cd36c98b51754941c89e58841842082102),(4,p 0x41ce32c96b51544841c79a2108),(2,p 0x41ce325ad64c84206962108)] ?_
  decide +kernel

theorem step65624 : Forces 17 181 14 [1,3,8,13,0,0,9,0,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(556,p 0x10a0e6a16cd5a8caa520e44f18a40a51852882942),(555,p 0x10a0e69b6cd5a8baa520e44f18a40a51852882942),(278,p 0x2141cd36c98b51754941c89e2948),(278,p 0x16b588420318c)] ?_
  decide +kernel

end Pure17L181
