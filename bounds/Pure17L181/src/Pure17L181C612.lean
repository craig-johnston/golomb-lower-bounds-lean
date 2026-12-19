import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81993 : Forces 17 181 15 [1,3,8,0,13,0,9,0,0,6,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e54931478c41862083102),(4,p 0x10c2835884d5a8cae5a0e54831478c41862083102),(12,p 0x10c2835874d5a8cae520e4c831478c41852082902),(8,p 0x10c26b5864c5a8baa4a0e44731458841842082102),(4,p 0x426b5a64b5a8aa2420e3c63142108),(2,p 0x109ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step81994 : Forces 17 181 15 [1,3,8,14,13,0,9,0,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x86141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x218506b0e9ab5195ca41c99062873103186),(8,p 0x86135ac3262d45d5250722398a),(4,p 0x2135ad325ad455121071e318a),(2,p 0x84d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step102473 : Forces 17 181 16 [1,3,8,0,13,14,9,0,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step102474 : Forces 17 181 16 [1,3,8,15,13,14,9,0,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step129459 : Forces 17 181 17 [1,3,8,0,13,14,9,15,0,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129460 : Forces 17 181 17 [1,3,8,16,13,14,9,15,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step129461 : Forces 17 181 17 [1,3,8,0,13,14,9,15,16,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129462 : Forces 17 181 17 [1,3,8,0,13,14,9,15,0,6,16,10,0,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x218506b0835641aa366250312716930a49488e41872083902),(1,p 0x10c2835839ab1ad5192d2814938949878c41852082902)] ?_
  decide +kernel

theorem step129463 : Forces 17 181 17 [1,3,8,0,13,14,9,15,0,6,0,10,16,0,5,2] [] Required := by
  refine priced 10003 [(141,p 0x2141cd20e621416a366250312714930a49488e41872083902),(282,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(563,p 0x85073483986cd5a8c94940a49c68a41852082902),(282,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step129464 : Forces 17 181 17 [1,3,8,0,13,14,9,15,0,6,0,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102475 : Forces 17 181 16 [1,3,8,0,13,14,9,15,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129461⟩, True.intro⟩, step129462⟩, True.intro⟩, step129463⟩, step129464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129465 : Forces 17 181 17 [1,3,8,0,13,14,9,0,15,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129466 : Forces 17 181 17 [1,3,8,16,13,14,9,0,15,6,0,10,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step129467 : Forces 17 181 17 [1,3,8,0,13,14,9,16,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129468 : Forces 17 181 17 [1,3,8,0,13,14,9,0,15,6,16,10,0,0,5,2] [] Required := by
  refine priced 10004 [(116,p 0x218506b0835641aa1ad499310716830a41488e41872083902),(347,p 0x218506b0835641aa1ad499310714830a41478e41872083902),(116,p 0x218506b0835639aa1ad499310714830a41478e41872083902),(39,p 0x10c2835835ab1ad5192d0714830841478e41872083902)] ?_
  decide +kernel

theorem step129469 : Forces 17 181 17 [1,3,8,0,13,14,9,0,15,6,0,10,16,0,5,2] [] Required := by
  refine priced 9998 [(87,p 0x2141cd20e621416a1ab499310714830a41478e41872083902),(609,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(347,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902),(87,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129470 : Forces 17 181 17 [1,3,8,0,13,14,9,0,15,6,0,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102476 : Forces 17 181 16 [1,3,8,0,13,14,9,0,15,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129467⟩, True.intro⟩, True.intro⟩, step129468⟩, True.intro⟩, step129469⟩, step129470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102477 : Forces 17 181 16 [1,3,8,0,13,14,9,0,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x430a0d6106ac83546d9310716830a41488e41872083902),(253,p 0x430a0d6106ac83546d92d0714830941478e41872083902),(126,p 0x430a0d60e6ac6b54657290710830841478c41862083102),(538,p 0x109ad69544841c2108)] ?_
  decide +kernel

theorem step102478 : Forces 17 181 16 [1,3,8,0,13,14,9,0,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc366ad4655290712830841468a41852082902)] ?_
  decide +kernel

theorem step129471 : Forces 17 181 17 [1,3,8,0,13,14,9,0,0,6,0,10,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step129472 : Forces 17 181 17 [1,3,8,16,13,14,9,0,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step156115 : Forces 17 181 18 [1,3,8,0,13,14,9,16,0,6,0,10,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156116 : Forces 17 181 18 [1,3,8,17,13,14,9,16,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156117 : Forces 17 181 18 [1,3,8,0,13,14,9,16,17,6,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156118 : Forces 17 181 18 [1,3,8,0,13,14,9,16,0,6,17,10,0,15,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step156119 : Forces 17 181 18 [1,3,8,0,13,14,9,16,0,6,0,10,17,15,5,2] [] Required := by
  refine collision 5 8 12 16 39 ?_
  decide +kernel

theorem step129473 : Forces 17 181 17 [1,3,8,0,13,14,9,16,0,6,0,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step156115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156117⟩, True.intro⟩, step156118⟩, True.intro⟩, step156119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129474 : Forces 17 181 17 [1,3,8,0,13,14,9,0,16,6,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step129475 : Forces 17 181 17 [1,3,8,0,13,14,9,0,0,6,16,10,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step129476 : Forces 17 181 17 [1,3,8,0,13,14,9,0,0,6,0,10,16,15,5,2] [] Required := by
  refine collision 4 7 12 15 36 ?_
  decide +kernel

theorem step102479 : Forces 17 181 16 [1,3,8,0,13,14,9,0,0,6,0,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step129471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129473⟩, step129474⟩, True.intro⟩, step129475⟩, True.intro⟩, step129476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81995 : Forces 17 181 15 [1,3,8,0,13,14,9,0,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102475⟩, step102476⟩, True.intro⟩, step102477⟩, True.intro⟩, step102478⟩, step102479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102480 : Forces 17 181 16 [1,3,8,0,13,0,9,14,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step102481 : Forces 17 181 16 [1,3,8,15,13,0,9,14,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step129477 : Forces 17 181 17 [1,3,8,0,13,15,9,14,0,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129478 : Forces 17 181 17 [1,3,8,16,13,15,9,14,0,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129479 : Forces 17 181 17 [1,3,8,0,13,15,9,14,16,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129480 : Forces 17 181 17 [1,3,8,0,13,15,9,14,0,6,16,10,0,0,5,2] [] Required := by
  refine priced 10002 [(192,p 0x218506b0835641aa366250312716930a49489041872083902),(193,p 0x218506b0835641aa366250312716930a49488e41872083902),(192,p 0x218506b0835641aa366250312714930949488e41872083902)] ?_
  decide +kernel

theorem step129481 : Forces 17 181 17 [1,3,8,0,13,15,9,14,0,6,0,10,16,0,5,2] [] Required := by
  refine priced 10003 [(141,p 0x2141cd20e621416a366250312714930a49488e41872083902),(282,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(563,p 0x85073483986cd5a8c94940a49c68a41852082902),(282,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step129482 : Forces 17 181 17 [1,3,8,0,13,15,9,14,0,6,0,10,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102482 : Forces 17 181 16 [1,3,8,0,13,15,9,14,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129479⟩, True.intro⟩, step129480⟩, True.intro⟩, step129481⟩, step129482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102483 : Forces 17 181 16 [1,3,8,0,13,0,9,14,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102484 : Forces 17 181 16 [1,3,8,0,13,0,9,14,0,6,15,10,0,0,5,2] [] Required := by
  refine priced 10000 [(241,p 0x430a0d6106ac83546cc4a0624e5ca31488e41872083902),(542,p 0x430a0d60d6ac6b5464b4a0524e44831468a41852082902),(181,p 0x85b35ac2a4a503c631458841842082102),(120,p 0x2135ad1494873182108),(603,p 0xe738318c)] ?_
  decide +kernel

theorem step102485 : Forces 17 181 16 [1,3,8,0,13,0,9,14,0,6,0,10,15,0,5,2] [] Required := by
  refine priced 10001 [(206,p 0x42839a41cc4282d46cc4a05a4e54a31488e41872083902),(413,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(309,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(412,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step129483 : Forces 17 181 17 [1,3,8,0,13,0,9,14,0,6,0,10,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x2141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x2141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x2135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x6b5a64b5a852523c63142108),(2,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step129484 : Forces 17 181 17 [1,3,8,16,13,0,9,14,0,6,0,10,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a8c96940a49c99062873103186),(769,p 0x6cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step156120 : Forces 17 181 18 [1,3,8,0,13,16,9,14,0,6,0,10,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156121 : Forces 17 181 18 [1,3,8,17,13,16,9,14,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156122 : Forces 17 181 18 [1,3,8,0,13,16,9,14,17,6,0,10,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step156123 : Forces 17 181 18 [1,3,8,0,13,16,9,14,0,6,17,10,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step156124 : Forces 17 181 18 [1,3,8,0,13,16,9,14,0,6,0,10,17,15,5,2] [] Required := by
  refine collision 5 8 12 16 39 ?_
  decide +kernel

theorem step129485 : Forces 17 181 17 [1,3,8,0,13,16,9,14,0,6,0,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step156120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156122⟩, True.intro⟩, step156123⟩, True.intro⟩, step156124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129486 : Forces 17 181 17 [1,3,8,0,13,0,9,14,16,6,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step129487 : Forces 17 181 17 [1,3,8,0,13,0,9,14,0,6,16,10,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step129488 : Forces 17 181 17 [1,3,8,0,13,0,9,14,0,6,0,10,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step102486 : Forces 17 181 16 [1,3,8,0,13,0,9,14,0,6,0,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step129483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129484⟩, True.intro⟩, step129485⟩, True.intro⟩, True.intro⟩, step129486⟩, True.intro⟩, step129487⟩, True.intro⟩, step129488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81996 : Forces 17 181 15 [1,3,8,0,13,0,9,14,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102481⟩, True.intro⟩, step102482⟩, True.intro⟩, True.intro⟩, step102483⟩, True.intro⟩, step102484⟩, True.intro⟩, step102485⟩, step102486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102487 : Forces 17 181 16 [1,3,8,0,13,0,9,0,14,6,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step102488 : Forces 17 181 16 [1,3,8,15,13,0,9,0,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d072a498a1cc40c61863083182),(4,p 0x430a0d621356a18b4972d072a418a1cc40c61863083182),(12,p 0x10c2835874d5a862d25ca41c99062873103186),(8,p 0x4309ad619316a16b495250722398a),(4,p 0x84d6b4c96b51121071e318a),(2,p 0x2135ad16b588420318c)] ?_
  decide +kernel

theorem step129489 : Forces 17 181 17 [1,3,8,0,13,15,9,0,14,6,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129490 : Forces 17 181 17 [1,3,8,16,13,15,9,0,14,6,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129491 : Forces 17 181 17 [1,3,8,0,13,15,9,16,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129492 : Forces 17 181 17 [1,3,8,0,13,15,9,0,14,6,16,10,0,0,5,2] [] Required := by
  refine priced 10004 [(116,p 0x218506b0835641aa1ad499310716830a41488e41872083902),(347,p 0x218506b0835641aa1ad499310714830a41478e41872083902),(116,p 0x218506b0835639aa1ad499310714830a41478e41872083902),(39,p 0x10c2835835ab1ad5192d0714830841478e41872083902)] ?_
  decide +kernel

theorem step129493 : Forces 17 181 17 [1,3,8,0,13,15,9,0,14,6,0,10,16,0,5,2] [] Required := by
  refine priced 9998 [(87,p 0x2141cd20e621416a1ab499310714830a41478e41872083902),(609,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(347,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902),(87,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step156125 : Forces 17 181 18 [1,3,8,0,13,15,9,0,14,6,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step156126 : Forces 17 181 18 [1,3,8,17,13,15,9,0,14,6,0,10,0,16,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step156127 : Forces 17 181 18 [1,3,8,0,13,15,9,17,14,6,0,10,0,16,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step156128 : Forces 17 181 18 [1,3,8,0,13,15,9,0,14,6,17,10,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156129 : Forces 17 181 18 [1,3,8,0,13,15,9,0,14,6,0,10,17,16,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50c5a4a94838841868a41852082902),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step129494 : Forces 17 181 17 [1,3,8,0,13,15,9,0,14,6,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step156125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156127⟩, True.intro⟩, True.intro⟩, step156128⟩, True.intro⟩, step156129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102489 : Forces 17 181 16 [1,3,8,0,13,15,9,0,14,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129491⟩, True.intro⟩, True.intro⟩, step129492⟩, True.intro⟩, step129493⟩, step129494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102490 : Forces 17 181 16 [1,3,8,0,13,0,9,15,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102491 : Forces 17 181 16 [1,3,8,0,13,0,9,0,14,6,15,10,0,0,5,2] [] Required := by
  refine priced 9999 [(117,p 0x430a0d6106ac835435a932620e5ca31478e41872083902),(217,p 0x430a0d6106ac835435a932620e54931478e41872083902),(201,p 0x218506b06b5635aa2e520e4c831468a41852082902),(268,p 0x10c2735835ab2a520e44731468a41852082902),(434,p 0x84d6b489083873182108)] ?_
  decide +kernel

theorem step102492 : Forces 17 181 16 [1,3,8,0,13,0,9,0,14,6,0,10,15,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x42839a41cc4282d43569325a0e54a31478e41872083902),(619,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(309,p 0x42839a41cc366ad431692a520e44731468a41852082902),(103,p 0x39ce16b588420318c)] ?_
  decide +kernel

theorem step102493 : Forces 17 181 16 [1,3,8,0,13,0,9,0,14,6,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step81997 : Forces 17 181 15 [1,3,8,0,13,0,9,0,14,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102488⟩, True.intro⟩, step102489⟩, True.intro⟩, step102490⟩, True.intro⟩, True.intro⟩, step102491⟩, True.intro⟩, step102492⟩, step102493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81998 : Forces 17 181 15 [1,3,8,0,13,0,9,0,0,6,14,10,0,0,5,2] [] Required := by
  refine priced 10003 [(67,p 0x86141ac20d5906a8db2620e5ca31488e41872083902),(333,p 0x86141ac20d5906a8db2620e54931488e41872083902),(267,p 0x86141ac1ad58d6a8cae520e44831468a41852082902),(266,p 0x84d6b4aa2420e1cc6122106),(267,p 0x2135ad2a89083863182108)] ?_
  decide +kernel

theorem step81999 : Forces 17 181 15 [1,3,8,0,13,0,9,0,0,6,0,10,14,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x85073483988505a8db25a0e54a31478e41872083902),(1,p 0x85073483986cd5a8cae520e4c831468a41852082902),(1,p 0x85073483986cd5a8baa520e44831468a41852082902),(1,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step102494 : Forces 17 181 16 [1,3,8,0,13,0,9,0,0,6,0,10,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e54931478c41862083102),(4,p 0x42835884d5a8cae5a0e54831478c41862083102),(12,p 0x42835874d5a8cae520e4c831478c41852082902),(8,p 0x426b5864c5a8baa4a0e44731458841842082102),(4,p 0x6b5a64b5a8aa2420e3c63142108),(2,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step102495 : Forces 17 181 16 [1,3,8,15,13,0,9,0,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x2141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x8506b0e9ab5195ca41c99062873103186),(8,p 0x2135ac3262d45d5250722398a),(4,p 0x35ad325ad455121071e318a),(2,p 0xd6b45ad64c8420318c)] ?_
  decide +kernel

theorem step129495 : Forces 17 181 17 [1,3,8,0,13,15,9,0,0,6,0,10,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step129496 : Forces 17 181 17 [1,3,8,16,13,15,9,0,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step156130 : Forces 17 181 18 [1,3,8,0,13,15,9,16,0,6,0,10,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156131 : Forces 17 181 18 [1,3,8,17,13,15,9,16,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156132 : Forces 17 181 18 [1,3,8,0,13,15,9,16,17,6,0,10,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0d98b50c5a468a41852082902),(2,p 0x6b5a5cb5a82108)] ?_
  decide +kernel

theorem step172206 : Forces 17 181 19 [1,3,8,0,13,15,9,16,0,6,17,10,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172207 : Forces 17 181 19 [1,3,8,18,13,15,9,16,0,6,17,10,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a),(4,p 0x2141ac20d58d6a8c96940b49c524c),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c),(8,p 0x426b585ca4a04a4e),(4,p 0xd6b45252),(2,p 0xd6b44a52)] ?_
  decide +kernel

theorem step172208 : Forces 17 181 19 [1,3,8,0,13,15,9,16,18,6,17,10,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step172209 : Forces 17 181 19 [1,3,8,0,13,15,9,16,0,6,17,10,18,14,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step156133 : Forces 17 181 18 [1,3,8,0,13,15,9,16,0,6,17,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step172206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156134 : Forces 17 181 18 [1,3,8,0,13,15,9,16,0,6,0,10,17,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc5a8b94940a49c68a41852082902),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step129497 : Forces 17 181 17 [1,3,8,0,13,15,9,16,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step156130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156132⟩, True.intro⟩, step156133⟩, True.intro⟩, step156134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129498 : Forces 17 181 17 [1,3,8,0,13,15,9,0,16,6,0,10,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0d98b50c5a4a94838841868a41852082902),(2,p 0xd6b4b96b5084202108)] ?_
  decide +kernel

theorem step129499 : Forces 17 181 17 [1,3,8,0,13,15,9,0,0,6,16,10,0,14,5,2] [] Required := by
  refine priced 9998 [(833,p 0x8506b06b5635aa32a94838841868a41852082902),(834,p 0x6b5a5512107122106),(833,p 0x1ad69544841c2108)] ?_
  decide +kernel

theorem step129500 : Forces 17 181 17 [1,3,8,0,13,15,9,0,0,6,0,10,16,14,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step102496 : Forces 17 181 16 [1,3,8,0,13,15,9,0,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step129495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129497⟩, step129498⟩, True.intro⟩, step129499⟩, True.intro⟩, step129500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129501 : Forces 17 181 17 [1,3,8,0,13,0,9,15,0,6,0,10,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x2141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x2141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x2135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x6b5a64b5a852523c63142108),(2,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step129502 : Forces 17 181 17 [1,3,8,16,13,0,9,15,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step156135 : Forces 17 181 18 [1,3,8,0,13,16,9,15,0,6,0,10,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156136 : Forces 17 181 18 [1,3,8,17,13,16,9,15,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156137 : Forces 17 181 18 [1,3,8,0,13,16,9,15,17,6,0,10,0,14,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step172210 : Forces 17 181 19 [1,3,8,0,13,16,9,15,0,6,17,10,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172211 : Forces 17 181 19 [1,3,8,18,13,16,9,15,0,6,17,10,0,14,5,2] [] Required := by
  refine collision 1 4 4 6 29 ?_
  decide +kernel

theorem step172212 : Forces 17 181 19 [1,3,8,0,13,16,9,15,18,6,17,10,0,14,5,2] [] Required := by
  refine collision 7 9 9 12 33 ?_
  decide +kernel

theorem step172213 : Forces 17 181 19 [1,3,8,0,13,16,9,15,0,6,17,10,18,14,5,2] [] Required := by
  refine priced 9 [(1,p 0xc94940a49c68a41852082902),(1,p 0x4a52)] ?_
  decide +kernel

theorem step156138 : Forces 17 181 18 [1,3,8,0,13,16,9,15,0,6,17,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step172210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156139 : Forces 17 181 18 [1,3,8,0,13,16,9,15,0,6,0,10,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step129503 : Forces 17 181 17 [1,3,8,0,13,16,9,15,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step156135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156137⟩, True.intro⟩, step156138⟩, True.intro⟩, step156139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129504 : Forces 17 181 17 [1,3,8,0,13,0,9,15,16,6,0,10,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283586cc5a862d244831468a41852082902),(2,p 0xd6b4b96b5063182108)] ?_
  decide +kernel

theorem step129505 : Forces 17 181 17 [1,3,8,0,13,0,9,15,0,6,16,10,0,14,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10a0d60d6ac6b5464a4a0524e44831468a41852082902),(834,p 0x35ad14948f18c5122106),(833,p 0x35ad1494873182108)] ?_
  decide +kernel

theorem step129506 : Forces 17 181 17 [1,3,8,0,13,0,9,15,0,6,0,10,16,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step102497 : Forces 17 181 16 [1,3,8,0,13,0,9,15,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step129501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129502⟩, True.intro⟩, step129503⟩, True.intro⟩, True.intro⟩, step129504⟩, True.intro⟩, step129505⟩, True.intro⟩, step129506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102498 : Forces 17 181 16 [1,3,8,0,13,0,9,0,15,6,0,10,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step102499 : Forces 17 181 16 [1,3,8,0,13,0,9,0,0,6,15,10,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step102500 : Forces 17 181 16 [1,3,8,0,13,0,9,0,0,6,0,10,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8caa520e44731468a41852082902),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step82000 : Forces 17 181 15 [1,3,8,0,13,0,9,0,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step102494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102495⟩, True.intro⟩, step102496⟩, True.intro⟩, step102497⟩, step102498⟩, True.intro⟩, step102499⟩, True.intro⟩, step102500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65616 : Forces 17 181 14 [1,3,8,0,13,0,9,0,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81994⟩, True.intro⟩, step81995⟩, True.intro⟩, step81996⟩, step81997⟩, True.intro⟩, step81998⟩, True.intro⟩, step81999⟩, step82000⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
