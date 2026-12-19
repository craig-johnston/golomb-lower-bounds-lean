import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step69134 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step69135 : Forces 17 181 14 [1,3,8,13,0,0,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step69136 : Forces 17 181 14 [1,3,8,0,13,0,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 101 [(2,p 0x10c2835884e5a8db2620e54931488e41872083902),(1,p 0x10c2835874d5a8cae520e4c831478c41862083102),(6,p 0x10c283586cd5a8caa520e44831468a41852082902),(9,p 0xe7385ad64c8420318c),(2,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step85554 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,9,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step85555 : Forces 17 181 15 [1,3,8,14,0,13,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step105686 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,9,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step105687 : Forces 17 181 16 [1,3,8,15,14,13,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step133656 : Forces 17 181 17 [1,3,8,0,14,13,10,15,0,9,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step133657 : Forces 17 181 17 [1,3,8,16,14,13,10,15,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 38 ?_
  decide +kernel

theorem step133658 : Forces 17 181 17 [1,3,8,0,14,13,10,15,16,9,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step133659 : Forces 17 181 17 [1,3,8,0,14,13,10,15,0,9,16,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step133660 : Forces 17 181 17 [1,3,8,0,14,13,10,15,0,9,0,6,16,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0e69073109cb51b312814938a49878c41862083102),(645,p 0x10a0e690730d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step133661 : Forces 17 181 17 [1,3,8,0,14,13,10,15,0,9,0,6,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step105688 : Forces 17 181 16 [1,3,8,0,14,13,10,15,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step133656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133658⟩, True.intro⟩, step133659⟩, True.intro⟩, step133660⟩, step133661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133662 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,9,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step133663 : Forces 17 181 17 [1,3,8,16,14,13,10,0,15,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step133664 : Forces 17 181 17 [1,3,8,0,14,13,10,16,15,9,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x86141ac4272d4356918b40c59c88e41872083902),(571,p 0x218506b0d9ab50c5a468a41852082902),(572,p 0xe7385ad6)] ?_
  decide +kernel

theorem step133665 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,9,16,6,0,0,5,2] [] Required := by
  refine priced 49 [(1,p 0x218506b0835641aa1ad499310714830941488e41872083902),(1,p 0x218506b0835641aa1ad499310714830941478e41872083902),(1,p 0x218506b0835639aa1ad499310714830941478e41872083902)] ?_
  decide +kernel

theorem step133666 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,9,0,6,16,0,5,2] [] Required := by
  refine priced 5001 [(96,p 0x2141cd20e621416a1ab499310714830941478e41872083902),(385,p 0x2141cd20e61b356a18b495290712830841468a41852082902),(96,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step133667 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,9,0,6,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step105689 : Forces 17 181 16 [1,3,8,0,14,13,10,0,15,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step133662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133664⟩, True.intro⟩, True.intro⟩, step133665⟩, True.intro⟩, step133666⟩, step133667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105690 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,9,15,6,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0d6106ac7b546d9310714830941488e41872083902),(953,p 0x10b66b585512107122106),(476,p 0x39ce264210)] ?_
  decide +kernel

theorem step105691 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,9,0,6,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc366ad4655290712830841468a41852082902)] ?_
  decide +kernel

theorem step133668 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,9,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step133669 : Forces 17 181 17 [1,3,8,16,14,13,10,0,0,9,0,6,0,15,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step158711 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,9,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158712 : Forces 17 181 18 [1,3,8,17,14,13,10,16,0,9,0,6,0,15,5,2] [] Required := by
  refine collision 2 5 5 8 39 ?_
  decide +kernel

theorem step158713 : Forces 17 181 18 [1,3,8,0,14,13,10,16,17,9,0,6,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step158714 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,9,17,6,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158715 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,9,0,6,17,15,5,2] [] Required := by
  refine collision 5 8 12 16 39 ?_
  decide +kernel

theorem step133670 : Forces 17 181 17 [1,3,8,0,14,13,10,16,0,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158713⟩, True.intro⟩, step158714⟩, True.intro⟩, step158715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158716 : Forces 17 181 18 [1,3,8,0,14,13,10,0,16,9,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step158717 : Forces 17 181 18 [1,3,8,17,14,13,10,0,16,9,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step158718 : Forces 17 181 18 [1,3,8,0,14,13,10,17,16,9,0,6,0,15,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step158719 : Forces 17 181 18 [1,3,8,0,14,13,10,0,16,9,17,6,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158720 : Forces 17 181 18 [1,3,8,0,14,13,10,0,16,9,0,6,17,15,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step133671 : Forces 17 181 17 [1,3,8,0,14,13,10,0,16,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158718⟩, True.intro⟩, True.intro⟩, step158719⟩, True.intro⟩, step158720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133672 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,9,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step133673 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,9,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step105692 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step133668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133670⟩, step133671⟩, True.intro⟩, step133672⟩, True.intro⟩, step133673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85556 : Forces 17 181 15 [1,3,8,0,14,13,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step105686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105688⟩, step105689⟩, True.intro⟩, step105690⟩, True.intro⟩, step105691⟩, step105692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105693 : Forces 17 181 16 [1,3,8,0,0,13,10,14,0,9,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step105694 : Forces 17 181 16 [1,3,8,15,0,13,10,14,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step133674 : Forces 17 181 17 [1,3,8,0,15,13,10,14,0,9,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step133675 : Forces 17 181 17 [1,3,8,16,15,13,10,14,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step158721 : Forces 17 181 18 [1,3,8,0,15,13,10,14,16,9,0,6,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x86141ac426ad4316918b40b59c78c41862083102),(4,p 0x86141ac426ad4316916b40b59c78c41862083102),(12,p 0x430a0d61d356a18b48b5a078c41852082902),(8,p 0x2184d6b0c98b50b5a458841842082102),(4,p 0x426b5a64b5a82108),(2,p 0x109ad68b5ac2108)] ?_
  decide +kernel

theorem step158722 : Forces 17 181 18 [1,3,8,17,15,13,10,14,16,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step158723 : Forces 17 181 18 [1,3,8,0,15,13,10,14,16,9,17,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158724 : Forces 17 181 18 [1,3,8,0,15,13,10,14,16,9,0,6,17,0,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step158725 : Forces 17 181 18 [1,3,8,0,15,13,10,14,16,9,0,6,0,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step133676 : Forces 17 181 17 [1,3,8,0,15,13,10,14,16,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step158721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158723⟩, True.intro⟩, step158724⟩, step158725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133677 : Forces 17 181 17 [1,3,8,0,15,13,10,14,0,9,16,6,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x218506b0835641aa366250312714930a49488e41872083902)] ?_
  decide +kernel

theorem step133678 : Forces 17 181 17 [1,3,8,0,15,13,10,14,0,9,0,6,16,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0e69073109cb51b312814938a49878c41862083102),(645,p 0x10a0e690730d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step133679 : Forces 17 181 17 [1,3,8,0,15,13,10,14,0,9,0,6,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step105695 : Forces 17 181 16 [1,3,8,0,15,13,10,14,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step133674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133676⟩, True.intro⟩, step133677⟩, True.intro⟩, step133678⟩, step133679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105696 : Forces 17 181 16 [1,3,8,0,0,13,10,14,15,9,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step105697 : Forces 17 181 16 [1,3,8,0,0,13,10,14,0,9,15,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step105698 : Forces 17 181 16 [1,3,8,0,0,13,10,14,0,9,0,6,15,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x42839a41cc4272d46cc4a0524e29262278c41862083102),(645,p 0x42839a41cc366ad464a4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step133680 : Forces 17 181 17 [1,3,8,0,0,13,10,14,0,9,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step133681 : Forces 17 181 17 [1,3,8,16,0,13,10,14,0,9,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step158726 : Forces 17 181 18 [1,3,8,0,16,13,10,14,0,9,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158727 : Forces 17 181 18 [1,3,8,17,16,13,10,14,0,9,0,6,0,15,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step172774 : Forces 17 181 19 [1,3,8,0,16,13,10,14,17,9,0,6,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172775 : Forces 17 181 19 [1,3,8,18,16,13,10,14,17,9,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step172776 : Forces 17 181 19 [1,3,8,0,16,13,10,14,17,9,18,6,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step172777 : Forces 17 181 19 [1,3,8,0,16,13,10,14,17,9,0,6,18,15,5,2] [] Required := by
  refine collision 7 10 12 16 40 ?_
  decide +kernel

theorem step158728 : Forces 17 181 18 [1,3,8,0,16,13,10,14,17,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step172774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172776⟩, True.intro⟩, step172777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158729 : Forces 17 181 18 [1,3,8,0,16,13,10,14,0,9,17,6,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158730 : Forces 17 181 18 [1,3,8,0,16,13,10,14,0,9,0,6,17,15,5,2] [] Required := by
  refine collision 4 7 12 16 39 ?_
  decide +kernel

theorem step133682 : Forces 17 181 17 [1,3,8,0,16,13,10,14,0,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158728⟩, True.intro⟩, step158729⟩, True.intro⟩, step158730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158731 : Forces 17 181 18 [1,3,8,0,0,13,10,14,16,9,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step158732 : Forces 17 181 18 [1,3,8,17,0,13,10,14,16,9,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step158733 : Forces 17 181 18 [1,3,8,0,17,13,10,14,16,9,0,6,0,15,5,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step158734 : Forces 17 181 18 [1,3,8,0,0,13,10,14,16,9,17,6,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158735 : Forces 17 181 18 [1,3,8,0,0,13,10,14,16,9,0,6,17,15,5,2] [] Required := by
  refine collision 7 10 12 16 39 ?_
  decide +kernel

theorem step133683 : Forces 17 181 17 [1,3,8,0,0,13,10,14,16,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158732⟩, step158733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158734⟩, True.intro⟩, step158735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133684 : Forces 17 181 17 [1,3,8,0,0,13,10,14,0,9,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step133685 : Forces 17 181 17 [1,3,8,0,0,13,10,14,0,9,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step105699 : Forces 17 181 16 [1,3,8,0,0,13,10,14,0,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step133680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133681⟩, step133682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133683⟩, True.intro⟩, step133684⟩, True.intro⟩, step133685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85557 : Forces 17 181 15 [1,3,8,0,0,13,10,14,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step105693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105694⟩, step105695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105696⟩, True.intro⟩, step105697⟩, True.intro⟩, step105698⟩, step105699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85558 : Forces 17 181 15 [1,3,8,0,0,13,10,0,14,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step85559 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,9,14,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step85560 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,9,0,6,14,0,5,2] [] Required := by
  refine priced 73 [(1,p 0x850734839884e5a8db25a0e29062278c41862083102),(3,p 0x850734839874d5a8cae520e25062278c41852082902),(3,p 0x850734839874d5a8caa520e25062268a41852082902),(2,p 0x264210)] ?_
  decide +kernel

theorem step105700 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,9,0,6,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e29062678c41862083102),(4,p 0x42835884d5a8cae5a0e29062278c41862083102),(12,p 0x42835874d5a8cae520e25062278c41852082902),(8,p 0x426b5864c5a8baa4a0e21061e58841842082102),(4,p 0x35ad325ad455121071a2108),(2,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step105701 : Forces 17 181 16 [1,3,8,15,0,13,10,0,0,9,0,6,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step133686 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,9,0,6,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step133687 : Forces 17 181 17 [1,3,8,16,15,13,10,0,0,9,0,6,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step158736 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,9,0,6,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158737 : Forces 17 181 18 [1,3,8,17,15,13,10,16,0,9,0,6,0,14,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step158738 : Forces 17 181 18 [1,3,8,0,15,13,10,16,17,9,0,6,0,14,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step158739 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,9,17,6,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158740 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,9,0,6,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step133688 : Forces 17 181 17 [1,3,8,0,15,13,10,16,0,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step158736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158738⟩, True.intro⟩, step158739⟩, True.intro⟩, step158740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158741 : Forces 17 181 18 [1,3,8,0,15,13,10,0,16,9,0,6,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step158742 : Forces 17 181 18 [1,3,8,17,15,13,10,0,16,9,0,6,0,14,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step172778 : Forces 17 181 19 [1,3,8,0,15,13,10,17,16,9,0,6,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172779 : Forces 17 181 19 [1,3,8,18,15,13,10,17,16,9,0,6,0,14,5,2] [] Required := by
  refine collision 3 5 7 9 33 ?_
  decide +kernel

theorem step172780 : Forces 17 181 19 [1,3,8,0,15,13,10,17,16,9,18,6,0,14,5,2] [] Required := by
  refine collision 7 9 9 12 33 ?_
  decide +kernel

theorem step172781 : Forces 17 181 19 [1,3,8,0,15,13,10,17,16,9,0,6,18,14,5,2] [] Required := by
  refine collision 6 9 11 15 43 ?_
  decide +kernel

theorem step158743 : Forces 17 181 18 [1,3,8,0,15,13,10,17,16,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step172778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172780⟩, True.intro⟩, step172781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158744 : Forces 17 181 18 [1,3,8,0,15,13,10,0,16,9,17,6,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158745 : Forces 17 181 18 [1,3,8,0,15,13,10,0,16,9,0,6,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step133689 : Forces 17 181 17 [1,3,8,0,15,13,10,0,16,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step158741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158743⟩, True.intro⟩, True.intro⟩, step158744⟩, True.intro⟩, step158745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133690 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,9,16,6,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c84202108)] ?_
  decide +kernel

theorem step133691 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,9,0,6,16,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step105702 : Forces 17 181 16 [1,3,8,0,15,13,10,0,0,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step133686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133688⟩, step133689⟩, True.intro⟩, step133690⟩, True.intro⟩, step133691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133692 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,9,0,6,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step133693 : Forces 17 181 17 [1,3,8,16,0,13,10,15,0,9,0,6,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x1b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step158746 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,9,0,6,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158747 : Forces 17 181 18 [1,3,8,17,16,13,10,15,0,9,0,6,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step172782 : Forces 17 181 19 [1,3,8,0,16,13,10,15,17,9,0,6,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172783 : Forces 17 181 19 [1,3,8,18,16,13,10,15,17,9,0,6,0,14,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step177866 : Forces 17 181 21 [1,3,8,0,16,13,10,15,17,9,18,6,0,14,5,2] [20] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177867 : Forces 17 181 21 [1,3,8,20,16,13,10,15,17,9,18,6,0,14,5,2] [] Required := by
  refine collision 2 5 8 11 44 ?_
  decide +kernel

theorem step177868 : Forces 17 181 21 [1,3,8,0,16,13,10,15,17,9,18,6,20,14,5,2] [] Required := by
  refine collision 7 10 12 16 41 ?_
  decide +kernel

theorem step177037 : Forces 17 181 20 [1,3,8,0,16,13,10,15,17,9,18,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step177866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172784 : Forces 17 181 19 [1,3,8,0,16,13,10,15,17,9,18,6,0,14,5,2] [] Required := by
  refine advance 13 15 ?_ step177037
  decide +kernel

theorem step172785 : Forces 17 181 19 [1,3,8,0,16,13,10,15,17,9,0,6,18,14,5,2] [] Required := by
  refine collision 4 7 12 16 39 ?_
  decide +kernel

theorem step158748 : Forces 17 181 18 [1,3,8,0,16,13,10,15,17,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step172782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172784⟩, True.intro⟩, step172785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158749 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,9,17,6,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158750 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,9,0,6,17,14,5,2] [] Required := by
  refine collision 5 8 12 16 38 ?_
  decide +kernel

theorem step133694 : Forces 17 181 17 [1,3,8,0,16,13,10,15,0,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step158746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158748⟩, True.intro⟩, step158749⟩, True.intro⟩, step158750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133695 : Forces 17 181 17 [1,3,8,0,0,13,10,15,16,9,0,6,0,14,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step133696 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,9,16,6,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step133697 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,9,0,6,16,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b316a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step105703 : Forces 17 181 16 [1,3,8,0,0,13,10,15,0,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step133692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133693⟩, step133694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133695⟩, True.intro⟩, step133696⟩, True.intro⟩, step133697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133698 : Forces 17 181 17 [1,3,8,0,0,13,10,0,15,9,0,6,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e29062678c41862083102),(4,p 0x2141ac426ad431692e5a0e29062278c41862083102),(12,p 0x2141ac3a6ad431692e520e25062278c41852082902),(8,p 0x2135ac3262d42d692a4a0e21061e58841842082102),(4,p 0xd6b4c96b51121071a2108),(2,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step133699 : Forces 17 181 17 [1,3,8,16,0,13,10,0,15,9,0,6,0,14,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step158751 : Forces 17 181 18 [1,3,8,0,16,13,10,0,15,9,0,6,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step158752 : Forces 17 181 18 [1,3,8,17,16,13,10,0,15,9,0,6,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step172786 : Forces 17 181 19 [1,3,8,0,16,13,10,17,15,9,0,6,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172787 : Forces 17 181 19 [1,3,8,18,16,13,10,17,15,9,0,6,0,14,5,2] [] Required := by
  refine collision 2 5 6 9 42 ?_
  decide +kernel

theorem step172788 : Forces 17 181 19 [1,3,8,0,16,13,10,17,15,9,18,6,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step172789 : Forces 17 181 19 [1,3,8,0,16,13,10,17,15,9,0,6,18,14,5,2] [] Required := by
  refine collision 4 7 12 16 39 ?_
  decide +kernel

theorem step158753 : Forces 17 181 18 [1,3,8,0,16,13,10,17,15,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step172786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172788⟩, True.intro⟩, step172789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158754 : Forces 17 181 18 [1,3,8,0,16,13,10,0,15,9,17,6,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158755 : Forces 17 181 18 [1,3,8,0,16,13,10,0,15,9,0,6,17,14,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step133700 : Forces 17 181 17 [1,3,8,0,16,13,10,0,15,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step158751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158753⟩, True.intro⟩, True.intro⟩, step158754⟩, True.intro⟩, step158755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158756 : Forces 17 181 18 [1,3,8,0,0,13,10,16,15,9,0,6,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step158757 : Forces 17 181 18 [1,3,8,17,0,13,10,16,15,9,0,6,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad4316916b4111ca40c51852882942),(769,p 0x366b5864b5a8314a)] ?_
  decide +kernel

theorem step158758 : Forces 17 181 18 [1,3,8,0,17,13,10,16,15,9,0,6,0,14,5,2] [] Required := by
  refine collision 4 7 7 10 40 ?_
  decide +kernel

theorem step158759 : Forces 17 181 18 [1,3,8,0,0,13,10,16,15,9,17,6,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step158760 : Forces 17 181 18 [1,3,8,0,0,13,10,16,15,9,0,6,17,14,5,2] [] Required := by
  refine collision 7 9 12 14 31 ?_
  decide +kernel

theorem step133701 : Forces 17 181 17 [1,3,8,0,0,13,10,16,15,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step158756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158757⟩, step158758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158759⟩, True.intro⟩, step158760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133702 : Forces 17 181 17 [1,3,8,0,0,13,10,0,15,9,16,6,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step133703 : Forces 17 181 17 [1,3,8,0,0,13,10,0,15,9,0,6,16,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step105704 : Forces 17 181 16 [1,3,8,0,0,13,10,0,15,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step133698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133699⟩, step133700⟩, True.intro⟩, True.intro⟩, step133701⟩, True.intro⟩, True.intro⟩, step133702⟩, True.intro⟩, step133703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105705 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,9,15,6,0,14,5,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step105706 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,9,0,6,15,14,5,2] [] Required := by
  refine collision 11 13 13 16 21 ?_
  decide +kernel

theorem step85561 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,9,0,6,0,14,5,2] [] Required := by
  refine splitGap ?_ step105700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105701⟩, step105702⟩, True.intro⟩, True.intro⟩, step105703⟩, step105704⟩, True.intro⟩, step105705⟩, True.intro⟩, step105706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69137 : Forces 17 181 14 [1,3,8,0,0,13,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step85554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85555⟩, step85556⟩, True.intro⟩, True.intro⟩, step85557⟩, step85558⟩, True.intro⟩, step85559⟩, True.intro⟩, step85560⟩, step85561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85562 : Forces 17 181 15 [1,3,8,0,0,0,10,13,0,9,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step85563 : Forces 17 181 15 [1,3,8,14,0,0,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step105707 : Forces 17 181 16 [1,3,8,0,14,0,10,13,0,9,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step105708 : Forces 17 181 16 [1,3,8,15,14,0,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step133704 : Forces 17 181 17 [1,3,8,0,14,15,10,13,0,9,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step133705 : Forces 17 181 17 [1,3,8,16,14,15,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 38 ?_
  decide +kernel

theorem step133706 : Forces 17 181 17 [1,3,8,0,14,15,10,13,16,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step133707 : Forces 17 181 17 [1,3,8,0,14,15,10,13,0,9,16,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step133708 : Forces 17 181 17 [1,3,8,0,14,15,10,13,0,9,0,6,16,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0e69073109cb51b312814938a49878c41862083102),(645,p 0x10a0e690730d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step133709 : Forces 17 181 17 [1,3,8,0,14,15,10,13,0,9,0,6,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step105709 : Forces 17 181 16 [1,3,8,0,14,15,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step133704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133706⟩, True.intro⟩, step133707⟩, True.intro⟩, step133708⟩, step133709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105710 : Forces 17 181 16 [1,3,8,0,14,0,10,13,15,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x430a0d621396a1ab48c5a062ce54931488e41872083902),(571,p 0x218506b0d9ab50c5a45ad04c831468a41852082902)] ?_
  decide +kernel

theorem step105711 : Forces 17 181 16 [1,3,8,0,14,0,10,13,0,9,15,6,0,0,5,2] [] Required := by
  refine priced 9999 [(209,p 0x430a0d6106ac83546cc4a0624e54931488e41872083902),(544,p 0x430a0d60d6ac6b5464b4a0524e4c831468a41852082902),(42,p 0x430a0d60d6ac6b5464a4a0524e44831468a41852082902),(293,p 0x85b35ac2a4a503c631448841842082102),(711,p 0xe738318c)] ?_
  decide +kernel

theorem step105712 : Forces 17 181 16 [1,3,8,0,14,0,10,13,0,9,0,6,15,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc3a6ad464b4a0524e4c831478c41852082902),(1,p 0x42839a41cc3a6ad464b4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step105713 : Forces 17 181 16 [1,3,8,0,14,0,10,13,0,9,0,6,0,15,5,2] [] Required := by
  refine priced 9998 [(312,p 0x2141ac366ad464b4a0524e4c831468a41852082902),(625,p 0x2141ac366ad464a4a0524e44831468a41852082902),(313,p 0xd9ad619316a2a4a503c631458841842082102),(937,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step85564 : Forces 17 181 15 [1,3,8,0,14,0,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step105707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105708⟩, True.intro⟩, step105709⟩, True.intro⟩, True.intro⟩, step105710⟩, True.intro⟩, step105711⟩, True.intro⟩, step105712⟩, step105713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105714 : Forces 17 181 16 [1,3,8,0,0,14,10,13,0,9,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step105715 : Forces 17 181 16 [1,3,8,15,0,14,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step133710 : Forces 17 181 17 [1,3,8,0,15,14,10,13,0,9,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step133711 : Forces 17 181 17 [1,3,8,16,15,14,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step133712 : Forces 17 181 17 [1,3,8,0,15,14,10,13,16,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step133713 : Forces 17 181 17 [1,3,8,0,15,14,10,13,0,9,16,6,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x218506b0835641aa366250312714930949488e41872083902)] ?_
  decide +kernel

theorem step133714 : Forces 17 181 17 [1,3,8,0,15,14,10,13,0,9,0,6,16,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0e69073109cb51b312814938a49878c41862083102),(645,p 0x10a0e690730d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step133715 : Forces 17 181 17 [1,3,8,0,15,14,10,13,0,9,0,6,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step105716 : Forces 17 181 16 [1,3,8,0,15,14,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step133710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133712⟩, True.intro⟩, step133713⟩, True.intro⟩, step133714⟩, step133715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105717 : Forces 17 181 16 [1,3,8,0,0,14,10,13,15,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step105718 : Forces 17 181 16 [1,3,8,0,0,14,10,13,0,9,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step105719 : Forces 17 181 16 [1,3,8,0,0,14,10,13,0,9,0,6,15,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x42839a41cc4272d46cc4a0524e29262278c41862083102),(645,p 0x42839a41cc366ad464a4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step133716 : Forces 17 181 17 [1,3,8,0,0,14,10,13,0,9,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step133717 : Forces 17 181 17 [1,3,8,16,0,14,10,13,0,9,0,6,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step158761 : Forces 17 181 18 [1,3,8,0,16,14,10,13,0,9,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step158762 : Forces 17 181 18 [1,3,8,17,16,14,10,13,0,9,0,6,0,15,5,2] [] Required := by
  refine priced 33 [(2,p 0x42835874d5a8c96940a49c4a4c),(1,p 0x4283586cc5a8c94940a49c4a4c),(2,p 0x6b5a64b5a85252)] ?_
  decide +kernel

theorem step158763 : Forces 17 181 18 [1,3,8,0,16,14,10,13,17,9,0,6,0,15,5,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step158764 : Forces 17 181 18 [1,3,8,0,16,14,10,13,0,9,17,6,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step158765 : Forces 17 181 18 [1,3,8,0,16,14,10,13,0,9,0,6,17,15,5,2] [] Required := by
  refine collision 5 8 12 15 37 ?_
  decide +kernel

theorem step133718 : Forces 17 181 17 [1,3,8,0,16,14,10,13,0,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step158761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158763⟩, True.intro⟩, step158764⟩, True.intro⟩, step158765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133719 : Forces 17 181 17 [1,3,8,0,0,14,10,13,16,9,0,6,0,15,5,2] [] Required := by
  refine priced 10001 [(909,p 0x4283586cd5a862d22d682268a41852082902),(455,p 0xd9ad619316a1a48841842082102)] ?_
  decide +kernel

theorem step133720 : Forces 17 181 17 [1,3,8,0,0,14,10,13,0,9,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step133721 : Forces 17 181 17 [1,3,8,0,0,14,10,13,0,9,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step105720 : Forces 17 181 16 [1,3,8,0,0,14,10,13,0,9,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step133716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133717⟩, step133718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133719⟩, True.intro⟩, step133720⟩, True.intro⟩, step133721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85565 : Forces 17 181 15 [1,3,8,0,0,14,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step105714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105715⟩, step105716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105717⟩, True.intro⟩, step105718⟩, True.intro⟩, step105719⟩, step105720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85566 : Forces 17 181 15 [1,3,8,0,0,0,10,13,14,9,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step85567 : Forces 17 181 15 [1,3,8,0,0,0,10,13,0,9,14,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step85568 : Forces 17 181 15 [1,3,8,0,0,0,10,13,0,9,0,6,14,0,5,2] [] Required := by
  refine priced 41 [(1,p 0x85073483987cd5a8c96940a49c9a278c41852082902),(2,p 0x850734839874d5a8c96940a49c9a278c41852082902),(1,p 0x850734839874d5a8c96940a49c9a258a41852082902)] ?_
  decide +kernel

theorem step85569 : Forces 17 181 15 [1,3,8,0,0,0,10,13,0,9,0,6,0,14,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4283586cd5a8c94940a49c9a268a41852082902),(556,p 0x1b35ac3262d45494a079a48841842082102),(278,p 0x6cd6b0c96b50a4a47962108),(277,p 0x5ad625291a294a),(834,p 0x1a294a)] ?_
  decide +kernel

theorem step69138 : Forces 17 181 14 [1,3,8,0,0,0,10,13,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step85562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85563⟩, step85564⟩, step85565⟩, True.intro⟩, True.intro⟩, step85566⟩, True.intro⟩, step85567⟩, True.intro⟩, step85568⟩, step85569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85570 : Forces 17 181 15 [1,3,8,0,0,0,10,0,13,9,0,6,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step85571 : Forces 17 181 15 [1,3,8,14,0,0,10,0,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step85572 : Forces 17 181 15 [1,3,8,0,14,0,10,0,13,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(189,p 0x86141ac4272d4356932620e54931478e41872083902),(63,p 0x86141ac366ad431692e520e4c831478c41862082902),(314,p 0x86141ac366ad431692e520e4c831468a41852082902),(377,p 0x86141ac3662d431692a520e44731468a41852082902),(755,p 0x39ce16b588420318c)] ?_
  decide +kernel

theorem step105721 : Forces 17 181 16 [1,3,8,0,0,14,10,0,13,9,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step105722 : Forces 17 181 16 [1,3,8,15,0,14,10,0,13,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step133722 : Forces 17 181 17 [1,3,8,0,15,14,10,0,13,9,0,6,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step133723 : Forces 17 181 17 [1,3,8,16,15,14,10,0,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step133724 : Forces 17 181 17 [1,3,8,0,15,14,10,16,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step133725 : Forces 17 181 17 [1,3,8,0,15,14,10,0,13,9,16,6,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step133726 : Forces 17 181 17 [1,3,8,0,15,14,10,0,13,9,0,6,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step158766 : Forces 17 181 18 [1,3,8,0,15,14,10,0,13,9,0,6,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step158767 : Forces 17 181 18 [1,3,8,17,15,14,10,0,13,9,0,6,0,16,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step158768 : Forces 17 181 18 [1,3,8,0,15,14,10,17,13,9,0,6,0,16,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step158769 : Forces 17 181 18 [1,3,8,0,15,14,10,0,13,9,17,6,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step158770 : Forces 17 181 18 [1,3,8,0,15,14,10,0,13,9,0,6,17,16,5,2] [] Required := by
  refine collision 11 13 13 16 23 ?_
  decide +kernel

theorem step133727 : Forces 17 181 17 [1,3,8,0,15,14,10,0,13,9,0,6,0,16,5,2] [] Required := by
  refine splitGap ?_ step158766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158768⟩, True.intro⟩, True.intro⟩, step158769⟩, True.intro⟩, step158770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105723 : Forces 17 181 16 [1,3,8,0,15,14,10,0,13,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step133722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133724⟩, True.intro⟩, True.intro⟩, step133725⟩, True.intro⟩, step133726⟩, step133727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105724 : Forces 17 181 16 [1,3,8,0,0,14,10,15,13,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(909,p 0x10c283586cd5a862d22d682268a41852082902),(455,p 0x42d9ad619316a1a48841842082102),(454,p 0xe738294a)] ?_
  decide +kernel

theorem step105725 : Forces 17 181 16 [1,3,8,0,0,14,10,0,13,9,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step105726 : Forces 17 181 16 [1,3,8,0,0,14,10,0,13,9,0,6,15,0,5,2] [] Required := by
  refine priced 9998 [(376,p 0x42839a41cc426ad4356932520e29062278c41862083102),(526,p 0x42839a41cc366ad431692a520e25062268a41852082902),(75,p 0x42839a41cc3662d42d692a4a0e25061e58841842082102),(76,p 0x39ce16b588420294a)] ?_
  decide +kernel

theorem step105727 : Forces 17 181 16 [1,3,8,0,0,14,10,0,13,9,0,6,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step85573 : Forces 17 181 15 [1,3,8,0,0,14,10,0,13,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step105721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105722⟩, step105723⟩, True.intro⟩, True.intro⟩, step105724⟩, True.intro⟩, True.intro⟩, step105725⟩, True.intro⟩, step105726⟩, step105727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85574 : Forces 17 181 15 [1,3,8,0,0,0,10,14,13,9,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(732,p 0x430a0d61b356a18b48b5a09a268a41852082902),(244,p 0x430a0d61b316a18b48b5a09a268a41852082902),(244,p 0x10b66b5864c5a889a58841842082102),(487,p 0x739c2d6b1a294a)] ?_
  decide +kernel

theorem step85575 : Forces 17 181 15 [1,3,8,0,0,0,10,0,13,9,14,6,0,0,5,2] [] Required := by
  refine priced 10003 [(349,p 0x86141ac20d58e6a86b5264c41caa678e41872083902),(174,p 0x430a0d60e6ac6b545ca41c99e68a41852082902),(233,p 0x218506b06b565ca41c99e68a41852082902),(349,p 0x42d9ad61321071e5922106),(58,p 0x109ad6884207962108),(407,p 0x39ce1a294a)] ?_
  decide +kernel

theorem step85576 : Forces 17 181 15 [1,3,8,0,0,0,10,0,13,9,0,6,14,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x850734839874d5a862d25ca41c9a278c41852082902),(1,p 0x850734839874d5a862d25ca41c9a268a41852082902)] ?_
  decide +kernel

theorem step85577 : Forces 17 181 15 [1,3,8,0,0,0,10,0,13,9,0,6,0,14,5,2] [] Required := by
  refine priced 20 [(2,p 0x4283586cc5a862d254a41c89e68a41852082902),(1,p 0x6cd6b0c96b51321071e5922106),(3,p 0x5ad621081a294a)] ?_
  decide +kernel

theorem step69139 : Forces 17 181 14 [1,3,8,0,0,0,10,0,13,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step85570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85571⟩, step85572⟩, step85573⟩, True.intro⟩, step85574⟩, True.intro⟩, True.intro⟩, step85575⟩, True.intro⟩, step85576⟩, step85577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69140 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,9,13,6,0,0,5,2] [] Required := by
  refine priced 10000 [(326,p 0x10c2835841ab20d51b64c41caa688e41872083902),(109,p 0x10c2835839ab1ad5195ca41c9a268a41852082902),(217,p 0x10c2835835ab1ad5195ca41c8a268a41852082902),(218,p 0x42d9ad6154c841c79a48841842082102),(326,p 0x10b66b5855121071e5922106),(434,p 0x1ce71321081a294a)] ?_
  decide +kernel

theorem step69141 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,9,0,6,13,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x10a0e690730e9ab5195ca41c9a278c41852082902),(1,p 0x10a0e690730d9ab51954a41c89e58841842082102),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step69142 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,9,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step49823 : Forces 17 181 13 [1,3,8,0,0,0,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69135⟩, step69136⟩, step69137⟩, True.intro⟩, step69138⟩, step69139⟩, True.intro⟩, step69140⟩, True.intro⟩, step69141⟩, step69142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27271 : Forces 17 181 12 [1,3,8,0,0,0,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step49823
  decide +kernel

theorem step10997 : Forces 17 181 11 [1,3,8,0,0,0,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step27271
  decide +kernel

theorem step10998 : Forces 17 181 11 [1,3,8,0,0,0,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(233,p 0x218506b0e9ab5192d282a9a268c41852082902),(465,p 0x218506b0d9ab5192d282a9a268c41852082902),(232,p 0x218506b0d9ab5192d282a9a268a41852082902),(233,p 0x216cd6b0c98b51525282279a48841842082102),(465,p 0x1ce70b5ac79a294a),(232,p 0x39ce1e318c),(233,p 0x1e318c),(233,p 0x318c)] ?_
  decide +kernel

theorem step10999 : Forces 17 181 11 [1,3,8,0,0,0,0,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(347,p 0x218506b0e9ab50d5a4caaaa278c41862083102),(462,p 0x218506b0d9ab50c5a4baa99e68a41852082902),(116,p 0x218506b0d98b50c5a4aaa99e68a41852082902),(115,p 0x109ad68c5ac89e6962108),(58,p 0x109ad68b5ac89e6962108),(116,p 0x20e70b5ac89e6962108),(462,p 0x739c2d6b2279a294a),(116,p 0x79a294a),(578,p 0x1e318c),(116,p 0x39ce)] ?_
  decide +kernel

theorem step11000 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x218506b0735635aa32baa9a278c41852082902),(769,p 0x216cd6b0aa689e6922106)] ?_
  decide +kernel

theorem step11001 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141cd20e61d356a32baa9a278c41852082902),(1,p 0x739c2d6b2689e318c)] ?_
  decide +kernel

theorem step11002 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b2689e6962108)] ?_
  decide +kernel

theorem step3813 : Forces 17 181 10 [1,3,8,0,0,0,0,0,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x74d6b4aa689e6962108)] ?_
  decide +kernel

theorem step3814 : Forces 17 181 10 [1,3,8,0,0,0,0,0,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x42839a41cc3adb2baa9a278c41852082902),(1,p 0x39ce2eaa689e318c)] ?_
  decide +kernel

theorem step3815 : Forces 17 181 10 [1,3,8,0,0,0,0,0,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad2eaa689e6962108)] ?_
  decide +kernel

theorem step3816 : Forces 17 181 10 [1,3,0,8,0,0,0,0,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x86141ac42db2caeaa6394834618830c2),(4,p 0x86141ac42db2baeaa2394834618830c2),(12,p 0x86141ac3adb2baa9a2394834518828c2),(8,p 0x86135ac32caeaa689e294824418820c2),(4,p 0x84d6b4caeaa289e314a1c318818c2),(2,p 0x84d6b4baa9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step3817 : Forces 17 181 10 [1,3,9,8,0,0,0,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d6d95d54d11ca40c51852882942),(769,p 0x216cd6b0caeaa689e314a)] ?_
  decide +kernel

theorem step3818 : Forces 17 181 10 [1,3,0,8,9,0,0,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(130,p 0x430a0d6216d9657549314398834618830c2),(740,p 0x430a0d61d6d95d54c8314398834518828c2),(87,p 0x109ad69965755544731431882c518828c2),(86,p 0x84d6b4caeaa289e318a1c318818c2)] ?_
  decide +kernel

end Pure17L181
