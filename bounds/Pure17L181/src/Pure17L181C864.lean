import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11283 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32cae51cc4cf34618830c2),(4,p 0x430a0d621356a32bae51cc44f34618830c2),(12,p 0x430a0d61d356a32baa49cc44f34518828c2),(8,p 0x4309ad619316a2eaa641cc3cb24418820c2),(4,p 0x109ad6992d6a2a8a239cc3491c318818c2),(2,p 0x109ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step28091 : Forces 17 181 12 [1,3,10,0,0,9,0,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e62678c41862083102),(4,p 0x218506b109ab5195d728e62278c41862083102),(12,p 0x218506b0e9ab5195d524e62278c41852082902),(8,p 0x2184d6b0c98b51755320e61e58841842082102),(4,p 0x84d6b4c96b5154511ce61a2108),(2,p 0x84d6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step28092 : Forces 17 181 12 [1,3,10,11,0,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step28093 : Forces 17 181 12 [1,3,10,0,11,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(235,p 0x10c283588505a8db2b94730939478e41872083902),(118,p 0x10c2835884e5a8db2a94730939478e41862083102),(118,p 0x10c2835884e5a8cb2a94730839478c41862083102),(235,p 0x10c2835874d5a8caea92730839478c41862083102),(1059,p 0xe7389a239ce)] ?_
  decide +kernel

theorem step51097 : Forces 17 181 13 [1,3,10,0,0,9,11,0,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step51098 : Forces 17 181 13 [1,3,10,12,0,9,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step51099 : Forces 17 181 13 [1,3,10,0,12,9,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(426,p 0x86141ac427ad46d92d0714830a41488e41872083902),(212,p 0x86141ac3a6ad4657290714830941478c41862083102),(639,p 0x426b5a2d6b264210)] ?_
  decide +kernel

theorem step106503 : Forces 17 181 16 [1,3,10,0,0,9,11,12,0,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106504 : Forces 17 181 16 [1,3,10,15,0,9,11,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step106505 : Forces 17 181 16 [1,3,10,0,15,9,11,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0x430a0d6213d6a366250312714930a49488e41872083902),(384,p 0x218506b0d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step106506 : Forces 17 181 16 [1,3,10,0,0,9,11,12,15,8,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step106507 : Forces 17 181 16 [1,3,10,0,0,9,11,12,0,8,15,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step106508 : Forces 17 181 16 [1,3,10,0,0,9,11,12,0,8,0,6,15,0,5,2] [] Required := by
  refine priced 9999 [(141,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(70,p 0x42839a41cc4282d46cc4a0624e29262688e41872083902),(564,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(211,p 0x2141cd1ce61b316a2a525025271e58841842082102),(70,p 0x84e734c98b51525281a48841842082102)] ?_
  decide +kernel

theorem step106509 : Forces 17 181 16 [1,3,10,0,0,9,11,12,0,8,0,6,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step86184 : Forces 17 181 15 [1,3,10,0,0,9,11,12,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106504⟩, step106505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106506⟩, True.intro⟩, step106507⟩, True.intro⟩, step106508⟩, step106509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70431 : Forces 17 181 14 [1,3,10,0,0,9,11,12,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step86184
  decide +kernel

theorem step51100 : Forces 17 181 13 [1,3,10,0,0,9,11,12,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step70431
  decide +kernel

theorem step51101 : Forces 17 181 13 [1,3,10,0,0,9,11,0,12,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step51102 : Forces 17 181 13 [1,3,10,0,0,9,11,0,0,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step51103 : Forces 17 181 13 [1,3,10,0,0,9,11,0,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10002 [(18,p 0x85073483988505a90b66a0e31062a88e41872083902),(806,p 0x850734839874d5a8cae520e25062278c41852082902),(144,p 0x85073483986cd5a8caa520e25061e58841842082102),(107,p 0x41ce325ad455121071a2108)] ?_
  decide +kernel

theorem step51104 : Forces 17 181 13 [1,3,10,0,0,9,11,0,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step28094 : Forces 17 181 12 [1,3,10,0,0,9,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51098⟩, step51099⟩, True.intro⟩, True.intro⟩, step51100⟩, step51101⟩, True.intro⟩, step51102⟩, True.intro⟩, step51103⟩, step51104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51105 : Forces 17 181 13 [1,3,10,0,0,9,0,11,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step51106 : Forces 17 181 13 [1,3,10,12,0,9,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step51107 : Forces 17 181 13 [1,3,10,0,12,9,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x86141ac4272d464c4a0b94730939478c41862083102),(193,p 0x86141ac4272d464c4a0a94730939478c41862083102),(192,p 0x86141ac426ad464c4a0a94730939478c41862083102),(192,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step106510 : Forces 17 181 16 [1,3,10,0,0,9,12,11,0,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106511 : Forces 17 181 16 [1,3,10,15,0,9,12,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step106512 : Forces 17 181 16 [1,3,10,0,15,9,12,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0x430a0d6213d6a366250312714930a49488e41872083902),(384,p 0x218506b0d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step106513 : Forces 17 181 16 [1,3,10,0,0,9,12,11,15,8,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step106514 : Forces 17 181 16 [1,3,10,0,0,9,12,11,0,8,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106515 : Forces 17 181 16 [1,3,10,0,0,9,12,11,0,8,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step134092 : Forces 17 181 17 [1,3,10,0,0,9,12,11,0,8,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134093 : Forces 17 181 17 [1,3,10,16,0,9,12,11,0,8,0,6,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x1b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step159013 : Forces 17 181 18 [1,3,10,0,16,9,12,11,0,8,0,6,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159014 : Forces 17 181 18 [1,3,10,17,16,9,12,11,0,8,0,6,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step159015 : Forces 17 181 18 [1,3,10,0,16,9,12,11,17,8,0,6,0,15,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step159016 : Forces 17 181 18 [1,3,10,0,16,9,12,11,0,8,17,6,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step159017 : Forces 17 181 18 [1,3,10,0,16,9,12,11,0,8,0,6,17,15,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step134094 : Forces 17 181 17 [1,3,10,0,16,9,12,11,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step159013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159015⟩, True.intro⟩, step159016⟩, True.intro⟩, step159017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134095 : Forces 17 181 17 [1,3,10,0,0,9,12,11,16,8,0,6,0,15,5,2] [] Required := by
  refine priced 10001 [(286,p 0x42835874d5a862d231682278c41862083102),(571,p 0x4283586cd5a862d22d682268a41852082902),(572,p 0x366b5864b5a86922106)] ?_
  decide +kernel

theorem step134096 : Forces 17 181 17 [1,3,10,0,0,9,12,11,0,8,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step134097 : Forces 17 181 17 [1,3,10,0,0,9,12,11,0,8,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106516 : Forces 17 181 16 [1,3,10,0,0,9,12,11,0,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step134092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134093⟩, step134094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134095⟩, True.intro⟩, step134096⟩, True.intro⟩, step134097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86185 : Forces 17 181 15 [1,3,10,0,0,9,12,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106511⟩, step106512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106513⟩, True.intro⟩, step106514⟩, True.intro⟩, step106515⟩, step106516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70432 : Forces 17 181 14 [1,3,10,0,0,9,12,11,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step86185
  decide +kernel

theorem step51108 : Forces 17 181 13 [1,3,10,0,0,9,12,11,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step70432
  decide +kernel

theorem step51109 : Forces 17 181 13 [1,3,10,0,0,9,0,11,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step51110 : Forces 17 181 13 [1,3,10,0,0,9,0,11,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step51111 : Forces 17 181 13 [1,3,10,0,0,9,0,11,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x850734839874d5a8c96941524e62278c41852082902),(1,p 0x850734839874d5a8c96941524e62268a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step106517 : Forces 17 181 16 [1,3,10,0,0,9,0,11,0,8,0,6,0,12,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step106518 : Forces 17 181 16 [1,3,10,15,0,9,0,11,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step106519 : Forces 17 181 16 [1,3,10,0,15,9,0,11,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 9998 [(513,p 0x2141ac4272d464c4a0a94730839478c41862083102),(256,p 0x2141ac3a6ad464c4a0a94730839478c41862083102),(769,p 0x94a439ce)] ?_
  decide +kernel

theorem step134098 : Forces 17 181 17 [1,3,10,0,0,9,15,11,0,8,0,6,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134099 : Forces 17 181 17 [1,3,10,16,0,9,15,11,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step172865 : Forces 17 181 19 [1,3,10,0,16,9,15,11,0,8,0,6,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step172866 : Forces 17 181 19 [1,3,10,18,16,9,15,11,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(714,p 0x42835874d5a8c96940a49c4a4c),(715,p 0xe9ad619316a2a5250)] ?_
  decide +kernel

theorem step172867 : Forces 17 181 19 [1,3,10,0,16,9,15,11,18,8,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step172868 : Forces 17 181 19 [1,3,10,0,16,9,15,11,0,8,18,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step172869 : Forces 17 181 19 [1,3,10,0,16,9,15,11,0,8,0,6,18,12,5,2] [] Required := by
  refine collision 5 8 12 15 35 ?_
  decide +kernel

theorem step159018 : Forces 17 181 18 [1,3,10,0,16,9,15,11,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step172865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172867⟩, True.intro⟩, step172868⟩, True.intro⟩, step172869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134100 : Forces 17 181 17 [1,3,10,0,16,9,15,11,0,8,0,6,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step159018
  decide +kernel

theorem step134101 : Forces 17 181 17 [1,3,10,0,0,9,15,11,16,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step134102 : Forces 17 181 17 [1,3,10,0,0,9,15,11,0,8,16,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step134103 : Forces 17 181 17 [1,3,10,0,0,9,15,11,0,8,0,6,16,12,5,2] [] Required := by
  refine collision 5 8 12 16 35 ?_
  decide +kernel

theorem step106520 : Forces 17 181 16 [1,3,10,0,0,9,15,11,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step134098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134099⟩, step134100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134101⟩, True.intro⟩, step134102⟩, True.intro⟩, step134103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134104 : Forces 17 181 17 [1,3,10,0,0,9,0,11,15,8,0,6,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e62678c41862083102),(4,p 0x2141ac426ad4316916b41728e62278c41862083102),(12,p 0x2141ac3a6ad4316916b41524e62278c41852082902),(8,p 0x109ad619316a16b49320e61e58841842082102),(4,p 0xd6b4c96b5111ce61a2108),(2,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step134105 : Forces 17 181 17 [1,3,10,16,0,9,0,11,15,8,0,6,0,12,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step134106 : Forces 17 181 17 [1,3,10,0,16,9,0,11,15,8,0,6,0,12,5,2] [] Required := by
  refine priced 9999 [(465,p 0x10a0d61d356a18b48c5a0a94730839468c41862083102),(465,p 0x10a0d61b356a18b48b5a0a92730839468a41852082902),(233,p 0x35ad325ad44473982108),(465,p 0x39ce)] ?_
  decide +kernel

theorem step172870 : Forces 17 181 19 [1,3,10,0,0,9,16,11,15,8,0,6,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step172871 : Forces 17 181 19 [1,3,10,18,0,9,16,11,15,8,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x3a6b5864b5a8314a),(3334,p 0x294a)] ?_
  decide +kernel

theorem step172872 : Forces 17 181 19 [1,3,10,0,18,9,16,11,15,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step172873 : Forces 17 181 19 [1,3,10,0,0,9,16,11,15,8,18,6,0,12,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step172874 : Forces 17 181 19 [1,3,10,0,0,9,16,11,15,8,0,6,18,12,5,2] [] Required := by
  refine collision 5 8 11 14 36 ?_
  decide +kernel

theorem step159019 : Forces 17 181 18 [1,3,10,0,0,9,16,11,15,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step172870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172871⟩, step172872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172873⟩, True.intro⟩, step172874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134107 : Forces 17 181 17 [1,3,10,0,0,9,16,11,15,8,0,6,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step159019
  decide +kernel

theorem step134108 : Forces 17 181 17 [1,3,10,0,0,9,0,11,15,8,16,6,0,12,5,2] [] Required := by
  refine priced 10004 [(667,p 0x4283583dab1ad51528e62268c41862083102),(333,p 0xe9ad61120e61a48841842082102),(667,p 0x1ad6911ce61a2108)] ?_
  decide +kernel

theorem step134109 : Forces 17 181 17 [1,3,10,0,0,9,0,11,15,8,0,6,16,12,5,2] [] Required := by
  refine collision 7 10 11 14 34 ?_
  decide +kernel

theorem step106521 : Forces 17 181 16 [1,3,10,0,0,9,0,11,15,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step134104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134105⟩, step134106⟩, True.intro⟩, step134107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134108⟩, True.intro⟩, step134109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106522 : Forces 17 181 16 [1,3,10,0,0,9,0,11,0,8,15,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step106523 : Forces 17 181 16 [1,3,10,0,0,9,0,11,0,8,0,6,15,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step86186 : Forces 17 181 15 [1,3,10,0,0,9,0,11,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step106517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106518⟩, step106519⟩, True.intro⟩, step106520⟩, True.intro⟩, step106521⟩, True.intro⟩, step106522⟩, True.intro⟩, step106523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70433 : Forces 17 181 14 [1,3,10,0,0,9,0,11,0,8,0,6,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step86186
  decide +kernel

theorem step51112 : Forces 17 181 13 [1,3,10,0,0,9,0,11,0,8,0,6,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step70433
  decide +kernel

theorem step28095 : Forces 17 181 12 [1,3,10,0,0,9,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51106⟩, step51107⟩, True.intro⟩, step51108⟩, True.intro⟩, step51109⟩, True.intro⟩, step51110⟩, True.intro⟩, step51111⟩, step51112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51113 : Forces 17 181 13 [1,3,10,0,0,9,0,0,11,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step51114 : Forces 17 181 13 [1,3,10,12,0,9,0,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step51115 : Forces 17 181 13 [1,3,10,0,12,9,0,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(393,p 0x86141ac4272d4356932a94730939478c41862083102),(337,p 0x86141ac366ad431692ea94730939478c41862083102),(113,p 0x216cd6b0c96b5114473982108),(112,p 0x84d6b4c96b5114473982108),(112,p 0x2135ad16b5913c73982108),(169,p 0x84d6b45ad644739c2108),(112,p 0x426b5a2d6b2239ce)] ?_
  decide +kernel

theorem step106524 : Forces 17 181 16 [1,3,10,0,0,9,12,0,11,8,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step106525 : Forces 17 181 16 [1,3,10,15,0,9,12,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step106526 : Forces 17 181 16 [1,3,10,0,15,9,12,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 303 [(8,p 0x430a0d621416a1ab499310716830a41488e41872083902),(1,p 0x430a0d621416a1ab499310714830a41478e41872083902),(4,p 0x430a0d61b356a18b497290714830841478c41862083102),(11,p 0x430a0d61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step106527 : Forces 17 181 16 [1,3,10,0,0,9,12,15,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0e9ab50c5a462d02d672278c41862083102),(2,p 0x10c283586cd5a862d22d682268a41852082902),(1,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step106528 : Forces 17 181 16 [1,3,10,0,0,9,12,0,11,8,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106529 : Forces 17 181 16 [1,3,10,0,0,9,12,0,11,8,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step134110 : Forces 17 181 17 [1,3,10,0,0,9,12,0,11,8,0,6,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e29062678c41862083102),(4,p 0x2141ac426ad431692e5a0e29062278c41862083102),(12,p 0x2141ac3a6ad431692e520e25062278c41852082902),(8,p 0x2135ac3262d42d692a4a0e21061e58841842082102),(4,p 0xd6b4c96b51121071a2108),(2,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step134111 : Forces 17 181 17 [1,3,10,16,0,9,12,0,11,8,0,6,0,15,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d61b356a18b495290712830f1ca40c51852882942),(1429,p 0x1b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step134112 : Forces 17 181 17 [1,3,10,0,16,9,12,0,11,8,0,6,0,15,5,2] [] Required := by
  refine priced 9997 [(545,p 0x10a0d61d356a18b499290714830841478c41862083102),(182,p 0x10a0d61b356a18b497290714830841468c41852082902),(182,p 0x1b35ac325ad44c841c2108),(909,p 0x1b35ac18b5884202108)] ?_
  decide +kernel

theorem step134113 : Forces 17 181 17 [1,3,10,0,0,9,12,16,11,8,0,6,0,15,5,2] [] Required := by
  refine priced 10001 [(286,p 0x42835874d5a862d231682278c41862083102),(571,p 0x4283586cd5a862d22d682268a41852082902),(572,p 0x366b5864b5a86922106)] ?_
  decide +kernel

theorem step134114 : Forces 17 181 17 [1,3,10,0,0,9,12,0,11,8,16,6,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step134115 : Forces 17 181 17 [1,3,10,0,0,9,12,0,11,8,0,6,16,15,5,2] [] Required := by
  refine collision 11 13 13 16 22 ?_
  decide +kernel

theorem step106530 : Forces 17 181 16 [1,3,10,0,0,9,12,0,11,8,0,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step134110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134111⟩, step134112⟩, True.intro⟩, True.intro⟩, step134113⟩, True.intro⟩, True.intro⟩, step134114⟩, True.intro⟩, step134115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86187 : Forces 17 181 15 [1,3,10,0,0,9,12,0,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106525⟩, step106526⟩, True.intro⟩, True.intro⟩, step106527⟩, True.intro⟩, True.intro⟩, step106528⟩, True.intro⟩, step106529⟩, step106530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70434 : Forces 17 181 14 [1,3,10,0,0,9,12,0,11,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step86187
  decide +kernel

theorem step51116 : Forces 17 181 13 [1,3,10,0,0,9,12,0,11,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step70434
  decide +kernel

theorem step51117 : Forces 17 181 13 [1,3,10,0,0,9,0,12,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step51118 : Forces 17 181 13 [1,3,10,0,0,9,0,0,11,8,12,6,0,0,5,2] [] Required := by
  refine priced 10000 [(103,p 0x86141ac20d5906a86b526592ce62678e41872083902),(512,p 0x86141ac20d58d6a86b5265728e62278c41862083102),(308,p 0x10b66b584d11ce61a48841842082102),(308,p 0x426b5a4511ce61a2108),(154,p 0x109ad6911ce7162108)] ?_
  decide +kernel

theorem step51119 : Forces 17 181 13 [1,3,10,0,0,9,0,0,11,8,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0x850734839884d5a86ad265528e62678c41862083102),(141,p 0x850734839874d5a862d25d528e62278c41852082902),(422,p 0x850734839874d5a862d25d524e62278c41852082902),(141,p 0x850734839874d5a862d255524e62268a41852082902),(141,p 0x85073483986cd5a862d255524e61e58841842082102),(141,p 0x39ce)] ?_
  decide +kernel

theorem step51120 : Forces 17 181 13 [1,3,10,0,0,9,0,0,11,8,0,6,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step28096 : Forces 17 181 12 [1,3,10,0,0,9,0,0,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51114⟩, step51115⟩, True.intro⟩, step51116⟩, step51117⟩, True.intro⟩, True.intro⟩, step51118⟩, True.intro⟩, step51119⟩, step51120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28097 : Forces 17 181 12 [1,3,10,0,0,9,0,0,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x10c2835841ab20d51b65930e62678e41872083902),(151,p 0x10c2835841ab1ad51965728e62278c41862083102),(379,p 0x10c2835841ab1ad5195d728e62278c41862083102),(76,p 0x42d9ad6174d11ce61a48841842082102),(75,p 0x109ad6954511ce6162108),(303,p 0x426b5a4d11ce7162108)] ?_
  decide +kernel

theorem step28098 : Forces 17 181 12 [1,3,10,0,0,9,0,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 204 [(1,p 0x10a0e6907310a0b51b6d92ce62688e41872083902),(14,p 0x10a0e690730e9ab5195d524e62278c41852082902),(4,p 0x10a0e690730e9ab51955524e62268a41842082102),(1,p 0x10a0e690730d9ab51755320e61e58841842082102),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step28099 : Forces 17 181 12 [1,3,10,0,0,9,0,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step11284 : Forces 17 181 11 [1,3,10,0,0,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28092⟩, step28093⟩, True.intro⟩, step28094⟩, step28095⟩, step28096⟩, True.intro⟩, step28097⟩, True.intro⟩, step28098⟩, step28099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28100 : Forces 17 181 12 [1,3,0,10,0,9,0,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e626394834618830c2),(4,p 0x218506b109ab5195d728e622394834618830c2),(12,p 0x218506b0e9ab5195d524e622394834518828c2),(8,p 0x2184d6b0c98b51755320e61e294824418820c2),(4,p 0x2135ad325ad4551447398314a1c318818c2),(2,p 0x2135ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step28101 : Forces 17 181 12 [1,3,11,10,0,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step28102 : Forces 17 181 12 [1,3,0,10,11,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(67,p 0x10c2835884d5a8cb2b94730939441c83c718838c2),(134,p 0x10c2835884d5a8cb2b94730939439c834618830c2),(67,p 0x10c2835884d5a8caeb94730939439c834618830c2),(336,p 0x10c2835884d5a8caeb94730839439c834618830c2),(67,p 0x10c2835874d5a8caea94730839439c834618830c2),(67,p 0x10c2835874d5a8caea92730839439c834518828c2),(67,p 0x10c2835864c5a8caea92730839439c834518828c2),(135,p 0x109ad68b5ac9a239ce1c318818c2)] ?_
  decide +kernel

theorem step51121 : Forces 17 181 13 [1,3,0,10,0,9,11,0,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e290626394834618830c2),(4,p 0x10c2835884d5a8cae5a0e290622394834618830c2),(12,p 0x10c2835874d5a8cae520e250622394834518828c2),(8,p 0x10c26b5864c5a8baa4a0e21061e294824418820c2),(4,p 0x84d6b4c96b51544841c314a1c318818c2),(2,p 0x84d6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51122 : Forces 17 181 13 [1,3,12,10,0,9,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step51123 : Forces 17 181 13 [1,3,0,10,12,9,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x86141ac4282d46d9310716830941442083c718838c2),(41,p 0x430a0d621396a32c96838a4184a0a34618830c2),(16,p 0x430a0d621396a32c96838a418420a34618830c2),(106,p 0x430a0d621396a32c94838a418420a34618830c2),(58,p 0x430a0d621356a32c94838a418420a34618830c2),(90,p 0x430a0d61f356a32c94838a418420a34618830c2),(16,p 0x430a0d61f356a32c94838a418420a34518828c2),(344,p 0x430a0d61b316a32a948389418420a2c518828c2),(24,p 0x218506b0d98b51954a41c4a0c2c418820c2),(115,p 0x10b66b5864b5a8aa6420e24318818c2),(24,p 0x109ad68c5acaa2420e24318818c2),(33,p 0x109ad68c5acaa2420e1c318818c2),(25,p 0x20e70c5ac9a2420e1c318818c2),(90,p 0x839c2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step51124 : Forces 17 181 13 [1,3,0,10,0,9,11,12,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step51125 : Forces 17 181 13 [1,3,0,10,0,9,11,0,12,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step51126 : Forces 17 181 13 [1,3,0,10,0,9,11,0,0,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step51127 : Forces 17 181 13 [1,3,0,10,0,9,11,0,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10003 [(96,p 0x85073483988505a8db25a0e290622394834618830c2),(769,p 0x850734839874d5a8cae520e250622394834518828c2),(97,p 0x85073483986cd5a8aaa4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step70435 : Forces 17 181 14 [1,3,0,10,0,9,11,0,0,8,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70436 : Forces 17 181 14 [1,3,13,10,0,9,11,0,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step70437 : Forces 17 181 14 [1,3,0,10,13,9,11,0,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step70438 : Forces 17 181 14 [1,3,0,10,0,9,11,13,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 10004 [(109,p 0x2141ac4282d46cc4a0624e2d262641483c718838c2),(543,p 0x2141ac3a6ad464b4a0524e292622394834518828c2),(109,p 0x2141ac3a6ad464b4a0524e29262239482c518828c2),(326,p 0x74d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step70439 : Forces 17 181 14 [1,3,0,10,0,9,11,0,13,8,0,6,0,12,5,2] [] Required := by
  refine priced 10001 [(131,p 0x2141ac4282d4356932620e2d062641483c718838c2),(140,p 0x2141ac3a6ad4316932520e290622394834618830c2),(429,p 0x2141ac366ad431692e520e29061e39482c518828c2),(159,p 0x2141ac366ad431692a520e25061e39482c518828c2),(177,p 0x6cd6b0c98b51321071a294824418820c2)] ?_
  decide +kernel

theorem step70440 : Forces 17 181 14 [1,3,0,10,0,9,11,0,0,8,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step70441 : Forces 17 181 14 [1,3,0,10,0,9,11,0,0,8,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step51128 : Forces 17 181 13 [1,3,0,10,0,9,11,0,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step70435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70436⟩, True.intro⟩, step70437⟩, True.intro⟩, True.intro⟩, step70438⟩, step70439⟩, True.intro⟩, step70440⟩, True.intro⟩, step70441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28103 : Forces 17 181 12 [1,3,0,10,0,9,11,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51122⟩, True.intro⟩, step51123⟩, True.intro⟩, True.intro⟩, step51124⟩, step51125⟩, True.intro⟩, step51126⟩, True.intro⟩, step51127⟩, step51128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28104 : Forces 17 181 12 [1,3,0,10,0,9,0,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(46,p 0x10c2835884e5a8c98941728e622414834618830c2),(139,p 0x10c2835884d5a8c98941528e622414834618830c2),(46,p 0x10c2835884d5a8c98941528e622394834618830c2),(417,p 0x10c283587cd5a8c98941528e622394834618830c2),(139,p 0x10c283586cc5a8c94941524e61e314824418820c2),(232,p 0x10ba6b5864c5a8a94941120e61a294824418820c2),(416,p 0xe73839ce)] ?_
  decide +kernel

theorem step28105 : Forces 17 181 12 [1,3,0,10,0,9,0,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(160,p 0x10c2835884e5a86ad265728e622394834618830c2),(399,p 0x10c2835874d5a862d265528e622394834618830c2),(100,p 0x10c283586cc5a862d255524e61e31482c518828c2),(379,p 0x10c2735864c5a862d255320e61e314824418820c2),(20,p 0x216cd6b0c98b513447398314a24418820c2)] ?_
  decide +kernel

theorem step28106 : Forces 17 181 12 [1,3,0,10,0,9,0,0,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 119 [(2,p 0x10c2835841ab20d51b65930e62641483c718838c2),(2,p 0x10c2835841ab1cd51965928e622394834618830c2),(2,p 0x10c2835841ab1ad51965728e622394834618830c2),(2,p 0x10c2835841ab1ad5195d728e622394834618830c2),(5,p 0x109ad69344739c294a1c318818c2)] ?_
  decide +kernel

theorem step28107 : Forces 17 181 12 [1,3,0,10,0,9,0,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10001 [(60,p 0x10a0e690730e9ab51b65528e622394834518828c2),(787,p 0x10a0e690730e9ab5195d524e622394834518828c2),(60,p 0x10a0e690730e9ab5195d524e61e31482c418820c2),(24,p 0x10a0e690730d9ab51755320e61e294824418820c2),(24,p 0x10a0e690730d9ab51755320e61a294824418820c2),(35,p 0x850734c98b51755320e61a294824418820c2),(48,p 0x2141cd3262d4553448398294a24418820c2),(108,p 0xb5ac9a239ce1c318818c2)] ?_
  decide +kernel

theorem step51129 : Forces 17 181 13 [1,3,0,10,0,9,0,0,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step51130 : Forces 17 181 13 [1,3,12,10,0,9,0,0,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step51131 : Forces 17 181 13 [1,3,0,10,12,9,0,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10004 [(217,p 0x42835884d5a8cb2b94730939439c834618830c2),(653,p 0x42835874d5a8caea92730839439c834518828c2),(144,p 0x192d6a2a9a239cc24418820c2)] ?_
  decide +kernel

theorem step70442 : Forces 17 181 14 [1,3,0,10,0,9,12,0,0,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step70443 : Forces 17 181 14 [1,3,13,10,0,9,12,0,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step70444 : Forces 17 181 14 [1,3,0,10,13,9,12,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4282d46d9310716830941442083c718838c2),(41,p 0x10a0d621396a32c96838a4184a0a34618830c2),(16,p 0x10a0d621396a32c96838a418420a34618830c2),(106,p 0x10a0d621396a32c94838a418420a34618830c2),(58,p 0x10a0d621356a32c94838a418420a34618830c2),(90,p 0x10a0d61f356a32c94838a418420a34618830c2),(16,p 0x10a0d61f356a32c94838a418420a34518828c2),(344,p 0x10a0d61b316a32a948389418420a2c518828c2),(24,p 0x8506b0d98b51954a41c4a0c2c418820c2),(115,p 0x366b5864b5a8aa6420e24318818c2),(24,p 0x1ad68c5acaa2420e24318818c2),(33,p 0x1ad68c5acaa2420e1c318818c2),(25,p 0xc5ac9a2420e1c318818c2),(90,p 0x2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step86188 : Forces 17 181 15 [1,3,0,10,0,9,12,13,0,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86189 : Forces 17 181 15 [1,3,14,10,0,9,12,13,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86190 : Forces 17 181 15 [1,3,0,10,14,9,12,13,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86191 : Forces 17 181 15 [1,3,0,10,0,9,12,13,14,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(217,p 0x42835874d5a862d2316822394834618830c2),(544,p 0x42835874d5a862d2316822394834518828c2),(109,p 0x2141ac3662d431691e314824418820c2),(217,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86192 : Forces 17 181 15 [1,3,0,10,0,9,12,13,0,8,14,6,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a0624e292622414834618830c2),(666,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86193 : Forces 17 181 15 [1,3,0,10,0,9,12,13,0,8,0,6,14,11,5,2] [] Required := by
  refine collision 6 8 12 14 25 ?_
  decide +kernel

theorem step70445 : Forces 17 181 14 [1,3,0,10,0,9,12,13,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86189⟩, True.intro⟩, step86190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86191⟩, True.intro⟩, step86192⟩, True.intro⟩, step86193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70446 : Forces 17 181 14 [1,3,0,10,0,9,12,0,13,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step70447 : Forces 17 181 14 [1,3,0,10,0,9,12,0,0,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step70448 : Forces 17 181 14 [1,3,0,10,0,9,12,0,0,8,0,6,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step51132 : Forces 17 181 13 [1,3,0,10,0,9,12,0,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70443⟩, True.intro⟩, step70444⟩, True.intro⟩, True.intro⟩, step70445⟩, step70446⟩, True.intro⟩, step70447⟩, True.intro⟩, step70448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51133 : Forces 17 181 13 [1,3,0,10,0,9,0,12,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(143,p 0x42835884e5a8c98941728e622414834618830c2),(428,p 0x4283587cd5a8c98941528e622394834618830c2),(143,p 0x42835874d5a8c98941528e622394834518828c2),(143,p 0x42735864c5a8a94941320e61a294824418820c2),(143,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step51134 : Forces 17 181 13 [1,3,0,10,0,9,0,0,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x4283587cd5a862d265528e622394834618830c2),(555,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step51135 : Forces 17 181 13 [1,3,0,10,0,9,0,0,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step51136 : Forces 17 181 13 [1,3,0,10,0,9,0,0,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step28108 : Forces 17 181 12 [1,3,0,10,0,9,0,0,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step51129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51130⟩, True.intro⟩, step51131⟩, True.intro⟩, step51132⟩, step51133⟩, step51134⟩, True.intro⟩, step51135⟩, True.intro⟩, step51136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11285 : Forces 17 181 11 [1,3,0,10,0,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28101⟩, True.intro⟩, step28102⟩, True.intro⟩, step28103⟩, step28104⟩, step28105⟩, True.intro⟩, step28106⟩, True.intro⟩, step28107⟩, step28108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11286 : Forces 17 181 11 [1,3,0,0,10,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0x218506b109eb51b65728e61472913c718838c2),(340,p 0x218506b109cb51965528e612728f34618830c2),(228,p 0x218506b0e9ab5195d528e612728f34618830c2),(38,p 0x426b5a64b5a8aa288e73091c318818c2),(75,p 0x426b5a2d6b2a89e39cc1c318818c2),(190,p 0x109ad68b5ac9a239ce1c318818c2),(75,p 0xe7384210)] ?_
  decide +kernel

end Pure17L181
