import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28118 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step51169 : Forces 17 181 13 [1,3,11,0,0,9,0,10,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step51170 : Forces 17 181 13 [1,3,11,12,0,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step51171 : Forces 17 181 13 [1,3,11,0,12,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x86141ac4272d464c4a0b94730939478c41862083102),(193,p 0x86141ac4272d464c4a0a94730939478c41862083102),(192,p 0x86141ac426ad464c4a0a94730939478c41862083102),(192,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step70491 : Forces 17 181 14 [1,3,11,0,0,9,12,10,0,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70492 : Forces 17 181 14 [1,3,11,13,0,9,12,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70493 : Forces 17 181 14 [1,3,11,0,13,9,12,10,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step70494 : Forces 17 181 14 [1,3,11,0,0,9,12,10,13,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step70495 : Forces 17 181 14 [1,3,11,0,0,9,12,10,0,8,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step70496 : Forces 17 181 14 [1,3,11,0,0,9,12,10,0,8,0,6,13,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x42839a41cc426ad464c4a0524e29262278c41862083102),(454,p 0x42839a41cc3a6ad464a4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step134116 : Forces 17 181 17 [1,3,11,0,0,9,12,10,0,8,0,6,0,13,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134117 : Forces 17 181 17 [1,3,11,16,0,9,12,10,0,8,0,6,0,13,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step159020 : Forces 17 181 18 [1,3,11,0,16,9,12,10,0,8,0,6,0,13,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159021 : Forces 17 181 18 [1,3,11,17,16,9,12,10,0,8,0,6,0,13,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step159022 : Forces 17 181 18 [1,3,11,0,16,9,12,10,17,8,0,6,0,13,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step159023 : Forces 17 181 18 [1,3,11,0,16,9,12,10,0,8,17,6,0,13,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step159024 : Forces 17 181 18 [1,3,11,0,16,9,12,10,0,8,0,6,17,13,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step134118 : Forces 17 181 17 [1,3,11,0,16,9,12,10,0,8,0,6,0,13,5,2] [] Required := by
  refine splitGap ?_ step159020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159022⟩, True.intro⟩, step159023⟩, True.intro⟩, step159024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134119 : Forces 17 181 17 [1,3,11,0,0,9,12,10,16,8,0,6,0,13,5,2] [] Required := by
  refine priced 10001 [(286,p 0x42835874d5a862d231682278c41862083102),(571,p 0x4283586cd5a862d22d682268a41852082902),(572,p 0x366b5864b5a86922106)] ?_
  decide +kernel

theorem step134120 : Forces 17 181 17 [1,3,11,0,0,9,12,10,0,8,16,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step134121 : Forces 17 181 17 [1,3,11,0,0,9,12,10,0,8,0,6,16,13,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step106531 : Forces 17 181 16 [1,3,11,0,0,9,12,10,0,8,0,6,0,13,5,2] [] Required := by
  refine splitGap ?_ step134116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134117⟩, step134118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134119⟩, True.intro⟩, step134120⟩, True.intro⟩, step134121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86224 : Forces 17 181 15 [1,3,11,0,0,9,12,10,0,8,0,6,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step106531
  decide +kernel

theorem step70497 : Forces 17 181 14 [1,3,11,0,0,9,12,10,0,8,0,6,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step86224
  decide +kernel

theorem step51172 : Forces 17 181 13 [1,3,11,0,0,9,12,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70492⟩, step70493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70494⟩, True.intro⟩, step70495⟩, True.intro⟩, step70496⟩, step70497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51173 : Forces 17 181 13 [1,3,11,0,0,9,0,10,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step51174 : Forces 17 181 13 [1,3,11,0,0,9,0,10,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step51175 : Forces 17 181 13 [1,3,11,0,0,9,0,10,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x850734839874d5a8c96941524e62278c41852082902),(1,p 0x850734839874d5a8c96941524e62268a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step70498 : Forces 17 181 14 [1,3,11,0,0,9,0,10,0,8,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step70499 : Forces 17 181 14 [1,3,11,13,0,9,0,10,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step70500 : Forces 17 181 14 [1,3,11,0,13,9,0,10,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a94730939478c41862083102),(1,p 0x39ce)] ?_
  decide +kernel

theorem step134122 : Forces 17 181 17 [1,3,11,0,0,9,13,10,0,8,0,6,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134123 : Forces 17 181 17 [1,3,11,16,0,9,13,10,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(204,p 0x10a0d61d356a32525029271293111ca40c51862883142),(408,p 0x109ed619316a2a52503c62902946),(1633,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step172875 : Forces 17 181 19 [1,3,11,0,16,9,13,10,0,8,0,6,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step172876 : Forces 17 181 19 [1,3,11,18,16,9,13,10,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 1 4 5 8 32 ?_
  decide +kernel

theorem step177880 : Forces 17 181 21 [1,3,11,0,16,9,13,10,18,8,0,6,0,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step177881 : Forces 17 181 21 [1,3,11,20,16,9,13,10,18,8,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 7 10 36 ?_
  decide +kernel

theorem step177882 : Forces 17 181 21 [1,3,11,0,16,9,13,10,18,8,20,6,0,12,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step177883 : Forces 17 181 21 [1,3,11,0,16,9,13,10,18,8,0,6,20,12,5,2] [] Required := by
  refine collision 5 8 12 14 32 ?_
  decide +kernel

theorem step177044 : Forces 17 181 20 [1,3,11,0,16,9,13,10,18,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step177880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177882⟩, True.intro⟩, step177883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172877 : Forces 17 181 19 [1,3,11,0,16,9,13,10,18,8,0,6,0,12,5,2] [] Required := by
  refine advance 13 16 ?_ step177044
  decide +kernel

theorem step172878 : Forces 17 181 19 [1,3,11,0,16,9,13,10,0,8,18,6,0,12,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step172879 : Forces 17 181 19 [1,3,11,0,16,9,13,10,0,8,0,6,18,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step159025 : Forces 17 181 18 [1,3,11,0,16,9,13,10,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step172875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172877⟩, True.intro⟩, step172878⟩, True.intro⟩, step172879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134124 : Forces 17 181 17 [1,3,11,0,16,9,13,10,0,8,0,6,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step159025
  decide +kernel

theorem step134125 : Forces 17 181 17 [1,3,11,0,0,9,13,10,16,8,0,6,0,12,5,2] [] Required := by
  refine priced 33 [(3,p 0x4283586cc5a862d22d682268a41852082902),(1,p 0xe9ad619316a1a48841842082102),(1,p 0xd9ad6192d6a1a2108),(1,p 0x6b5a316b1a2108)] ?_
  decide +kernel

theorem step134126 : Forces 17 181 17 [1,3,11,0,0,9,13,10,0,8,16,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134127 : Forces 17 181 17 [1,3,11,0,0,9,13,10,0,8,0,6,16,12,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106532 : Forces 17 181 16 [1,3,11,0,0,9,13,10,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step134122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134123⟩, step134124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134125⟩, True.intro⟩, step134126⟩, True.intro⟩, step134127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86225 : Forces 17 181 15 [1,3,11,0,0,9,13,10,0,8,0,6,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step106532
  decide +kernel

theorem step70501 : Forces 17 181 14 [1,3,11,0,0,9,13,10,0,8,0,6,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step86225
  decide +kernel

theorem step70502 : Forces 17 181 14 [1,3,11,0,0,9,0,10,13,8,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(645,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(323,p 0x109cd619316a16b49320e61a58841842082102),(322,p 0x6cd6b0c96b5111ce61a2108),(323,p 0x35ad16b5911ce61a2108)] ?_
  decide +kernel

theorem step70503 : Forces 17 181 14 [1,3,11,0,0,9,0,10,0,8,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step70504 : Forces 17 181 14 [1,3,11,0,0,9,0,10,0,8,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step51176 : Forces 17 181 13 [1,3,11,0,0,9,0,10,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step70498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70499⟩, step70500⟩, True.intro⟩, step70501⟩, True.intro⟩, step70502⟩, True.intro⟩, step70503⟩, True.intro⟩, step70504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28119 : Forces 17 181 12 [1,3,11,0,0,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51170⟩, step51171⟩, True.intro⟩, step51172⟩, True.intro⟩, step51173⟩, True.intro⟩, step51174⟩, True.intro⟩, step51175⟩, step51176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28120 : Forces 17 181 12 [1,3,0,11,0,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(46,p 0x10c2835884e5a8c98941728e622414834618830c2),(139,p 0x10c2835884d5a8c98941528e622414834618830c2),(46,p 0x10c2835884d5a8c98941528e622394834618830c2),(417,p 0x10c283587cd5a8c98941528e622394834618830c2),(139,p 0x10c283586cc5a8c94941524e61e314824418820c2),(232,p 0x10ba6b5864c5a8a94941120e61a294824418820c2),(416,p 0xe73839ce)] ?_
  decide +kernel

theorem step28121 : Forces 17 181 12 [1,3,0,0,11,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10c2835884d5a8c98941528e612728f34618830c2),(1,p 0x1ce70739c18c6)] ?_
  decide +kernel

theorem step51177 : Forces 17 181 13 [1,3,0,0,0,9,11,10,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70505 : Forces 17 181 14 [1,3,12,0,0,9,11,10,0,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70506 : Forces 17 181 14 [1,3,12,13,0,9,11,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70507 : Forces 17 181 14 [1,3,12,0,13,9,11,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70508 : Forces 17 181 14 [1,3,12,0,0,9,11,10,13,8,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step70509 : Forces 17 181 14 [1,3,12,0,0,9,11,10,0,8,13,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step70510 : Forces 17 181 14 [1,3,12,0,0,9,11,10,0,8,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step70511 : Forces 17 181 14 [1,3,12,0,0,9,11,10,0,8,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step51178 : Forces 17 181 13 [1,3,12,0,0,9,11,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70506⟩, step70507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70508⟩, True.intro⟩, step70509⟩, True.intro⟩, step70510⟩, step70511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51179 : Forces 17 181 13 [1,3,0,12,0,9,11,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step51180 : Forces 17 181 13 [1,3,0,0,12,9,11,10,0,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step51181 : Forces 17 181 13 [1,3,0,0,0,9,11,10,12,8,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step51182 : Forces 17 181 13 [1,3,0,0,0,9,11,10,0,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step51183 : Forces 17 181 13 [1,3,0,0,0,9,11,10,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step70512 : Forces 17 181 14 [1,3,0,0,0,9,11,10,0,8,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70513 : Forces 17 181 14 [1,3,13,0,0,9,11,10,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step86226 : Forces 17 181 15 [1,3,0,13,0,9,11,10,0,8,0,6,0,12,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86227 : Forces 17 181 15 [1,3,14,13,0,9,11,10,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 1 3 13 15 17 ?_
  decide +kernel

theorem step86228 : Forces 17 181 15 [1,3,0,13,14,9,11,10,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86229 : Forces 17 181 15 [1,3,0,13,0,9,11,10,14,8,0,6,0,12,5,2] [] Required := by
  refine priced 10003 [(198,p 0x10a0d621416a1ab48c5a062ce2d662641483c718838c2),(355,p 0x4283586cc5a862d22d682239482c518828c2),(277,p 0x2141ac3662d431691e39482c418820c2),(316,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86230 : Forces 17 181 15 [1,3,0,13,0,9,11,10,0,8,14,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step86231 : Forces 17 181 15 [1,3,0,13,0,9,11,10,0,8,0,6,14,12,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step70514 : Forces 17 181 14 [1,3,0,13,0,9,11,10,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step86226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86227⟩, True.intro⟩, step86228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86229⟩, True.intro⟩, step86230⟩, True.intro⟩, step86231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70515 : Forces 17 181 14 [1,3,0,0,13,9,11,10,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 10002 [(566,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(94,p 0x10a0d61b316a2e5250292712930d2c518828c2),(95,p 0x10a0d619316a2e5250292712930d2c418820c2),(471,p 0x6b5a2d6b1294891c318818c2),(95,p 0x1294891c318818c2)] ?_
  decide +kernel

theorem step70516 : Forces 17 181 14 [1,3,0,0,0,9,11,10,13,8,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step70517 : Forces 17 181 14 [1,3,0,0,0,9,11,10,0,8,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step70518 : Forces 17 181 14 [1,3,0,0,0,9,11,10,0,8,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step51184 : Forces 17 181 13 [1,3,0,0,0,9,11,10,0,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step70512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70513⟩, step70514⟩, step70515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70516⟩, True.intro⟩, step70517⟩, True.intro⟩, step70518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28122 : Forces 17 181 12 [1,3,0,0,0,9,11,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51178⟩, step51179⟩, step51180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51181⟩, True.intro⟩, step51182⟩, True.intro⟩, step51183⟩, step51184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28123 : Forces 17 181 12 [1,3,0,0,0,9,0,10,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(321,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(36,p 0x10c283586cc5a862d231682a51cc4cd34518828c2),(72,p 0x10c283586cc5a862d22d682a51cc4cd2c518828c2),(35,p 0x10c283586cc5a862d22d682a51cc3cd2c518828c2),(465,p 0x10c283586cc5a862d22d682a49cc3cd2c518828c2),(35,p 0x86139ac3262d42d692641cc34b24418820c2),(143,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step28124 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(95,p 0x10c2835841ab20d51b31283261cc4d13c718838c2),(48,p 0x10c2835841ab20d51b31282e51cc4cf34618830c2),(238,p 0x10c2835841ab1ad51931282e51cc4cf34618830c2),(48,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(238,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(190,p 0x42e9ad61525282241cc34924418820c2),(191,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step28125 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10000 [(229,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(571,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(57,p 0x10a0e690730d9ab51729282a49cc44b24418820c2),(57,p 0x10a0e690730d9ab51729282641cc34924418820c2),(57,p 0x10a0e690730d98b51529282641cc34924418820c2)] ?_
  decide +kernel

theorem step51185 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step51186 : Forces 17 181 13 [1,3,12,0,0,9,0,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step51187 : Forces 17 181 13 [1,3,0,12,0,9,0,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(143,p 0x42835884e5a8c98941728e622414834618830c2),(428,p 0x4283587cd5a8c98941528e622394834618830c2),(143,p 0x42835874d5a8c98941528e622394834518828c2),(143,p 0x42735864c5a8a94941320e61a294824418820c2),(143,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step51188 : Forces 17 181 13 [1,3,0,0,12,9,0,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835884d5a8c98941528e612728f34618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step70519 : Forces 17 181 14 [1,3,0,0,0,9,12,10,0,8,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70520 : Forces 17 181 14 [1,3,13,0,0,9,12,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step86232 : Forces 17 181 15 [1,3,0,13,0,9,12,10,0,8,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86233 : Forces 17 181 15 [1,3,14,13,0,9,12,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step86234 : Forces 17 181 15 [1,3,0,13,14,9,12,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86235 : Forces 17 181 15 [1,3,0,13,0,9,12,10,14,8,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step86236 : Forces 17 181 15 [1,3,0,13,0,9,12,10,0,8,14,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step86237 : Forces 17 181 15 [1,3,0,13,0,9,12,10,0,8,0,6,14,11,5,2] [] Required := by
  refine collision 5 8 11 14 31 ?_
  decide +kernel

theorem step70521 : Forces 17 181 14 [1,3,0,13,0,9,12,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step86232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86233⟩, True.intro⟩, step86234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86235⟩, True.intro⟩, step86236⟩, True.intro⟩, step86237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70522 : Forces 17 181 14 [1,3,0,0,13,9,12,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step70523 : Forces 17 181 14 [1,3,0,0,0,9,12,10,13,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step70524 : Forces 17 181 14 [1,3,0,0,0,9,12,10,0,8,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step70525 : Forces 17 181 14 [1,3,0,0,0,9,12,10,0,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step51189 : Forces 17 181 13 [1,3,0,0,0,9,12,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70520⟩, step70521⟩, step70522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70523⟩, True.intro⟩, step70524⟩, True.intro⟩, step70525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51190 : Forces 17 181 13 [1,3,0,0,0,9,0,10,12,8,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(266,p 0x42835884d5a862d231682e51cc4cf34618830c2),(160,p 0x42835874d5a862d231682a51cc44f34618830c2),(53,p 0x4283586cc5a862d231682a51cc44d2c518828c2),(212,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(266,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(213,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step51191 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step51192 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step28126 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step51185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51186⟩, step51187⟩, step51188⟩, True.intro⟩, step51189⟩, True.intro⟩, step51190⟩, True.intro⟩, step51191⟩, True.intro⟩, step51192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11288 : Forces 17 181 11 [1,3,0,0,0,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28119⟩, step28120⟩, step28121⟩, True.intro⟩, step28122⟩, True.intro⟩, step28123⟩, True.intro⟩, step28124⟩, True.intro⟩, step28125⟩, step28126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28127 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x218506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x218506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x2184d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x426b5a64b5a88a239cc3491c318818c2),(2,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step51193 : Forces 17 181 13 [1,3,11,0,0,9,0,0,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step51194 : Forces 17 181 13 [1,3,11,12,0,9,0,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step51195 : Forces 17 181 13 [1,3,11,0,12,9,0,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(393,p 0x86141ac4272d4356932a94730939478c41862083102),(337,p 0x86141ac366ad431692ea94730939478c41862083102),(113,p 0x216cd6b0c96b5114473982108),(112,p 0x84d6b4c96b5114473982108),(112,p 0x2135ad16b5913c73982108),(169,p 0x84d6b45ad644739c2108),(112,p 0x426b5a2d6b2239ce)] ?_
  decide +kernel

theorem step70526 : Forces 17 181 14 [1,3,11,0,0,9,12,0,10,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step70527 : Forces 17 181 14 [1,3,11,13,0,9,12,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(133,p 0x430a0d6213d6a1ab499310716831320a40e51872883942),(134,p 0x430a0d621396a1ab4992d071483131ca40e51872883942),(533,p 0x430a0d61b316a18b495290712830f1ca40a51852882942),(533,p 0x85b35ac325ad44c841c294a)] ?_
  decide +kernel

theorem step70528 : Forces 17 181 14 [1,3,11,0,13,9,12,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(100,p 0x430a0d621416a1ab499310714830a41488e41872083902),(298,p 0x430a0d621356a1ab4992d0714830a41488e41872083902),(100,p 0x430a0d621356a1ab4992d0714830a41478e41872083902),(99,p 0x430a0d621356a1ab497290714830941478c41862083102),(348,p 0x85b35ac16b5884202108),(150,p 0x42d9ad60b5ac4210),(348,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step70529 : Forces 17 181 14 [1,3,11,0,0,9,12,13,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step70530 : Forces 17 181 14 [1,3,11,0,0,9,12,0,10,8,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step70531 : Forces 17 181 14 [1,3,11,0,0,9,12,0,10,8,0,6,13,0,5,2] [] Required := by
  refine priced 10004 [(156,p 0x42839a41cc427ad4356932520e29062278c41862083102),(469,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(313,p 0x42839a41cc3a6ad431692a520e25062268a41852082902)] ?_
  decide +kernel

theorem step70532 : Forces 17 181 14 [1,3,11,0,0,9,12,0,10,8,0,6,0,13,5,2] [] Required := by
  refine collision 8 10 13 15 18 ?_
  decide +kernel

theorem step51196 : Forces 17 181 13 [1,3,11,0,0,9,12,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70527⟩, step70528⟩, True.intro⟩, True.intro⟩, step70529⟩, True.intro⟩, True.intro⟩, step70530⟩, True.intro⟩, step70531⟩, step70532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51197 : Forces 17 181 13 [1,3,11,0,0,9,0,12,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step51198 : Forces 17 181 13 [1,3,11,0,0,9,0,0,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51199 : Forces 17 181 13 [1,3,11,0,0,9,0,0,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step51200 : Forces 17 181 13 [1,3,11,0,0,9,0,0,10,8,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step28128 : Forces 17 181 12 [1,3,11,0,0,9,0,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51194⟩, step51195⟩, True.intro⟩, step51196⟩, step51197⟩, True.intro⟩, True.intro⟩, step51198⟩, True.intro⟩, step51199⟩, step51200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28129 : Forces 17 181 12 [1,3,0,11,0,9,0,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(160,p 0x10c2835884e5a86ad265728e622394834618830c2),(399,p 0x10c2835874d5a862d265528e622394834618830c2),(100,p 0x10c283586cc5a862d255524e61e31482c518828c2),(379,p 0x10c2735864c5a862d255320e61e314824418820c2),(20,p 0x216cd6b0c98b513447398314a24418820c2)] ?_
  decide +kernel

theorem step28130 : Forces 17 181 12 [1,3,0,0,11,9,0,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0x10c2835884d5a86ad265528e614728f3c618830c2),(172,p 0x109ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step51201 : Forces 17 181 13 [1,3,0,0,0,9,11,0,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41c520c4cf34618830c2),(4,p 0x10c2835884d5a862d25cb41c520c44f34618830c2),(12,p 0x10c2835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x10c26b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x109ad6992d6a22420e3491c318818c2),(2,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step70533 : Forces 17 181 14 [1,3,12,0,0,9,11,0,10,8,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step70534 : Forces 17 181 14 [1,3,12,13,0,9,11,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(133,p 0x430a0d6213d6a1ab499310716831320a40e51872883942),(134,p 0x430a0d621396a1ab4992d071483131ca40e51872883942),(533,p 0x430a0d61b316a18b495290712830f1ca40a51852882942),(533,p 0x85b35ac325ad44c841c294a)] ?_
  decide +kernel

theorem step70535 : Forces 17 181 14 [1,3,12,0,13,9,11,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(100,p 0x430a0d621416a1ab499310714830a41488e41872083902),(298,p 0x430a0d621356a1ab4992d0714830a41488e41872083902),(100,p 0x430a0d621356a1ab4992d0714830a41478e41872083902),(99,p 0x430a0d621356a1ab497290714830941478c41862083102),(348,p 0x85b35ac16b5884202108),(150,p 0x42d9ad60b5ac4210),(348,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step70536 : Forces 17 181 14 [1,3,12,0,0,9,11,13,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step70537 : Forces 17 181 14 [1,3,12,0,0,9,11,0,10,8,13,6,0,0,5,2] [] Required := by
  refine priced 10000 [(326,p 0x430a0d6106ac835435a932620e29062688e41872083902),(109,p 0x218506b0735635aa2e520e25062268a41852082902),(217,p 0x218506b06b5635aa2e520e21062268a41852082902),(218,p 0x42d9ad61321071a48841842082102),(326,p 0x10b66b5844841c5922106),(434,p 0x1ce708420294a)] ?_
  decide +kernel

theorem step70538 : Forces 17 181 14 [1,3,12,0,0,9,11,0,10,8,0,6,13,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x42839a41cc426ad4356932520e29062678c41862083102),(322,p 0x42839a41cc3a6ad431692a520e25062268a41852082902),(323,p 0x42839a41cc366ad431692a520e25061e68a41852082902)] ?_
  decide +kernel

theorem step70539 : Forces 17 181 14 [1,3,12,0,0,9,11,0,10,8,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step51202 : Forces 17 181 13 [1,3,12,0,0,9,11,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70534⟩, step70535⟩, True.intro⟩, True.intro⟩, step70536⟩, True.intro⟩, True.intro⟩, step70537⟩, True.intro⟩, step70538⟩, step70539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51203 : Forces 17 181 13 [1,3,0,12,0,9,11,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(168,p 0x86141ac4282d4356932620e2d062641483c718838c2),(21,p 0x86141ac3a6ad431692e520e29061e394834518828c2),(650,p 0x86141ac366ad431692e520e29061e394834518828c2),(21,p 0x86141ac366ad431692a4a0e21061a294824418820c2),(104,p 0x85b35ac3262d44c841c314a24418820c2),(21,p 0xe73818c6)] ?_
  decide +kernel

theorem step51204 : Forces 17 181 13 [1,3,0,0,12,9,11,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(312,p 0x86141ac4282d4356932620e29061482913c718838c2),(104,p 0x86141ac3a6ad431692e520e290612828f34518828c2),(52,p 0x86141ac3a6ad431692e520e290610828f34518828c2),(103,p 0x86141ac3a6ad431692e520e250610828f34518828c2),(104,p 0x86141ac3662d431692a520e250610828f2c518828c2),(52,p 0x86141ac3662d42d692a520e250610828d2c418820c2),(442,p 0x426b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step51205 : Forces 17 181 13 [1,3,0,0,0,9,11,12,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step51206 : Forces 17 181 13 [1,3,0,0,0,9,11,0,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51207 : Forces 17 181 13 [1,3,0,0,0,9,11,0,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step70540 : Forces 17 181 14 [1,3,0,0,0,9,11,0,10,8,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step70541 : Forces 17 181 14 [1,3,13,0,0,9,11,0,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step86238 : Forces 17 181 15 [1,3,0,13,0,9,11,0,10,8,0,6,0,12,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step86239 : Forces 17 181 15 [1,3,14,13,0,9,11,0,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 1 3 13 15 17 ?_
  decide +kernel

theorem step86240 : Forces 17 181 15 [1,3,0,13,14,9,11,0,10,8,0,6,0,12,5,2] [] Required := by
  refine priced 10001 [(123,p 0x10a0d621416a1ab499310716830941442083c718838c2),(41,p 0x8506b109cb50c5a4c96838a4184a0a34618830c2),(16,p 0x8506b109cb50c5a4c96838a418420a34618830c2),(106,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(58,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(90,p 0x8506b0f9ab50c5a4c94838a418420a34618830c2),(16,p 0x8506b0f9ab50c5a4c94838a418420a34518828c2),(344,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(24,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(115,p 0xd9ad6192d6a26420e24318818c2),(24,p 0x6b5a316b22420e24318818c2),(33,p 0x6b5a316b22420e1c318818c2),(25,p 0x316b22420e1c318818c2),(90,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step86241 : Forces 17 181 15 [1,3,0,13,0,9,11,14,10,8,0,6,0,12,5,2] [] Required := by
  refine priced 10003 [(198,p 0x10a0d621416a1ab48c5a062ce2d662641483c718838c2),(355,p 0x4283586cc5a862d22d682239482c518828c2),(277,p 0x2141ac3662d431691e39482c418820c2),(316,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step86242 : Forces 17 181 15 [1,3,0,13,0,9,11,0,10,8,14,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step86243 : Forces 17 181 15 [1,3,0,13,0,9,11,0,10,8,0,6,14,12,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step70542 : Forces 17 181 14 [1,3,0,13,0,9,11,0,10,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step86238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86239⟩, True.intro⟩, step86240⟩, True.intro⟩, True.intro⟩, step86241⟩, True.intro⟩, True.intro⟩, step86242⟩, True.intro⟩, step86243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70543 : Forces 17 181 14 [1,3,0,0,13,9,11,0,10,8,0,6,0,12,5,2] [] Required := by
  refine priced 10003 [(635,p 0x2141ac426ad4316932520e290612828f34618830c2),(159,p 0x2141ac3662d431692a520e250610828d2c518828c2),(317,p 0x6b5a316b1084091c318818c2)] ?_
  decide +kernel

theorem step70544 : Forces 17 181 14 [1,3,0,0,0,9,11,13,10,8,0,6,0,12,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70545 : Forces 17 181 14 [1,3,0,0,0,9,11,0,10,8,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step70546 : Forces 17 181 14 [1,3,0,0,0,9,11,0,10,8,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step51208 : Forces 17 181 13 [1,3,0,0,0,9,11,0,10,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step70540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70541⟩, step70542⟩, step70543⟩, True.intro⟩, True.intro⟩, step70544⟩, True.intro⟩, True.intro⟩, step70545⟩, True.intro⟩, step70546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28131 : Forces 17 181 12 [1,3,0,0,0,9,11,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step51201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51202⟩, step51203⟩, step51204⟩, True.intro⟩, True.intro⟩, step51205⟩, True.intro⟩, True.intro⟩, step51206⟩, True.intro⟩, step51207⟩, step51208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28132 : Forces 17 181 12 [1,3,0,0,0,9,0,11,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(321,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(36,p 0x10c283586cc5a862d231682a51cc4cd34518828c2),(72,p 0x10c283586cc5a862d22d682a51cc4cd2c518828c2),(35,p 0x10c283586cc5a862d22d682a51cc3cd2c518828c2),(465,p 0x10c283586cc5a862d22d682a49cc3cd2c518828c2),(35,p 0x86139ac3262d42d692641cc34b24418820c2),(143,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step28133 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,8,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(91,p 0x10c2835841ab20d50f6a4db261cc4d13c718838c2),(92,p 0x10c2835841ab20d50e6a4cb261cc4cf3c718838c2),(274,p 0x86141ac20d58d6a8cae51cc4cf34618830c2),(182,p 0x86141ac20d58d6a8bae51cc44f34618830c2),(92,p 0x216cd6b09a239cc34924418820c2),(411,p 0x2135ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step28134 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 122 [(1,p 0x10a0e69073109ab50c5a4cae51cc4cf34618830c2),(9,p 0x10a0e690730e9ab50c5a4baa49cc44f34518828c2),(2,p 0x10a0e690730e9ab50c5a4aaa49cc3cb24418820c2),(3,p 0x739c18c6)] ?_
  decide +kernel

theorem step28135 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step11289 : Forces 17 181 11 [1,3,0,0,0,9,0,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step28127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28128⟩, step28129⟩, step28130⟩, True.intro⟩, step28131⟩, step28132⟩, True.intro⟩, True.intro⟩, step28133⟩, True.intro⟩, step28134⟩, step28135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11290 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(187,p 0x218506b0835641aa36cb261cc4d13c718838c2),(21,p 0x218506b0835635aa32cae51cc4cf34618830c2),(249,p 0x218506b0835635aa32cae51cc44f34618830c2),(166,p 0x218506b0835635aa32bae51cc44f34618830c2),(62,p 0x218506b0735635aa32baa49cc3cd2c518828c2),(21,p 0x85b35ac2a9a241cc2c924418820c2),(426,p 0x84d6b49a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11291 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 10000 [(60,p 0x2141cd20e621396a36cae51cc54f34618830c2),(59,p 0x2141cd20e621356a32cae51cc4cf34618830c2),(60,p 0x2141cd20e621356a32caa51cc4cf34618830c2),(40,p 0x2141cd20e61d356a32baa51cc44f34518828c2),(596,p 0x2141cd20e61d356a32baa49cc44f34518828c2),(40,p 0x2141cd20e61b356a2eaaa49cc44b24418820c2),(79,p 0x2141cd20e61b356a2eaa641cc34924418820c2),(40,p 0x2141cd20e61b316a2eaa641cc34924418820c2),(20,p 0x842018c6)] ?_
  decide +kernel

end Pure17L181
