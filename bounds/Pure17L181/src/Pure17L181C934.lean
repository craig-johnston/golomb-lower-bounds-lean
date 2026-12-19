import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87746 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,9,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step87747 : Forces 17 181 15 [1,3,14,0,0,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step108100 : Forces 17 181 16 [1,3,0,14,0,8,0,10,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step108101 : Forces 17 181 16 [1,3,15,14,0,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step108102 : Forces 17 181 16 [1,3,0,14,15,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(417,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(416,p 0x2141ac3a6ad464b4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step136181 : Forces 17 181 17 [1,3,0,14,0,8,15,10,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136182 : Forces 17 181 17 [1,3,16,14,0,8,15,10,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step136183 : Forces 17 181 17 [1,3,0,14,16,8,15,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(278,p 0x8506b109cb519312816938a4984a4a34618830c2),(555,p 0x42835874d5a8c96940a49c524c34618830c2)] ?_
  decide +kernel

theorem step136184 : Forces 17 181 17 [1,3,0,14,0,8,15,10,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step136185 : Forces 17 181 17 [1,3,0,14,0,8,15,10,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step136186 : Forces 17 181 17 [1,3,0,14,0,8,15,10,0,9,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step108103 : Forces 17 181 16 [1,3,0,14,0,8,15,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136182⟩, True.intro⟩, step136183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136184⟩, True.intro⟩, step136185⟩, True.intro⟩, step136186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136187 : Forces 17 181 17 [1,3,0,14,0,8,0,10,15,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136188 : Forces 17 181 17 [1,3,16,14,0,8,0,10,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 34 ?_
  decide +kernel

theorem step136189 : Forces 17 181 17 [1,3,0,14,16,8,0,10,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136190 : Forces 17 181 17 [1,3,0,14,0,8,16,10,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step136191 : Forces 17 181 17 [1,3,0,14,0,8,0,10,15,9,16,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step136192 : Forces 17 181 17 [1,3,0,14,0,8,0,10,15,9,0,12,16,6,5,2] [] Required := by
  refine collision 7 10 11 14 34 ?_
  decide +kernel

theorem step108104 : Forces 17 181 16 [1,3,0,14,0,8,0,10,15,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136188⟩, True.intro⟩, step136189⟩, True.intro⟩, step136190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136191⟩, True.intro⟩, step136192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136193 : Forces 17 181 17 [1,3,0,14,0,8,0,10,0,9,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step136194 : Forces 17 181 17 [1,3,16,14,0,8,0,10,0,9,15,12,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x84d6b0a94941120e61a3148),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step136195 : Forces 17 181 17 [1,3,0,14,16,8,0,10,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136196 : Forces 17 181 17 [1,3,0,14,0,8,16,10,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step160474 : Forces 17 181 18 [1,3,0,14,0,8,0,10,16,9,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step160475 : Forces 17 181 18 [1,3,17,14,0,8,0,10,16,9,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step160476 : Forces 17 181 18 [1,3,0,14,17,8,0,10,16,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160477 : Forces 17 181 18 [1,3,0,14,0,8,17,10,16,9,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step160478 : Forces 17 181 18 [1,3,0,14,0,8,0,10,16,9,15,12,17,6,5,2] [] Required := by
  refine collision 8 11 11 15 40 ?_
  decide +kernel

theorem step136197 : Forces 17 181 17 [1,3,0,14,0,8,0,10,16,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160475⟩, True.intro⟩, step160476⟩, True.intro⟩, step160477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136198 : Forces 17 181 17 [1,3,0,14,0,8,0,10,0,9,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step108105 : Forces 17 181 16 [1,3,0,14,0,8,0,10,0,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136194⟩, True.intro⟩, step136195⟩, True.intro⟩, step136196⟩, True.intro⟩, step136197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108106 : Forces 17 181 16 [1,3,0,14,0,8,0,10,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step87748 : Forces 17 181 15 [1,3,0,14,0,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108101⟩, True.intro⟩, step108102⟩, True.intro⟩, step108103⟩, True.intro⟩, step108104⟩, True.intro⟩, step108105⟩, True.intro⟩, step108106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108107 : Forces 17 181 16 [1,3,0,0,14,8,0,10,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step108108 : Forces 17 181 16 [1,3,15,0,14,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step108109 : Forces 17 181 16 [1,3,0,15,14,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(417,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(416,p 0x2141ac3a6ad464b4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step136199 : Forces 17 181 17 [1,3,0,0,14,8,15,10,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136200 : Forces 17 181 17 [1,3,16,0,14,8,15,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step136201 : Forces 17 181 17 [1,3,0,16,14,8,15,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(278,p 0x8506b109cb519312816938a4984a4a34618830c2),(555,p 0x42835874d5a8c96940a49c524c34618830c2)] ?_
  decide +kernel

theorem step136202 : Forces 17 181 17 [1,3,0,0,14,8,15,10,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step136203 : Forces 17 181 17 [1,3,0,0,14,8,15,10,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step136204 : Forces 17 181 17 [1,3,0,0,14,8,15,10,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step108110 : Forces 17 181 16 [1,3,0,0,14,8,15,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136200⟩, step136201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136202⟩, True.intro⟩, step136203⟩, True.intro⟩, step136204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136205 : Forces 17 181 17 [1,3,0,0,14,8,0,10,15,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step160479 : Forces 17 181 18 [1,3,16,0,14,8,0,10,15,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939478c41862083102),(4,p 0x10a0d621356a18b48b5a0b94730839478c41862083102),(12,p 0x10a0d61d356a18b48b5a0a92730839478c41852082902),(8,p 0x84d6b0c98b50b5a4990730739458841842082102),(4,p 0x35ad325ad44473982108),(2,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step160480 : Forces 17 181 18 [1,3,16,17,14,8,0,10,15,9,0,12,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x10a0d61d356a18b48b5a0a94730839439c8),(1,p 0x10a0d61d316a18b48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step160481 : Forces 17 181 18 [1,3,16,0,14,8,17,10,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step173305 : Forces 17 181 19 [1,3,16,0,14,8,0,10,15,9,17,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8b94730939478c41862083102),(4,p 0x2141ac20d58d6a8b94730839478c41862083102),(12,p 0x2141ac1cd58d6a8a92730839478c41852082902),(8,p 0x84d6b0990730739458841842082102),(4,p 0x6b5a4473982108),(2,p 0x1ad68739c2108)] ?_
  decide +kernel

theorem step173306 : Forces 17 181 19 [1,3,16,18,14,8,0,10,15,9,17,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step173307 : Forces 17 181 19 [1,3,16,0,14,8,18,10,15,9,17,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step173308 : Forces 17 181 19 [1,3,16,0,14,8,0,10,15,9,17,12,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step160482 : Forces 17 181 18 [1,3,16,0,14,8,0,10,15,9,17,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173306⟩, True.intro⟩, True.intro⟩, step173307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160483 : Forces 17 181 18 [1,3,16,0,14,8,0,10,15,9,0,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a18b48c5a0b94730939478c41862083102),(4,p 0x21356a18b48b5a0b94730839478c41862083102),(12,p 0x1d356a18b48b5a0a92730839478c41852082902),(8,p 0xc98b50b5a4990730739458841842082102),(4,p 0x325ad44473982108),(2,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step136206 : Forces 17 181 17 [1,3,16,0,14,8,0,10,15,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160480⟩, True.intro⟩, True.intro⟩, step160481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160482⟩, True.intro⟩, step160483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136207 : Forces 17 181 17 [1,3,0,16,14,8,0,10,15,9,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(205,p 0x10a0d621396a18b48c5a0a94730939441c834618830c2),(274,p 0x10a0d61f356a18b48c5a0a94730939441c834618830c2),(206,p 0x10a0d61f356a18b48c5a0a94730839439c834618830c2),(137,p 0x10a0d61d316a18b48b5a0a94730839439c834618830c2),(137,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step136208 : Forces 17 181 17 [1,3,0,0,14,8,16,10,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step136209 : Forces 17 181 17 [1,3,0,0,14,8,0,10,15,9,16,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step136210 : Forces 17 181 17 [1,3,0,0,14,8,0,10,15,9,0,12,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step108111 : Forces 17 181 16 [1,3,0,0,14,8,0,10,15,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136206⟩, step136207⟩, True.intro⟩, True.intro⟩, step136208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136209⟩, True.intro⟩, step136210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108112 : Forces 17 181 16 [1,3,0,0,14,8,0,10,0,9,15,12,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98941728e612729134618830c2),(334,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step108113 : Forces 17 181 16 [1,3,0,0,14,8,0,10,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step87749 : Forces 17 181 15 [1,3,0,0,14,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108108⟩, step108109⟩, True.intro⟩, True.intro⟩, step108110⟩, True.intro⟩, step108111⟩, True.intro⟩, step108112⟩, True.intro⟩, step108113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108114 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step108115 : Forces 17 181 16 [1,3,15,0,0,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step136211 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136212 : Forces 17 181 17 [1,3,16,15,0,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a525025271e3148),(1666,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step136213 : Forces 17 181 17 [1,3,0,15,16,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step136214 : Forces 17 181 17 [1,3,0,15,0,8,14,10,16,9,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step160484 : Forces 17 181 18 [1,3,0,15,0,8,14,10,0,9,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step160485 : Forces 17 181 18 [1,3,17,15,0,8,14,10,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 32 ?_
  decide +kernel

theorem step160486 : Forces 17 181 18 [1,3,0,15,17,8,14,10,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step160487 : Forces 17 181 18 [1,3,0,15,0,8,14,10,17,9,16,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step160488 : Forces 17 181 18 [1,3,0,15,0,8,14,10,0,9,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step136215 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,9,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160485⟩, True.intro⟩, step160486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136216 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108116 : Forces 17 181 16 [1,3,0,15,0,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136212⟩, True.intro⟩, step136213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136214⟩, True.intro⟩, step136215⟩, True.intro⟩, step136216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136217 : Forces 17 181 17 [1,3,0,0,15,8,14,10,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136218 : Forces 17 181 17 [1,3,16,0,15,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step160489 : Forces 17 181 18 [1,3,0,16,15,8,14,10,0,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step160490 : Forces 17 181 18 [1,3,17,16,15,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step160491 : Forces 17 181 18 [1,3,0,16,15,8,14,10,17,9,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x8506b109ab50c5a462d034618830c2),(277,p 0x8506b0e98b50c5a45ad034618830c2)] ?_
  decide +kernel

theorem step160492 : Forces 17 181 18 [1,3,0,16,15,8,14,10,0,9,17,12,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x42835841ab1cd519312816938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step160493 : Forces 17 181 18 [1,3,0,16,15,8,14,10,0,9,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step136219 : Forces 17 181 17 [1,3,0,16,15,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160491⟩, True.intro⟩, step160492⟩, True.intro⟩, step160493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136220 : Forces 17 181 17 [1,3,0,0,15,8,14,10,16,9,0,12,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x42835884e5a862d2316816b39134618830c2),(741,p 0x109cd619316a16b48d24418820c2),(370,p 0xd6b4b96b5091c318818c2)] ?_
  decide +kernel

theorem step136221 : Forces 17 181 17 [1,3,0,0,15,8,14,10,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step136222 : Forces 17 181 17 [1,3,0,0,15,8,14,10,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108117 : Forces 17 181 16 [1,3,0,0,15,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136218⟩, step136219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136220⟩, True.intro⟩, step136221⟩, True.intro⟩, step136222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108118 : Forces 17 181 16 [1,3,0,0,0,8,14,10,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step108119 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step108120 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step87750 : Forces 17 181 15 [1,3,0,0,0,8,14,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108115⟩, step108116⟩, step108117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108118⟩, True.intro⟩, step108119⟩, True.intro⟩, step108120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108121 : Forces 17 181 16 [1,3,0,0,0,8,0,10,14,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step108122 : Forces 17 181 16 [1,3,15,0,0,8,0,10,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step136223 : Forces 17 181 17 [1,3,0,15,0,8,0,10,14,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136224 : Forces 17 181 17 [1,3,16,15,0,8,0,10,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x109cd619316a16b49320e61e3148)] ?_
  decide +kernel

theorem step136225 : Forces 17 181 17 [1,3,0,15,16,8,0,10,14,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step136226 : Forces 17 181 17 [1,3,0,15,0,8,16,10,14,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step160494 : Forces 17 181 18 [1,3,0,15,0,8,0,10,14,9,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step160495 : Forces 17 181 18 [1,3,17,15,0,8,0,10,14,9,16,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd61320e61a3148),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step160496 : Forces 17 181 18 [1,3,0,15,17,8,0,10,14,9,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step160497 : Forces 17 181 18 [1,3,0,15,0,8,17,10,14,9,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step160498 : Forces 17 181 18 [1,3,0,15,0,8,0,10,14,9,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step136227 : Forces 17 181 17 [1,3,0,15,0,8,0,10,14,9,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160495⟩, True.intro⟩, step160496⟩, True.intro⟩, step160497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136228 : Forces 17 181 17 [1,3,0,15,0,8,0,10,14,9,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad4316918b41728e626394834618830c2),(4,p 0x426ad4316916b41728e622394834618830c2),(12,p 0x3a6ad4316916b41524e622394834518828c2),(8,p 0x19316a16b49320e61e294824418820c2),(4,p 0x325ad4447398314a1c318818c2),(2,p 0x16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step108123 : Forces 17 181 16 [1,3,0,15,0,8,0,10,14,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136224⟩, True.intro⟩, step136225⟩, True.intro⟩, step136226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136227⟩, True.intro⟩, step136228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108124 : Forces 17 181 16 [1,3,0,0,15,8,0,10,14,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step108125 : Forces 17 181 16 [1,3,0,0,0,8,15,10,14,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step108126 : Forces 17 181 16 [1,3,0,0,0,8,0,10,14,9,15,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step108127 : Forces 17 181 16 [1,3,0,0,0,8,0,10,14,9,0,12,15,6,5,2] [] Required := by
  refine collision 7 10 11 14 33 ?_
  decide +kernel

theorem step87751 : Forces 17 181 15 [1,3,0,0,0,8,0,10,14,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108122⟩, step108123⟩, step108124⟩, True.intro⟩, step108125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108126⟩, True.intro⟩, step108127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108128 : Forces 17 181 16 [1,3,0,0,0,8,0,10,0,9,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51931282e51cc4cf34618830c2),(4,p 0x42835841ab1ad5192d282e51cc44f34618830c2),(12,p 0x42835839ab1ad5192d282a49cc44f34518828c2),(8,p 0x109ad61729282641cc3cb24418820c2),(4,p 0x6b5a29292239cc3491c318818c2),(2,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step108129 : Forces 17 181 16 [1,3,15,0,0,8,0,10,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step136229 : Forces 17 181 17 [1,3,0,15,0,8,0,10,0,9,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step136230 : Forces 17 181 17 [1,3,16,15,0,8,0,10,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step136231 : Forces 17 181 17 [1,3,0,15,16,8,0,10,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a0b94730939441c834618830c2)] ?_
  decide +kernel

theorem step136232 : Forces 17 181 17 [1,3,0,15,0,8,16,10,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136233 : Forces 17 181 17 [1,3,0,15,0,8,0,10,16,9,14,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step136234 : Forces 17 181 17 [1,3,0,15,0,8,0,10,0,9,14,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98941728e626394834618830c2),(4,p 0xc96941728e622394834618830c2),(12,p 0xc96941524e622394834518828c2),(8,p 0xb94941320e61e294824418820c2),(4,p 0x5252447398314a1c318818c2),(2,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step108130 : Forces 17 181 16 [1,3,0,15,0,8,0,10,0,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136230⟩, True.intro⟩, step136231⟩, True.intro⟩, step136232⟩, True.intro⟩, step136233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108131 : Forces 17 181 16 [1,3,0,0,15,8,0,10,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step108132 : Forces 17 181 16 [1,3,0,0,0,8,15,10,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step136235 : Forces 17 181 17 [1,3,0,0,0,8,0,10,15,9,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa2e51cc4cf34618830c2),(4,p 0x8506b0835635aa2e51cc44f34618830c2),(12,p 0x8506b0735635aa2a49cc44f34518828c2),(8,p 0x2135ac2641cc3cb24418820c2),(4,p 0x35ad2239cc3491c318818c2),(2,p 0xd6b439ce2c91c318818c2)] ?_
  decide +kernel

theorem step136236 : Forces 17 181 17 [1,3,16,0,0,8,0,10,15,9,14,12,0,6,5,2] [] Required := by
  refine priced 10002 [(606,p 0x42835841ab1cd51728e62278c41862083102),(152,p 0x109cd61320e61a58841842082102),(303,p 0x1cd6911ce61a2108),(1060,p 0x1ce7162108)] ?_
  decide +kernel

theorem step160499 : Forces 17 181 18 [1,3,0,16,0,8,0,10,15,9,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step173309 : Forces 17 181 19 [1,3,17,16,0,8,0,10,15,9,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8b9473131ca40c51862883142),(4,p 0x2141ac20d58d6a8b9473111ca40c51862883142),(12,p 0x2141ac1cd58d6a8a9273111ca40c51852882942),(8,p 0x109ad61320e61e2948),(4,p 0x6b5a447398314a),(2,p 0x1ad68739c294a)] ?_
  decide +kernel

theorem step173310 : Forces 17 181 19 [1,3,17,16,18,8,0,10,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step173311 : Forces 17 181 19 [1,3,17,16,0,8,18,10,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step173312 : Forces 17 181 19 [1,3,17,16,0,8,0,10,15,9,14,12,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step160500 : Forces 17 181 18 [1,3,17,16,0,8,0,10,15,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173310⟩, True.intro⟩, step173311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160501 : Forces 17 181 18 [1,3,0,16,17,8,0,10,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step160502 : Forces 17 181 18 [1,3,0,16,0,8,17,10,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step160503 : Forces 17 181 18 [1,3,0,16,0,8,0,10,15,9,14,12,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step136237 : Forces 17 181 17 [1,3,0,16,0,8,0,10,15,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160500⟩, True.intro⟩, step160501⟩, True.intro⟩, step160502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136238 : Forces 17 181 17 [1,3,0,0,16,8,0,10,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136239 : Forces 17 181 17 [1,3,0,0,0,8,16,10,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136240 : Forces 17 181 17 [1,3,0,0,0,8,0,10,15,9,14,12,16,6,5,2] [] Required := by
  refine collision 7 10 11 14 34 ?_
  decide +kernel

theorem step108133 : Forces 17 181 16 [1,3,0,0,0,8,0,10,15,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136236⟩, step136237⟩, step136238⟩, True.intro⟩, step136239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108134 : Forces 17 181 16 [1,3,0,0,0,8,0,10,0,9,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step87752 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108129⟩, step108130⟩, step108131⟩, True.intro⟩, step108132⟩, True.intro⟩, step108133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87753 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,9,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71347 : Forces 17 181 14 [1,3,0,0,0,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step87746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87747⟩, step87748⟩, step87749⟩, True.intro⟩, step87750⟩, True.intro⟩, step87751⟩, True.intro⟩, step87752⟩, True.intro⟩, step87753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52476 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71347
  decide +kernel

theorem step52477 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,9,0,0,12,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x4309ab5192d282a51cc4cf34618830c2),(2,p 0x3ac96b51729282641cc3cd24418820c2),(3,p 0x3ac96b51525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52478 : Forces 17 181 13 [1,3,0,0,0,8,0,0,10,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4cae51cc4cf34618830c2),(4,p 0x10c309ab50c5a4bae51cc44f34618830c2),(12,p 0x10c2e9ab50c5a4baa49cc44f34518828c2),(8,p 0x10b6c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6d964b5a88a239cc3491c318818c2),(2,p 0x6d92d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step52479 : Forces 17 181 13 [1,3,12,0,0,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad644739c2108)] ?_
  decide +kernel

theorem step87754 : Forces 17 181 15 [1,3,0,12,0,8,0,0,10,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e626394834618830c2),(4,p 0x86184d5a862d25d728e622394834618830c2),(12,p 0x86174d5a862d25d524e622394834518828c2),(8,p 0x85b64c5a85ad255320e61e294824418820c2),(4,p 0xdb2c96b511447398314a1c318818c2),(2,p 0xdb25ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step87755 : Forces 17 181 15 [1,3,14,12,0,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430c282d4316932c96731524a41051872883942),(46,p 0x430c282d4316932c94731320a40e51862883142),(2,p 0x430c27ad4316932b94731320a40e51862883142),(78,p 0x430c26ad431692eb9473111ca40c51862883142),(321,p 0x430c262d431692ea9273111ca40c51852882942),(379,p 0x10bec98b50b5a4aa641cc3c62902946),(81,p 0x85b64c5a85ad255320e61e2948),(308,p 0x85964b5a85ad25511ce61e2948),(14,p 0x36c96b591447398314a),(29,p 0xdb25ad644739c294a),(754,p 0x325ad644739c294a),(224,p 0x192d6b2239ce)] ?_
  decide +kernel

theorem step87756 : Forces 17 181 15 [1,3,0,12,14,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(208,p 0x430c272d4316932b94730939441c834618830c2),(209,p 0x430be6ad431692ea94730839439c834618830c2),(208,p 0x430ba62d431692ea92730839439c834618830c2),(417,p 0x21759316a16b4954c839839ca24418820c2),(208,p 0x64b5ac39ce)] ?_
  decide +kernel

theorem step87757 : Forces 17 181 15 [1,3,0,12,0,8,14,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42eb262d42d692a4a0e21061e314824418820c2),(1666,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step87758 : Forces 17 181 15 [1,3,0,12,0,8,0,14,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x21759316a16b49320e61e314824418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step108135 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,9,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step108136 : Forces 17 181 16 [1,3,15,12,0,8,0,0,10,9,14,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step108137 : Forces 17 181 16 [1,3,0,12,15,8,0,0,10,9,14,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step108138 : Forces 17 181 16 [1,3,0,12,0,8,15,0,10,9,14,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step108139 : Forces 17 181 16 [1,3,0,12,0,8,0,15,10,9,14,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c7314318918c41728e622394834618830c2),(833,p 0x85b318b18c51320e61e314824418820c2)] ?_
  decide +kernel

theorem step136241 : Forces 17 181 17 [1,3,0,12,0,8,0,0,10,9,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step136242 : Forces 17 181 17 [1,3,16,12,0,8,0,0,10,9,14,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step160504 : Forces 17 181 18 [1,3,0,12,16,8,0,0,10,9,14,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa32b94730939439c834618830c2),(4,p 0x8506b0835635aa2eb94730839439c834618830c2),(12,p 0x8506b0735635aa2ea92730839439c834518828c2),(8,p 0x109ad6154c839839ca24418820c2),(4,p 0xd6b48a239cc1c318818c2),(2,p 0x35ad2239ce1c318818c2)] ?_
  decide +kernel

theorem step160505 : Forces 17 181 18 [1,3,17,12,16,8,0,0,10,9,14,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 29 ?_
  decide +kernel

theorem step173313 : Forces 17 181 19 [1,3,0,12,16,8,17,0,10,9,14,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173314 : Forces 17 181 19 [1,3,18,12,16,8,17,0,10,9,14,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step173315 : Forces 17 181 19 [1,3,0,12,16,8,17,18,10,9,14,15,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step173316 : Forces 17 181 19 [1,3,0,12,16,8,17,0,10,9,14,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step160506 : Forces 17 181 18 [1,3,0,12,16,8,17,0,10,9,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160507 : Forces 17 181 18 [1,3,0,12,16,8,0,17,10,9,14,15,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step160508 : Forces 17 181 18 [1,3,0,12,16,8,0,0,10,9,14,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step136243 : Forces 17 181 17 [1,3,0,12,16,8,0,0,10,9,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160506⟩, step160507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136244 : Forces 17 181 17 [1,3,0,12,0,8,16,0,10,9,14,15,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step136245 : Forces 17 181 17 [1,3,0,12,0,8,0,16,10,9,14,15,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x109cd61320e61e314824418820c2)] ?_
  decide +kernel

theorem step136246 : Forces 17 181 17 [1,3,0,12,0,8,0,0,10,9,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step108140 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,9,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136242⟩, True.intro⟩, step136243⟩, True.intro⟩, step136244⟩, step136245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108141 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,9,14,0,15,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x10a0c59062873126572ce626414834618830c2),(371,p 0x74c62c631455320e61e314824418820c2),(740,p 0x63184cf1ce61a29481c318818c2),(371,p 0x631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step87759 : Forces 17 181 15 [1,3,0,12,0,8,0,0,10,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108136⟩, True.intro⟩, step108137⟩, True.intro⟩, step108138⟩, step108139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108140⟩, step108141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108142 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,9,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step108143 : Forces 17 181 16 [1,3,15,12,0,8,0,0,10,9,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step108144 : Forces 17 181 16 [1,3,0,12,15,8,0,0,10,9,0,14,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac426ad4316932a94730939439c834618830c2),(208,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(208,p 0x2141ac3a62d431692ea94730839439c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step108145 : Forces 17 181 16 [1,3,0,12,0,8,15,0,10,9,0,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step108146 : Forces 17 181 16 [1,3,0,12,0,8,0,15,10,9,0,14,0,6,5,2] [] Required := by
  refine priced 10004 [(143,p 0x2141ac4272d4316918b41728e626394834618830c2),(143,p 0x2141ac426ad4316918b41528e626394834618830c2),(143,p 0x2141ac426ad4316918b41528e622394834618830c2),(714,p 0x109cd619316a16b49320e61e314824418820c2),(571,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step136247 : Forces 17 181 17 [1,3,0,12,0,8,0,0,10,9,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step136248 : Forces 17 181 17 [1,3,16,12,0,8,0,0,10,9,15,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step136249 : Forces 17 181 17 [1,3,0,12,16,8,0,0,10,9,15,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136250 : Forces 17 181 17 [1,3,0,12,0,8,16,0,10,9,15,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step136251 : Forces 17 181 17 [1,3,0,12,0,8,0,16,10,9,15,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x109cd61320e61e314824418820c2)] ?_
  decide +kernel

theorem step136252 : Forces 17 181 17 [1,3,0,12,0,8,0,0,10,9,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step108147 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,9,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136248⟩, True.intro⟩, step136249⟩, True.intro⟩, step136250⟩, step136251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108148 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,9,0,14,15,6,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x8505a86ad26572ce62a41483c718838c2),(14006,p 0x84d5a862d265728e626394834618830c2),(16807,p 0x84d5a862d265528e622394834618830c2),(8403,p 0x84d5a862d25d528e622394834618830c2),(11205,p 0x7cd5a862d25d528e622394834618830c2),(2801,p 0x64c5a85ad255324e61e314824418820c2),(1400,p 0x64c5a85ad255320e61e314824418820c2),(30813,p 0x64c5a85ad255320e61e294824418820c2),(4201,p 0xc96b513448398314a24318818c2),(4202,p 0x16b5913c7398314a1c318818c2),(9804,p 0x16b5913c7398294a1c318818c2)] ?_
  decide +kernel

theorem step87760 : Forces 17 181 15 [1,3,0,12,0,8,0,0,10,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108143⟩, True.intro⟩, step108144⟩, True.intro⟩, step108145⟩, step108146⟩, True.intro⟩, True.intro⟩, step108147⟩, True.intro⟩, step108148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87761 : Forces 17 181 15 [1,3,0,12,0,8,0,0,10,9,0,0,14,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2184d5a862d25d728e622394834618830c2),(555,p 0x1f64b5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step71348 : Forces 17 181 14 [1,3,0,12,0,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87755⟩, True.intro⟩, step87756⟩, True.intro⟩, step87757⟩, step87758⟩, True.intro⟩, True.intro⟩, step87759⟩, step87760⟩, step87761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52480 : Forces 17 181 13 [1,3,0,12,0,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71348
  decide +kernel

theorem step87762 : Forces 17 181 15 [1,3,0,0,12,8,0,0,10,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e612728f34618830c2),(4,p 0x86184d5a862d25d728e610728f34618830c2),(12,p 0x86174d5a862d25d524e610728f34518828c2),(8,p 0x85b64c5a85ad255320e60e728b24418820c2),(4,p 0x1b6592d6a2288e73091c318818c2),(2,p 0x1b64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step87763 : Forces 17 181 15 [1,3,14,0,12,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step87764 : Forces 17 181 15 [1,3,0,14,12,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(208,p 0x430c272d4316932b94730939441c834618830c2),(209,p 0x430be6ad431692ea94730839439c834618830c2),(208,p 0x430ba62d431692ea92730839439c834618830c2),(417,p 0x21759316a16b4954c839839ca24418820c2),(208,p 0x64b5ac39ce)] ?_
  decide +kernel

theorem step87765 : Forces 17 181 15 [1,3,0,0,12,8,14,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(215,p 0x430c282d43969325a0e2d061482933c718838c2),(430,p 0x430be6ad431692e520e290612828f34618830c2),(430,p 0x1d6572d6a1284091c318818c2),(108,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step87766 : Forces 17 181 15 [1,3,0,0,12,8,0,14,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x430c26ad4316918b41728e612728f34618830c2),(371,p 0x430be6ad4316916b41528e612728f34618830c2),(370,p 0x7595cb5a878e73091c318818c2)] ?_
  decide +kernel

theorem step87767 : Forces 17 181 15 [1,3,0,0,12,8,0,0,10,9,14,0,0,6,5,2] [] Required := by
  refine priced 10005 [(180,p 0x430a0c59062873126572ce61472913c718838c2),(90,p 0x430a0c58e628631265728e612728f34618830c2),(180,p 0x430a0c58d628631265728e612728f34618830c2),(91,p 0x430a0c58d628631265528e612728f34618830c2),(450,p 0x759318b2678e730b1c318818c2),(541,p 0x1d318c2678e730b1c318818c2)] ?_
  decide +kernel

theorem step108149 : Forces 17 181 16 [1,3,0,0,12,8,0,0,10,9,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step108150 : Forces 17 181 16 [1,3,15,0,12,8,0,0,10,9,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step108151 : Forces 17 181 16 [1,3,0,15,12,8,0,0,10,9,0,14,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac426ad4316932a94730939439c834618830c2),(208,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(208,p 0x2141ac3a62d431692ea94730839439c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step136253 : Forces 17 181 17 [1,3,0,0,12,8,15,0,10,9,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step136254 : Forces 17 181 17 [1,3,16,0,12,8,15,0,10,9,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step136255 : Forces 17 181 17 [1,3,0,16,12,8,15,0,10,9,0,14,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x8506b109ab50c5a4b94838a4184a0a34618830c2),(277,p 0x8506b0e98b50c5a4b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step136256 : Forces 17 181 17 [1,3,0,0,12,8,15,16,10,9,0,14,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step136257 : Forces 17 181 17 [1,3,0,0,12,8,15,0,10,9,16,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step136258 : Forces 17 181 17 [1,3,0,0,12,8,15,0,10,9,0,14,16,6,5,2] [] Required := by
  refine priced 10000 [(2,p 0x4282d4316932620e2d0614829344718838c2),(46,p 0x4282d4316932620e29061282913c618830c2),(2,p 0x427ad43169325a0e29061282913c618830c2),(78,p 0x426ad431692e5a0e290610828f34618830c2),(321,p 0x4262d431692e520e250610828f34518828c2),(379,p 0x19316a16b495250710830d2c418820c2),(81,p 0x19316a16b495250710830b24418820c2),(308,p 0xc96b50b5a4a90838b1c318818c2),(14,p 0xb5ac89083891c318818c2),(43,p 0x2d6b1084091c318818c2),(964,p 0x5ad621081218c6)] ?_
  decide +kernel

theorem step108152 : Forces 17 181 16 [1,3,0,0,12,8,15,0,10,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136254⟩, step136255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136256⟩, True.intro⟩, True.intro⟩, step136257⟩, True.intro⟩, step136258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108153 : Forces 17 181 16 [1,3,0,0,12,8,0,15,10,9,0,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac426ad4316918b41528e612728f34618830c2),(370,p 0x1ad68b5ac78e73091c318818c2)] ?_
  decide +kernel

theorem step108154 : Forces 17 181 16 [1,3,0,0,12,8,0,0,10,9,15,14,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x10a0d6106ac735465728e612728f34618830c2),(351,p 0x10a0d6106ac6b5465528e612728f34618830c2),(526,p 0x35ad2278e73091c318818c2),(176,p 0x739c2108)] ?_
  decide +kernel

theorem step108155 : Forces 17 181 16 [1,3,0,0,12,8,0,0,10,9,0,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step87768 : Forces 17 181 15 [1,3,0,0,12,8,0,0,10,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108150⟩, step108151⟩, True.intro⟩, True.intro⟩, step108152⟩, step108153⟩, True.intro⟩, True.intro⟩, step108154⟩, True.intro⟩, step108155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87769 : Forces 17 181 15 [1,3,0,0,12,8,0,0,10,9,0,0,14,6,5,2] [] Required := by
  refine collision 4 6 12 14 20 ?_
  decide +kernel

theorem step71349 : Forces 17 181 14 [1,3,0,0,12,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87763⟩, step87764⟩, True.intro⟩, True.intro⟩, step87765⟩, step87766⟩, True.intro⟩, True.intro⟩, step87767⟩, step87768⟩, step87769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52481 : Forces 17 181 13 [1,3,0,0,12,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71349
  decide +kernel

end Pure17L181
