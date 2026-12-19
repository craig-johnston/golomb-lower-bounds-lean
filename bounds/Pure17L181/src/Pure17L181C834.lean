import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27506 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50201 : Forces 17 181 13 [1,3,11,0,0,8,0,10,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step50202 : Forces 17 181 13 [1,3,11,12,0,8,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step50203 : Forces 17 181 13 [1,3,11,0,12,8,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x86141ac4272d464c4a0b94730939478c41862083102),(193,p 0x86141ac4272d464c4a0a94730939478c41862083102),(192,p 0x86141ac426ad464c4a0a94730939478c41862083102),(192,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step69471 : Forces 17 181 14 [1,3,11,0,0,8,12,10,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69472 : Forces 17 181 14 [1,3,11,13,0,8,12,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step69473 : Forces 17 181 14 [1,3,11,0,13,8,12,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0x430a0d621396a3262502d2714930a49488e41872083902),(435,p 0x430a0d621356a3262502d2714930949478c41862083102),(652,p 0x85b35ac16b5894a42108)] ?_
  decide +kernel

theorem step69474 : Forces 17 181 14 [1,3,11,0,0,8,12,10,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step69475 : Forces 17 181 14 [1,3,11,0,0,8,12,10,0,9,13,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step69476 : Forces 17 181 14 [1,3,11,0,0,8,12,10,0,9,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step69477 : Forces 17 181 14 [1,3,11,0,0,8,12,10,0,9,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step50204 : Forces 17 181 13 [1,3,11,0,0,8,12,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69472⟩, step69473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69474⟩, True.intro⟩, step69475⟩, True.intro⟩, step69476⟩, step69477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50205 : Forces 17 181 13 [1,3,11,0,0,8,0,10,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step50206 : Forces 17 181 13 [1,3,11,0,0,8,0,10,0,9,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step50207 : Forces 17 181 13 [1,3,11,0,0,8,0,10,0,9,0,6,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x850734839874d5a8c96941524e62278c41852082902),(1,p 0x850734839874d5a8c96941524e62268a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step69478 : Forces 17 181 14 [1,3,11,0,0,8,0,10,0,9,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step69479 : Forces 17 181 14 [1,3,11,13,0,8,0,10,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step69480 : Forces 17 181 14 [1,3,11,0,13,8,0,10,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac4272d464c4a0a94730939488e41862083102),(357,p 0x2141ac4272d464c4a0a94730939478c41862083102),(715,p 0x94a439ce)] ?_
  decide +kernel

theorem step133853 : Forces 17 181 17 [1,3,11,0,0,8,13,10,0,9,0,6,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step133854 : Forces 17 181 17 [1,3,11,16,0,8,13,10,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step133855 : Forces 17 181 17 [1,3,11,0,16,8,13,10,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step133856 : Forces 17 181 17 [1,3,11,0,0,8,13,10,16,9,0,6,0,12,5,2] [] Required := by
  refine priced 10001 [(345,p 0x42835874d5a862d231682278c41862083102),(689,p 0x109cd619316a1e58841842082102),(690,p 0x366b5864b5a86922106),(690,p 0x6b5a316b1a2108)] ?_
  decide +kernel

theorem step133857 : Forces 17 181 17 [1,3,11,0,0,8,13,10,0,9,16,6,0,12,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step133858 : Forces 17 181 17 [1,3,11,0,0,8,13,10,0,9,0,6,16,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b316a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step105904 : Forces 17 181 16 [1,3,11,0,0,8,13,10,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step133853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133854⟩, step133855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133856⟩, True.intro⟩, step133857⟩, True.intro⟩, step133858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85800 : Forces 17 181 15 [1,3,11,0,0,8,13,10,0,9,0,6,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step105904
  decide +kernel

theorem step69481 : Forces 17 181 14 [1,3,11,0,0,8,13,10,0,9,0,6,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step85800
  decide +kernel

theorem step69482 : Forces 17 181 14 [1,3,11,0,0,8,0,10,13,9,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(645,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(323,p 0x109cd619316a16b49320e61a58841842082102),(322,p 0x6cd6b0c96b5111ce61a2108),(323,p 0x35ad16b5911ce61a2108)] ?_
  decide +kernel

theorem step69483 : Forces 17 181 14 [1,3,11,0,0,8,0,10,0,9,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step69484 : Forces 17 181 14 [1,3,11,0,0,8,0,10,0,9,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step50208 : Forces 17 181 13 [1,3,11,0,0,8,0,10,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step69478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69479⟩, step69480⟩, True.intro⟩, step69481⟩, True.intro⟩, step69482⟩, True.intro⟩, step69483⟩, True.intro⟩, step69484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27507 : Forces 17 181 12 [1,3,11,0,0,8,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50202⟩, step50203⟩, True.intro⟩, step50204⟩, True.intro⟩, step50205⟩, True.intro⟩, step50206⟩, True.intro⟩, step50207⟩, step50208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27508 : Forces 17 181 12 [1,3,0,11,0,8,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(46,p 0x10c2835884e5a8c98941728e622414834618830c2),(139,p 0x10c2835884d5a8c98941528e622414834618830c2),(46,p 0x10c2835884d5a8c98941528e622394834618830c2),(417,p 0x10c283587cd5a8c98941528e622394834618830c2),(139,p 0x10c283586cc5a8c94941524e61e314824418820c2),(232,p 0x10ba6b5864c5a8a94941120e61a294824418820c2),(416,p 0xe73839ce)] ?_
  decide +kernel

theorem step27509 : Forces 17 181 12 [1,3,0,0,11,8,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 115 [(2,p 0x10c2835884e5a8c98941728e61472913c618830c2),(2,p 0x10c2835884d5a8c98941728e612728f34618830c2),(2,p 0x10c2835884d5a8c98941528e612728f34618830c2),(3,p 0x10c2835874d5a8c96941524e610728f34518828c2),(1,p 0x216cd6b05ad625292239cc1c318818c2)] ?_
  decide +kernel

theorem step50209 : Forces 17 181 13 [1,3,0,0,0,8,11,10,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69485 : Forces 17 181 14 [1,3,12,0,0,8,11,10,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step69486 : Forces 17 181 14 [1,3,12,13,0,8,11,10,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step69487 : Forces 17 181 14 [1,3,12,0,13,8,11,10,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step69488 : Forces 17 181 14 [1,3,12,0,0,8,11,10,13,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69489 : Forces 17 181 14 [1,3,12,0,0,8,11,10,0,9,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69490 : Forces 17 181 14 [1,3,12,0,0,8,11,10,0,9,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step85801 : Forces 17 181 15 [1,3,12,0,0,8,11,10,0,9,0,6,0,13,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step85802 : Forces 17 181 15 [1,3,12,14,0,8,11,10,0,9,0,6,0,13,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step85803 : Forces 17 181 15 [1,3,12,0,14,8,11,10,0,9,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step85804 : Forces 17 181 15 [1,3,12,0,0,8,11,10,14,9,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step85805 : Forces 17 181 15 [1,3,12,0,0,8,11,10,0,9,14,6,0,13,5,2] [] Required := by
  refine collision 10 12 13 16 20 ?_
  decide +kernel

theorem step85806 : Forces 17 181 15 [1,3,12,0,0,8,11,10,0,9,0,6,14,13,5,2] [] Required := by
  refine collision 11 13 13 16 20 ?_
  decide +kernel

theorem step69491 : Forces 17 181 14 [1,3,12,0,0,8,11,10,0,9,0,6,0,13,5,2] [] Required := by
  refine splitGap ?_ step85801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85802⟩, step85803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85804⟩, True.intro⟩, step85805⟩, True.intro⟩, step85806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50210 : Forces 17 181 13 [1,3,12,0,0,8,11,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69486⟩, step69487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69488⟩, True.intro⟩, step69489⟩, True.intro⟩, step69490⟩, step69491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50211 : Forces 17 181 13 [1,3,0,12,0,8,11,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step50212 : Forces 17 181 13 [1,3,0,0,12,8,11,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(432,p 0x86141ac427ad46cc4a05a4e29261492913c718838c2),(109,p 0x86141ac3a6ad464b4a0524e292612928f34618830c2),(108,p 0x430a0d61b316a2e5250292712930d2c418820c2),(216,p 0x10ba6b5864b5a8a9294091c318818c2),(270,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step50213 : Forces 17 181 13 [1,3,0,0,0,8,11,10,12,9,0,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step50214 : Forces 17 181 13 [1,3,0,0,0,8,11,10,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step50215 : Forces 17 181 13 [1,3,0,0,0,8,11,10,0,9,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step50216 : Forces 17 181 13 [1,3,0,0,0,8,11,10,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step27510 : Forces 17 181 12 [1,3,0,0,0,8,11,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50210⟩, step50211⟩, step50212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50213⟩, True.intro⟩, step50214⟩, True.intro⟩, step50215⟩, step50216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27511 : Forces 17 181 12 [1,3,0,0,0,8,0,10,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(321,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(36,p 0x10c283586cc5a862d231682a51cc4cd34518828c2),(72,p 0x10c283586cc5a862d22d682a51cc4cd2c518828c2),(35,p 0x10c283586cc5a862d22d682a51cc3cd2c518828c2),(465,p 0x10c283586cc5a862d22d682a49cc3cd2c518828c2),(35,p 0x86139ac3262d42d692641cc34b24418820c2),(143,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27512 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(95,p 0x10c2835841ab20d51b31283261cc4d13c718838c2),(48,p 0x10c2835841ab20d51b31282e51cc4cf34618830c2),(238,p 0x10c2835841ab1ad51931282e51cc4cf34618830c2),(48,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(238,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(190,p 0x42e9ad61525282241cc34924418820c2),(191,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step27513 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 10000 [(229,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(571,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(57,p 0x10a0e690730d9ab51729282a49cc44b24418820c2),(57,p 0x10a0e690730d9ab51729282641cc34924418820c2),(57,p 0x10a0e690730d98b51529282641cc34924418820c2)] ?_
  decide +kernel

theorem step50217 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,9,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50218 : Forces 17 181 13 [1,3,12,0,0,8,0,10,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step50219 : Forces 17 181 13 [1,3,0,12,0,8,0,10,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(143,p 0x42835884e5a8c98941728e622414834618830c2),(428,p 0x4283587cd5a8c98941528e622394834618830c2),(143,p 0x42835874d5a8c98941528e622394834518828c2),(143,p 0x42735864c5a8a94941320e61a294824418820c2),(143,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step50220 : Forces 17 181 13 [1,3,0,0,12,8,0,10,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(258,p 0x42835884d5a8c98941728e612729134618830c2),(194,p 0x42835884d5a8c98941728e612728f34618830c2),(193,p 0x42835884d5a8c98941528e612728f34618830c2),(65,p 0x42835884d5a8c96941528e610728f34618830c2),(64,p 0x42835864c5a8a94941320e610728d24418820c2),(129,p 0x1b35ac16b5894a488e73091c318818c2)] ?_
  decide +kernel

theorem step69492 : Forces 17 181 14 [1,3,0,0,0,8,12,10,0,9,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step69493 : Forces 17 181 14 [1,3,13,0,0,8,12,10,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step85807 : Forces 17 181 15 [1,3,0,13,0,8,12,10,0,9,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step85808 : Forces 17 181 15 [1,3,14,13,0,8,12,10,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step85809 : Forces 17 181 15 [1,3,0,13,14,8,12,10,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step85810 : Forces 17 181 15 [1,3,0,13,0,8,12,10,14,9,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(94,p 0x10a0d621416a1ab48c5a062ce31662641483c718838c2),(496,p 0x42835874d5a862d2316822394834618830c2),(271,p 0x2141ac3662d431691e314824418820c2),(169,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85811 : Forces 17 181 15 [1,3,0,13,0,8,12,10,0,9,14,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step85812 : Forces 17 181 15 [1,3,0,13,0,8,12,10,0,9,0,6,14,11,5,2] [] Required := by
  refine collision 5 8 12 15 30 ?_
  decide +kernel

theorem step69494 : Forces 17 181 14 [1,3,0,13,0,8,12,10,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step85807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85808⟩, True.intro⟩, step85809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85810⟩, True.intro⟩, step85811⟩, True.intro⟩, step85812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69495 : Forces 17 181 14 [1,3,0,0,13,8,12,10,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(140,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(141,p 0x2141ac427ad46cc4a05a4e292614929134618830c2),(140,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(175,p 0x2141ac3e6ad464c4a0524e292612929134618830c2),(106,p 0x8506b0c98b515292812938d24418820c2),(596,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step69496 : Forces 17 181 14 [1,3,0,0,0,8,12,10,13,9,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step69497 : Forces 17 181 14 [1,3,0,0,0,8,12,10,0,9,13,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step69498 : Forces 17 181 14 [1,3,0,0,0,8,12,10,0,9,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 11 14 30 ?_
  decide +kernel

theorem step50221 : Forces 17 181 13 [1,3,0,0,0,8,12,10,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step69492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69493⟩, step69494⟩, step69495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69496⟩, True.intro⟩, step69497⟩, True.intro⟩, step69498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50222 : Forces 17 181 13 [1,3,0,0,0,8,0,10,12,9,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(426,p 0x4283587cd5a862d231682a51cc44f34618830c2),(141,p 0x42835874d5a862d231682a51cc44d2c518828c2),(284,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(71,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(142,p 0x1ad6992d6a2239cc3491c318818c2),(71,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step50223 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,9,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step50224 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,9,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step27514 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step50217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50218⟩, step50219⟩, step50220⟩, True.intro⟩, step50221⟩, True.intro⟩, step50222⟩, True.intro⟩, step50223⟩, True.intro⟩, step50224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11088 : Forces 17 181 11 [1,3,0,0,0,8,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27507⟩, step27508⟩, step27509⟩, True.intro⟩, step27510⟩, True.intro⟩, step27511⟩, True.intro⟩, step27512⟩, True.intro⟩, step27513⟩, step27514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27515 : Forces 17 181 12 [1,3,0,0,0,8,0,0,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x218506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x218506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x2184d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x426b5a64b5a88a239cc3491c318818c2),(2,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step50225 : Forces 17 181 13 [1,3,11,0,0,8,0,0,10,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step50226 : Forces 17 181 13 [1,3,11,12,0,8,0,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step50227 : Forces 17 181 13 [1,3,11,0,12,8,0,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(393,p 0x86141ac4272d4356932a94730939478c41862083102),(337,p 0x86141ac366ad431692ea94730939478c41862083102),(113,p 0x216cd6b0c96b5114473982108),(112,p 0x84d6b4c96b5114473982108),(112,p 0x2135ad16b5913c73982108),(169,p 0x84d6b45ad644739c2108),(112,p 0x426b5a2d6b2239ce)] ?_
  decide +kernel

theorem step69499 : Forces 17 181 14 [1,3,11,0,0,8,12,0,10,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step69500 : Forces 17 181 14 [1,3,11,13,0,8,12,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(111,p 0x430a0d621356a1ab4992d071483111ca40e51862883142),(778,p 0x430a0d61b356a18b497290714830f1ca40c51852882942),(111,p 0x85b35ac3262d44c841c314a),(444,p 0x2135ad18b588420294a)] ?_
  decide +kernel

theorem step69501 : Forces 17 181 14 [1,3,11,0,13,8,12,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x430a0d621356a18b499290714830941478c41862083102),(1,p 0x739c)] ?_
  decide +kernel

theorem step69502 : Forces 17 181 14 [1,3,11,0,0,8,12,13,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x218506b109ab50c5a462d02d672678c41862083102),(416,p 0x10c283586cc5a862d22d682268a41852082902),(417,p 0x42d9ad60c5ac5922106)] ?_
  decide +kernel

theorem step69503 : Forces 17 181 14 [1,3,11,0,0,8,12,0,10,9,13,6,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step69504 : Forces 17 181 14 [1,3,11,0,0,8,12,0,10,9,0,6,13,0,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step69505 : Forces 17 181 14 [1,3,11,0,0,8,12,0,10,9,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step50228 : Forces 17 181 13 [1,3,11,0,0,8,12,0,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step69499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69500⟩, step69501⟩, True.intro⟩, True.intro⟩, step69502⟩, True.intro⟩, True.intro⟩, step69503⟩, True.intro⟩, step69504⟩, step69505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50229 : Forces 17 181 13 [1,3,11,0,0,8,0,12,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step50230 : Forces 17 181 13 [1,3,11,0,0,8,0,0,10,9,12,6,0,0,5,2] [] Required := by
  refine priced 10000 [(103,p 0x86141ac20d5906a86b526592ce62678e41872083902),(512,p 0x86141ac20d58d6a86b5265728e62278c41862083102),(308,p 0x10b66b584d11ce61a48841842082102),(308,p 0x426b5a4511ce61a2108),(154,p 0x109ad6911ce7162108)] ?_
  decide +kernel

theorem step50231 : Forces 17 181 13 [1,3,11,0,0,8,0,0,10,9,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0x850734839884d5a86ad265528e62678c41862083102),(141,p 0x850734839874d5a862d25d528e62278c41852082902),(422,p 0x850734839874d5a862d25d524e62278c41852082902),(141,p 0x850734839874d5a862d255524e62268a41852082902),(141,p 0x85073483986cd5a862d255524e61e58841842082102),(141,p 0x39ce)] ?_
  decide +kernel

theorem step50232 : Forces 17 181 13 [1,3,11,0,0,8,0,0,10,9,0,6,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step27516 : Forces 17 181 12 [1,3,11,0,0,8,0,0,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50226⟩, step50227⟩, True.intro⟩, step50228⟩, step50229⟩, True.intro⟩, True.intro⟩, step50230⟩, True.intro⟩, step50231⟩, step50232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27517 : Forces 17 181 12 [1,3,0,11,0,8,0,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(160,p 0x10c2835884e5a86ad265728e622394834618830c2),(399,p 0x10c2835874d5a862d265528e622394834618830c2),(100,p 0x10c283586cc5a862d255524e61e31482c518828c2),(379,p 0x10c2735864c5a862d255320e61e314824418820c2),(20,p 0x216cd6b0c98b513447398314a24418820c2)] ?_
  decide +kernel

theorem step27518 : Forces 17 181 12 [1,3,0,0,11,8,0,0,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step27519 : Forces 17 181 12 [1,3,0,0,0,8,11,0,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step27520 : Forces 17 181 12 [1,3,0,0,0,8,0,11,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(321,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(36,p 0x10c283586cc5a862d231682a51cc4cd34518828c2),(72,p 0x10c283586cc5a862d22d682a51cc4cd2c518828c2),(35,p 0x10c283586cc5a862d22d682a51cc3cd2c518828c2),(465,p 0x10c283586cc5a862d22d682a49cc3cd2c518828c2),(35,p 0x86139ac3262d42d692641cc34b24418820c2),(143,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27521 : Forces 17 181 12 [1,3,0,0,0,8,0,0,10,9,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(91,p 0x10c2835841ab20d50f6a4db261cc4d13c718838c2),(92,p 0x10c2835841ab20d50e6a4cb261cc4cf3c718838c2),(274,p 0x86141ac20d58d6a8cae51cc4cf34618830c2),(182,p 0x86141ac20d58d6a8bae51cc44f34618830c2),(92,p 0x216cd6b09a239cc34924418820c2),(411,p 0x2135ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step27522 : Forces 17 181 12 [1,3,0,0,0,8,0,0,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 122 [(1,p 0x10a0e69073109ab50c5a4cae51cc4cf34618830c2),(9,p 0x10a0e690730e9ab50c5a4baa49cc44f34518828c2),(2,p 0x10a0e690730e9ab50c5a4aaa49cc3cb24418820c2),(3,p 0x739c18c6)] ?_
  decide +kernel

theorem step50233 : Forces 17 181 13 [1,3,0,0,0,8,0,0,10,9,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step50234 : Forces 17 181 13 [1,3,12,0,0,8,0,0,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step50235 : Forces 17 181 13 [1,3,0,12,0,8,0,0,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x4283587cd5a862d265528e622394834618830c2),(555,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step50236 : Forces 17 181 13 [1,3,0,0,12,8,0,0,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a86ad265528e614728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step69506 : Forces 17 181 14 [1,3,0,0,0,8,12,0,10,9,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step69507 : Forces 17 181 14 [1,3,13,0,0,8,12,0,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step85813 : Forces 17 181 15 [1,3,0,13,0,8,12,0,10,9,0,6,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step85814 : Forces 17 181 15 [1,3,14,13,0,8,12,0,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step85815 : Forces 17 181 15 [1,3,0,13,14,8,12,0,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(123,p 0x10a0d621416a1ab499310716830941442083c718838c2),(41,p 0x8506b109cb50c5a4c96838a4184a0a34618830c2),(16,p 0x8506b109cb50c5a4c96838a418420a34618830c2),(106,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(58,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(90,p 0x8506b0f9ab50c5a4c94838a418420a34618830c2),(16,p 0x8506b0f9ab50c5a4c94838a418420a34518828c2),(344,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(24,p 0x4283586cc5a862d254a41c4a0c2c418820c2),(115,p 0xd9ad6192d6a26420e24318818c2),(24,p 0x6b5a316b22420e24318818c2),(33,p 0x6b5a316b22420e1c318818c2),(25,p 0x316b22420e1c318818c2),(90,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step85816 : Forces 17 181 15 [1,3,0,13,0,8,12,14,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(94,p 0x10a0d621416a1ab48c5a062ce31662641483c718838c2),(496,p 0x42835874d5a862d2316822394834618830c2),(271,p 0x2141ac3662d431691e314824418820c2),(169,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step85817 : Forces 17 181 15 [1,3,0,13,0,8,12,0,10,9,14,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step85818 : Forces 17 181 15 [1,3,0,13,0,8,12,0,10,9,0,6,14,11,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step69508 : Forces 17 181 14 [1,3,0,13,0,8,12,0,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step85813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85814⟩, True.intro⟩, step85815⟩, True.intro⟩, True.intro⟩, step85816⟩, True.intro⟩, True.intro⟩, step85817⟩, True.intro⟩, step85818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69509 : Forces 17 181 14 [1,3,0,0,13,8,12,0,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(84,p 0x2141ac4282d4396932620e29061482913c718838c2),(335,p 0x2141ac4282d43569325a0e29061482913c718838c2),(210,p 0x2141ac3662d431692a520e290612828f2c518828c2),(42,p 0x2141ac3662d431692a520e250610828d24418820c2),(524,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step69510 : Forces 17 181 14 [1,3,0,0,0,8,12,13,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(690,p 0x8506b0e9ab50c5a45ad044f34518828c2),(344,p 0x42735864c5a862d23cd24418820c2),(345,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step69511 : Forces 17 181 14 [1,3,0,0,0,8,12,0,10,9,13,6,0,11,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step69512 : Forces 17 181 14 [1,3,0,0,0,8,12,0,10,9,0,6,13,11,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step50237 : Forces 17 181 13 [1,3,0,0,0,8,12,0,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step69506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69507⟩, step69508⟩, step69509⟩, True.intro⟩, True.intro⟩, step69510⟩, True.intro⟩, True.intro⟩, step69511⟩, True.intro⟩, step69512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50238 : Forces 17 181 13 [1,3,0,0,0,8,0,12,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(426,p 0x4283587cd5a862d231682a51cc44f34618830c2),(141,p 0x42835874d5a862d231682a51cc44d2c518828c2),(284,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(71,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(142,p 0x1ad6992d6a2239cc3491c318818c2),(71,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step50239 : Forces 17 181 13 [1,3,0,0,0,8,0,0,10,9,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step50240 : Forces 17 181 13 [1,3,0,0,0,8,0,0,10,9,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step27523 : Forces 17 181 12 [1,3,0,0,0,8,0,0,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step50233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50234⟩, step50235⟩, step50236⟩, True.intro⟩, step50237⟩, step50238⟩, True.intro⟩, True.intro⟩, step50239⟩, True.intro⟩, step50240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11089 : Forces 17 181 11 [1,3,0,0,0,8,0,0,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27516⟩, step27517⟩, step27518⟩, True.intro⟩, step27519⟩, step27520⟩, True.intro⟩, True.intro⟩, step27521⟩, True.intro⟩, step27522⟩, step27523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11090 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(187,p 0x218506b0835641aa36cb261cc4d13c718838c2),(21,p 0x218506b0835635aa32cae51cc4cf34618830c2),(249,p 0x218506b0835635aa32cae51cc44f34618830c2),(166,p 0x218506b0835635aa32bae51cc44f34618830c2),(62,p 0x218506b0735635aa32baa49cc3cd2c518828c2),(21,p 0x85b35ac2a9a241cc2c924418820c2),(426,p 0x84d6b49a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11091 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 10000 [(60,p 0x2141cd20e621396a36cae51cc54f34618830c2),(59,p 0x2141cd20e621356a32cae51cc4cf34618830c2),(60,p 0x2141cd20e621356a32caa51cc4cf34618830c2),(40,p 0x2141cd20e61d356a32baa51cc44f34518828c2),(596,p 0x2141cd20e61d356a32baa49cc44f34518828c2),(40,p 0x2141cd20e61b356a2eaaa49cc44b24418820c2),(79,p 0x2141cd20e61b356a2eaa641cc34924418820c2),(40,p 0x2141cd20e61b316a2eaa641cc34924418820c2),(20,p 0x842018c6)] ?_
  decide +kernel

end Pure17L181
