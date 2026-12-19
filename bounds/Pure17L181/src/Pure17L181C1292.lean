import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56508 : Forces 17 181 13 [1,6,0,0,0,0,0,10,0,4,0,9,0,8,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step56509 : Forces 17 181 13 [1,6,12,0,0,0,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 9998 [(588,p 0x8506b0d9ab5192d282a8a268a41852082902),(588,p 0x84f6b0c98b51729282289a58841842082102),(1765,p 0x5ad625291e6962108),(1177,p 0x79a294a)] ?_
  decide +kernel

theorem step56510 : Forces 17 181 13 [1,6,0,12,0,0,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 9999 [(105,p 0x8506b10a0b51931282eaa641483c618830c2),(70,p 0x8506b109eb51931282eaa641483c618830c2),(106,p 0x8506b109eb51931282eaa2414834618830c2),(70,p 0x8506b0e9ab51931282eaa2414834618830c2),(175,p 0x8506b0d9ab51931282aaa2394834518828c2),(351,p 0x8506b0d98b5192d282a89e31482c518828c2),(702,p 0x3c631818c6)] ?_
  decide +kernel

theorem step56511 : Forces 17 181 13 [1,6,0,0,12,0,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10002 [(286,p 0x8506b10a0b51b312832a9462913c618830c2),(571,p 0x8506b0d98b5192d282a890628d34518828c2),(572,p 0x3c631818c6)] ?_
  decide +kernel

theorem step93032 : Forces 17 181 15 [1,6,0,0,0,12,0,10,0,4,0,9,0,8,3,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step117641 : Forces 17 181 16 [1,6,14,0,0,12,0,10,0,4,0,9,0,8,3,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step148844 : Forces 17 181 17 [1,6,14,15,0,12,0,10,0,4,0,9,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b9473131ca40c51862883142),(4,p 0x2141ac426ad464b4a0b9473111ca40c51862883142),(12,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(8,p 0x426b5864c5a8b94941320e61e2948),(4,p 0x6b5a64b5a85252447398314a),(2,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step148845 : Forces 17 181 17 [1,6,14,15,16,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 9997 [(238,p 0x2141ac427ad464c4a0b94730839441c8),(714,p 0x10a0d61b316a325a5054839841ca),(477,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step170025 : Forces 17 181 18 [1,6,14,15,0,12,16,10,0,4,0,9,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step170026 : Forces 17 181 18 [1,6,14,15,17,12,16,10,0,4,0,9,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step170027 : Forces 17 181 18 [1,6,14,15,0,12,16,10,17,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step170028 : Forces 17 181 18 [1,6,14,15,0,12,16,10,0,4,17,9,0,8,3,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step170029 : Forces 17 181 18 [1,6,14,15,0,12,16,10,0,4,0,9,17,8,3,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step148846 : Forces 17 181 17 [1,6,14,15,0,12,16,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step170025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170027⟩, True.intro⟩, step170028⟩, True.intro⟩, step170029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148847 : Forces 17 181 17 [1,6,14,15,0,12,0,10,16,4,0,9,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step148848 : Forces 17 181 17 [1,6,14,15,0,12,0,10,0,4,16,9,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 29 ?_
  decide +kernel

theorem step148849 : Forces 17 181 17 [1,6,14,15,0,12,0,10,0,4,0,9,16,8,3,2] [] Required := by
  refine collision 2 4 12 16 29 ?_
  decide +kernel

theorem step117642 : Forces 17 181 16 [1,6,14,15,0,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step148844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148845⟩, True.intro⟩, step148846⟩, True.intro⟩, step148847⟩, True.intro⟩, step148848⟩, True.intro⟩, step148849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148850 : Forces 17 181 17 [1,6,14,0,15,12,0,10,0,4,0,9,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step148851 : Forces 17 181 17 [1,6,14,16,15,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 9997 [(238,p 0x2141ac427ad464c4a0b94730839441c8),(714,p 0x10a0d61b316a325a5054839841ca),(477,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step170030 : Forces 17 181 18 [1,6,14,0,15,12,16,10,0,4,0,9,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step170031 : Forces 17 181 18 [1,6,14,17,15,12,16,10,0,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 4 5 8 38 ?_
  decide +kernel

theorem step170032 : Forces 17 181 18 [1,6,14,0,15,12,16,10,17,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step170033 : Forces 17 181 18 [1,6,14,0,15,12,16,10,0,4,17,9,0,8,3,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step170034 : Forces 17 181 18 [1,6,14,0,15,12,16,10,0,4,0,9,17,8,3,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step148852 : Forces 17 181 17 [1,6,14,0,15,12,16,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step170030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170032⟩, True.intro⟩, step170033⟩, True.intro⟩, step170034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148853 : Forces 17 181 17 [1,6,14,0,15,12,0,10,16,4,0,9,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step148854 : Forces 17 181 17 [1,6,14,0,15,12,0,10,0,4,16,9,0,8,3,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step148855 : Forces 17 181 17 [1,6,14,0,15,12,0,10,0,4,0,9,16,8,3,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step117643 : Forces 17 181 16 [1,6,14,0,15,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step148850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148851⟩, True.intro⟩, True.intro⟩, step148852⟩, True.intro⟩, step148853⟩, True.intro⟩, step148854⟩, True.intro⟩, step148855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148856 : Forces 17 181 17 [1,6,14,0,0,12,15,10,0,4,0,9,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148857 : Forces 17 181 17 [1,6,14,16,0,12,15,10,0,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step170035 : Forces 17 181 18 [1,6,14,0,16,12,15,10,0,4,0,9,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step170036 : Forces 17 181 18 [1,6,14,17,16,12,15,10,0,4,0,9,0,8,3,2] [] Required := by
  refine collision 1 4 5 8 37 ?_
  decide +kernel

theorem step170037 : Forces 17 181 18 [1,6,14,0,16,12,15,10,17,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step170038 : Forces 17 181 18 [1,6,14,0,16,12,15,10,0,4,17,9,0,8,3,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step170039 : Forces 17 181 18 [1,6,14,0,16,12,15,10,0,4,0,9,17,8,3,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step148858 : Forces 17 181 17 [1,6,14,0,16,12,15,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step170035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170037⟩, True.intro⟩, step170038⟩, True.intro⟩, step170039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148859 : Forces 17 181 17 [1,6,14,0,0,12,15,10,16,4,0,9,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step148860 : Forces 17 181 17 [1,6,14,0,0,12,15,10,0,4,16,9,0,8,3,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step148861 : Forces 17 181 17 [1,6,14,0,0,12,15,10,0,4,0,9,16,8,3,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step117644 : Forces 17 181 16 [1,6,14,0,0,12,15,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step148856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148857⟩, step148858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148859⟩, True.intro⟩, step148860⟩, True.intro⟩, step148861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117645 : Forces 17 181 16 [1,6,14,0,0,12,0,10,15,4,0,9,0,8,3,2] [] Required := by
  refine priced 10001 [(769,p 0x2141ac3662d4316916b41520e61e68a41842082102),(385,p 0x10a0d619316a16b49520e61e68a41842082102),(1923,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step117646 : Forces 17 181 16 [1,6,14,0,0,12,0,10,0,4,15,9,0,8,3,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d5906a8c98941728e62288c41862083102),(588,p 0x35ad14948f1ce6162108),(1177,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step117647 : Forces 17 181 16 [1,6,14,0,0,12,0,10,0,4,0,9,15,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step93033 : Forces 17 181 15 [1,6,14,0,0,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step117641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117642⟩, step117643⟩, True.intro⟩, step117644⟩, True.intro⟩, step117645⟩, True.intro⟩, step117646⟩, True.intro⟩, step117647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117648 : Forces 17 181 16 [1,6,0,14,0,12,0,10,0,4,0,9,0,8,3,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step148862 : Forces 17 181 17 [1,6,15,14,0,12,0,10,0,4,0,9,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b9473131ca40c51862883142),(4,p 0x2141ac426ad464b4a0b9473111ca40c51862883142),(12,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(8,p 0x426b5864c5a8b94941320e61e2948),(4,p 0x6b5a64b5a85252447398314a),(2,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step148863 : Forces 17 181 17 [1,6,15,14,16,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 9997 [(169,p 0x2141ac4282d464c4a0b94730839441c8),(622,p 0x2141ac3a6ad464c4a0a94730839439c8),(56,p 0x10a0d619316a2e52504c839839ca)] ?_
  decide +kernel

theorem step170040 : Forces 17 181 18 [1,6,15,14,0,12,16,10,0,4,0,9,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step170041 : Forces 17 181 18 [1,6,15,14,17,12,16,10,0,4,0,9,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step170042 : Forces 17 181 18 [1,6,15,14,0,12,16,10,17,4,0,9,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step170043 : Forces 17 181 18 [1,6,15,14,0,12,16,10,0,4,17,9,0,8,3,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step170044 : Forces 17 181 18 [1,6,15,14,0,12,16,10,0,4,0,9,17,8,3,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step148864 : Forces 17 181 17 [1,6,15,14,0,12,16,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step170040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170042⟩, True.intro⟩, step170043⟩, True.intro⟩, step170044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148865 : Forces 17 181 17 [1,6,15,14,0,12,0,10,16,4,0,9,0,8,3,2] [] Required := by
  refine priced 9998 [(370,p 0x10a0d61d356a18b48c5a0a9473111ca40c51862883142),(741,p 0x2141ac3262d431692a41cc3c62902946),(741,p 0xb96b50739c294a)] ?_
  decide +kernel

theorem step148866 : Forces 17 181 17 [1,6,15,14,0,12,0,10,0,4,16,9,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 29 ?_
  decide +kernel

theorem step148867 : Forces 17 181 17 [1,6,15,14,0,12,0,10,0,4,0,9,16,8,3,2] [] Required := by
  refine collision 2 4 12 16 29 ?_
  decide +kernel

theorem step117649 : Forces 17 181 16 [1,6,15,14,0,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step148862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148863⟩, True.intro⟩, step148864⟩, True.intro⟩, step148865⟩, True.intro⟩, step148866⟩, True.intro⟩, step148867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117650 : Forces 17 181 16 [1,6,0,14,15,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10002 [(270,p 0x2141ac4282d464c4a0b94730a39441c83c618830c2),(271,p 0x2141ac3a6ad464c4a0a94730839439c834618830c2),(270,p 0x2141ac366ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step117651 : Forces 17 181 16 [1,6,0,14,0,12,15,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10001 [(341,p 0x2141ac427ad464c4a05a4e292622414834618830c2),(398,p 0x2141ac366ad464c4a0524e292622394834518828c2),(113,p 0x10a0d619316a2e525029271e31482c418820c2),(171,p 0x529418c6)] ?_
  decide +kernel

theorem step117652 : Forces 17 181 16 [1,6,0,14,0,12,0,10,15,4,0,9,0,8,3,2] [] Required := by
  refine priced 10002 [(103,p 0x2141ac4272d4316918b41728e622394834618830c2),(619,p 0x2141ac366ad4316918b41528e622394834518828c2),(103,p 0x2141ac3262d4316916b41520e61e31482c418820c2),(309,p 0x109ad619316a16b49120e61a314824418820c2)] ?_
  decide +kernel

theorem step117653 : Forces 17 181 16 [1,6,0,14,0,12,0,10,0,4,15,9,0,8,3,2] [] Required := by
  refine priced 10001 [(625,p 0x2141ac20d5906a8c98941728e622414834618830c2),(313,p 0x14948739c294a1c318818c2),(625,p 0x29290e738529418c6),(937,p 0x739c18c6)] ?_
  decide +kernel

theorem step117654 : Forces 17 181 16 [1,6,0,14,0,12,0,10,0,4,0,9,15,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step93034 : Forces 17 181 15 [1,6,0,14,0,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step117648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117649⟩, True.intro⟩, step117650⟩, True.intro⟩, step117651⟩, True.intro⟩, step117652⟩, True.intro⟩, step117653⟩, True.intro⟩, step117654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93035 : Forces 17 181 15 [1,6,0,0,14,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 9996 [(333,p 0x4283588505a8c98941728e612729134618830c2),(167,p 0x4283586cd5a8c98941528e610728f34518828c2),(333,p 0x4283586cc5a8c96941524e610728d2c518828c2),(500,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step117655 : Forces 17 181 16 [1,6,0,0,0,12,14,10,0,4,0,9,0,8,3,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step148868 : Forces 17 181 17 [1,6,15,0,0,12,14,10,0,4,0,9,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step170045 : Forces 17 181 18 [1,6,15,16,0,12,14,10,0,4,0,9,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step176602 : Forces 17 181 19 [1,6,15,16,17,12,14,10,0,4,0,9,0,8,3,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step176603 : Forces 17 181 19 [1,6,15,16,17,12,14,10,18,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step176604 : Forces 17 181 19 [1,6,15,16,17,12,14,10,0,4,18,9,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 31 ?_
  decide +kernel

theorem step176605 : Forces 17 181 19 [1,6,15,16,17,12,14,10,0,4,0,9,18,8,3,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step170046 : Forces 17 181 18 [1,6,15,16,17,12,14,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step176602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176603⟩, True.intro⟩, step176604⟩, True.intro⟩, step176605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170047 : Forces 17 181 18 [1,6,15,16,0,12,14,10,17,4,0,9,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step170048 : Forces 17 181 18 [1,6,15,16,0,12,14,10,0,4,17,9,0,8,3,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step170049 : Forces 17 181 18 [1,6,15,16,0,12,14,10,0,4,0,9,17,8,3,2] [] Required := by
  refine collision 1 4 11 15 37 ?_
  decide +kernel

theorem step148869 : Forces 17 181 17 [1,6,15,16,0,12,14,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step170045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170047⟩, True.intro⟩, step170048⟩, True.intro⟩, step170049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170050 : Forces 17 181 18 [1,6,15,0,16,12,14,10,0,4,0,9,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step176606 : Forces 17 181 19 [1,6,15,17,16,12,14,10,0,4,0,9,0,8,3,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step176607 : Forces 17 181 19 [1,6,15,17,16,12,14,10,18,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step176608 : Forces 17 181 19 [1,6,15,17,16,12,14,10,0,4,18,9,0,8,3,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step176609 : Forces 17 181 19 [1,6,15,17,16,12,14,10,0,4,0,9,18,8,3,2] [] Required := by
  refine collision 5 7 12 14 26 ?_
  decide +kernel

theorem step170051 : Forces 17 181 18 [1,6,15,17,16,12,14,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step176606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176607⟩, True.intro⟩, step176608⟩, True.intro⟩, step176609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170052 : Forces 17 181 18 [1,6,15,0,16,12,14,10,17,4,0,9,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step170053 : Forces 17 181 18 [1,6,15,0,16,12,14,10,0,4,17,9,0,8,3,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step170054 : Forces 17 181 18 [1,6,15,0,16,12,14,10,0,4,0,9,17,8,3,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step148870 : Forces 17 181 17 [1,6,15,0,16,12,14,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step170050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170052⟩, True.intro⟩, step170053⟩, True.intro⟩, step170054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148871 : Forces 17 181 17 [1,6,15,0,0,12,14,10,16,4,0,9,0,8,3,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step148872 : Forces 17 181 17 [1,6,15,0,0,12,14,10,0,4,16,9,0,8,3,2] [] Required := by
  refine priced 9998 [(476,p 0x10a0d6106ac835464c4a05a4e29262288c41862083102),(238,p 0x2135ac2e525025271e58841842082102),(1191,p 0x6b5a29291a2108)] ?_
  decide +kernel

theorem step148873 : Forces 17 181 17 [1,6,15,0,0,12,14,10,0,4,0,9,16,8,3,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step117656 : Forces 17 181 16 [1,6,15,0,0,12,14,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step148868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148869⟩, step148870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148871⟩, True.intro⟩, step148872⟩, True.intro⟩, step148873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117657 : Forces 17 181 16 [1,6,0,15,0,12,14,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10001 [(341,p 0x2141ac427ad464c4a05a4e292622414834618830c2),(398,p 0x2141ac366ad464c4a0524e292622394834518828c2),(113,p 0x10a0d619316a2e525029271e31482c418820c2),(171,p 0x529418c6)] ?_
  decide +kernel

theorem step117658 : Forces 17 181 16 [1,6,0,0,15,12,14,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10001 [(449,p 0x2141ac4282d464c4a05a4e29261492913c618830c2),(256,p 0x10a0d61b316a325a50292714930f34518828c2),(64,p 0x8506b0c98b517292814938d2c418820c2)] ?_
  decide +kernel

theorem step117659 : Forces 17 181 16 [1,6,0,0,0,12,14,10,15,4,0,9,0,8,3,2] [] Required := by
  refine priced 50 [(1,p 0x2141ac4282d4356918b40c59c5acc5513c618830c2),(3,p 0x8506b0e9ab50c5a45ad044f34518828c2)] ?_
  decide +kernel

theorem step117660 : Forces 17 181 16 [1,6,0,0,0,12,14,10,0,4,15,9,0,8,3,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step117661 : Forces 17 181 16 [1,6,0,0,0,12,14,10,0,4,0,9,15,8,3,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step93036 : Forces 17 181 15 [1,6,0,0,0,12,14,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step117655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117656⟩, step117657⟩, step117658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117659⟩, True.intro⟩, step117660⟩, True.intro⟩, step117661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93037 : Forces 17 181 15 [1,6,0,0,0,12,0,10,14,4,0,9,0,8,3,2] [] Required := by
  refine priced 10003 [(260,p 0x4283588505a86ad231682e51cc55134618830c2),(649,p 0x42835864c5a862d22d682a41cc3cd2c418820c2),(390,p 0x6b5a5cb5a839ce3491c318818c2),(1169,p 0x739c59218c6)] ?_
  decide +kernel

theorem step93038 : Forces 17 181 15 [1,6,0,0,0,12,0,10,0,4,14,9,0,8,3,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d51931282e51cc45134618830c2),(1,p 0x6b5a29292239cc2c91c318818c2),(1,p 0x94a439ce2c91c318818c2),(3,p 0x739c59218c6)] ?_
  decide +kernel

theorem step93039 : Forces 17 181 15 [1,6,0,0,0,12,0,10,0,4,0,9,14,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step73591 : Forces 17 181 14 [1,6,0,0,0,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step93032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93033⟩, step93034⟩, step93035⟩, True.intro⟩, step93036⟩, True.intro⟩, step93037⟩, True.intro⟩, step93038⟩, True.intro⟩, step93039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56512 : Forces 17 181 13 [1,6,0,0,0,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine advance 13 16 ?_ step73591
  decide +kernel

theorem step56513 : Forces 17 181 13 [1,6,0,0,0,0,12,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 9997 [(238,p 0x8506b10a0b51931281893954d134618830c2),(476,p 0x8506b0d98b5192d2814939344d2c518828c2),(238,p 0x8506b0c98b51729281493913cd2c418820c2),(715,p 0x2d6b1a59218c6),(476,p 0x631818c6)] ?_
  decide +kernel

theorem step56514 : Forces 17 181 13 [1,6,0,0,0,0,0,10,12,4,0,9,0,8,3,2] [] Required := by
  refine priced 9999 [(222,p 0x8506b10a0b50f5a46ad065755134618830c2),(667,p 0x8506b0c98b50c5a45ad055134d2c418820c2),(222,p 0xd6b45ad63cd2c91c318818c2),(2000,p 0x79a59218c6)] ?_
  decide +kernel

theorem step56515 : Forces 17 181 13 [1,6,0,0,0,0,0,10,0,4,12,9,0,8,3,2] [] Required := by
  refine priced 33 [(2,p 0x8506b0835641aa32625065545134618830c2),(1,p 0xd6b44a5244d2c91c318818c2),(1,p 0x4a5244d2c91c318818c2),(1,p 0x4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step56516 : Forces 17 181 13 [1,6,0,0,0,0,0,10,0,4,0,9,12,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step31028 : Forces 17 181 12 [1,6,0,0,0,0,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step56508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56509⟩, step56510⟩, step56511⟩, step56512⟩, step56513⟩, True.intro⟩, step56514⟩, True.intro⟩, step56515⟩, True.intro⟩, step56516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13670 : Forces 17 181 11 [1,6,0,0,0,0,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine advance 13 15 ?_ step31028
  decide +kernel

theorem step13671 : Forces 17 181 11 [1,6,0,0,0,0,0,0,10,4,0,9,0,8,3,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b4975513cd2c418820c2),(1,p 0x2d6b2279a59218c6),(1,p 0x79a59218c6)] ?_
  decide +kernel

theorem step13672 : Forces 17 181 11 [1,6,0,0,0,0,0,0,0,4,10,9,0,8,3,2] [] Required := by
  refine priced 10004 [(561,p 0x10a0d6106ac835465965545134618830c2),(374,p 0x6b5a55144f3491c318818c2),(373,p 0x6b5a5513cd2c91c318818c2),(281,p 0x6b5a4d13cd2c91c318818c2),(187,p 0x1344f18c61218c6),(187,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step13673 : Forces 17 181 11 [1,6,0,0,0,0,0,0,0,4,0,9,10,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x426ad46595d54cf34618830c2),(4,p 0x426ad46575d544f34618830c2),(12,p 0x3a6ad465755344f34518828c2),(8,p 0x3262d45d54d13cb24418820c2),(4,p 0x325ad455144f3491c318818c2),(2,p 0x5ad64d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step4775 : Forces 17 181 10 [1,6,0,0,0,0,0,0,0,4,0,0,9,8,3,2] [] Required := by
  refine priced 10000 [(148,p 0x10c282d46595d54cf34618830c2),(51,p 0x10c26ad46575d544f34618830c2),(100,p 0x10be62d46575d344f34518828c2),(244,p 0x10ba62d465755344f34518828c2),(99,p 0x10ba62d465755344f2c518828c2),(300,p 0xeb262d45d54d13cd24418820c2),(191,p 0xcb25ad455344f34b24318818c2),(4,p 0xcb25ad455344f34b1c318818c2),(4,p 0xcb25ad455144f34b1c318818c2),(144,p 0xcb25ad455144f3491c318818c2),(78,p 0x325ad64d13cd2c91c318818c2),(27,p 0x64b5ac9a279a59218c6)] ?_
  decide +kernel

theorem step1521 : Forces 17 181 8 [1,0,6,0,0,0,0,0,0,4,0,0,0,0,3,2] [7] Required := by
  refine priced 282 [(4,p 0x10c30c26ad46595d54cf18831a3082),(4,p 0x10c30c26ad46575d544f18831a3082),(12,p 0x10c30ba6ad465755344f1883162882),(8,p 0x10c2db262d45d54d13cb1083122082),(4,p 0x42db2c96b5154513cd10840e1882),(2,p 0x10b6c96b59344f34b10840e1882),(17,p 0xa1082)] ?_
  decide +kernel

theorem step4776 : Forces 17 181 10 [1,7,6,0,0,0,0,0,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 282 [(4,p 0x861861356a32caeaa678c41862083102),(4,p 0x861861356a32baeaa278c41862083102),(12,p 0x86185d356a32baa9a278c41852082902),(8,p 0x8616d9316a2eaa689e58841842082102),(4,p 0x85b6592d6a2a8a279a2108),(2,p 0x216d92d6b2689e6962108)] ?_
  decide +kernel

theorem step4777 : Forces 17 181 10 [1,7,6,9,0,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x430c30a0b51b6575d51ca40e51872883942),(129,p 0x430c309cb51b6575511ca40e51862883142),(42,p 0x430c2e9ab5195d54d11ca40c51862883142),(428,p 0x430c2d9ab5195d54d118a40c51852882942),(256,p 0x10c2db262d45d54513c52902946),(43,p 0x2175b64c5a8aaa8a2314a),(299,p 0x216d95cb5a8aa289e294a),(171,p 0x75b318c2279a294a)] ?_
  decide +kernel

theorem step4778 : Forces 17 181 10 [1,7,6,0,9,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(160,p 0x430c30a0b51b6575ca31488e41872083902),(240,p 0x430c2d9ab5195d54c831478c41852082902),(53,p 0x430c2d9ab5195d54c831468c41852082902),(240,p 0x430c2d9ab5195d544831468c41852082902),(134,p 0x430c2d9ab5175d544831468a41852082902),(26,p 0x430b6c98b51755344731458a41842082102),(107,p 0x42db2b96b5154513c63142108),(240,p 0x42db2b96b5154513463142108),(133,p 0x85b6572d6a2a89e318c)] ?_
  decide +kernel

theorem step4779 : Forces 17 181 10 [1,7,6,0,0,9,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(109,p 0x430c30a0b51b6572ce62a88e41872083902),(55,p 0x430c30a0b51b65728e62278e41862083102),(546,p 0x430c2d9ab5195d524e62268c41852082902),(164,p 0x430b6c98b51755120e61e58841842082102),(110,p 0x430b6c98b51555120e61e58841842082102),(54,p 0x10b6db25ad45514473986922106),(55,p 0x10b6cb25ad45514473986922106),(109,p 0x10b6cae5ad45514473986922106),(55,p 0x42db2b96b5154511ce61a2108),(54,p 0x42db2b96b51544f1ce6162108)] ?_
  decide +kernel

theorem step4780 : Forces 17 181 10 [1,7,6,0,0,0,9,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0x430c30a0b51b64b41caa688e41872083902),(556,p 0x430c2d9ab5195ca41c9a268c41852082902),(185,p 0x430b6c98b51754841c89e58841842082102),(370,p 0x42db2b96b51544841c7962108)] ?_
  decide +kernel

theorem step4781 : Forces 17 181 10 [1,7,6,0,0,0,0,9,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(119,p 0x430c30a0b51b312832baa89041872083902),(595,p 0x430c2d9ab5192d282a9a268c41852082902),(238,p 0x430b6c98b51729282289e58841842082102),(119,p 0x430b6c98b51529282289a58841842082102),(119,p 0x10b6cb25ad429292279a2108),(120,p 0x216d95cb5a879a294a)] ?_
  decide +kernel

theorem step4782 : Forces 17 181 10 [1,7,6,0,0,0,0,0,9,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step4783 : Forces 17 181 10 [1,7,6,0,0,0,0,0,0,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step4784 : Forces 17 181 10 [1,7,6,0,0,0,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x430a0d61b356a32baa9a268c41852082902),(834,p 0x10b66b5864b5a8aa289e6922106)] ?_
  decide +kernel

theorem step4785 : Forces 17 181 10 [1,7,6,0,0,0,0,0,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(102,p 0x42839a861416a36caebaa88e41872083902),(34,p 0x42839a861416a36caebaa88e41862083102),(50,p 0x42839a861416a36baeaa278e41862083102),(471,p 0x42839a85b356a32baa9a268c41852082902),(50,p 0x42839a85b356a2ebaa8a268c41852082902),(353,p 0x42839a6d9316a2eaa289e58841842082102),(50,p 0x427b9a6d72d6a2a8a279a2108),(31,p 0x427b9a6572d6a2a8a279a2108)] ?_
  decide +kernel

theorem step4786 : Forces 17 181 10 [1,7,6,0,0,0,0,0,0,4,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 13 16 14 ?_
  decide +kernel

theorem step2239 : Forces 17 181 9 [1,7,6,0,0,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4777⟩, step4778⟩, step4779⟩, step4780⟩, step4781⟩, step4782⟩, True.intro⟩, step4783⟩, step4784⟩, step4785⟩, step4786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1522 : Forces 17 181 8 [1,7,6,0,0,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step2239
  decide +kernel

theorem step1523 : Forces 17 181 8 [1,0,6,7,0,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x861861416a36caebaa39481ca31e3882),(129,p 0x861861396a36caeaa239481ca31a3082),(42,p 0x86185d356a32baa9a2394818a31a3082),(428,p 0x86185b356a32baa9a2314818a3162882),(256,p 0x8616d9316a2eaa289e294814a3122082),(43,p 0x10badb262d455545118a5122082),(299,p 0x10b6cae5ad455144f14a50e1882),(171,p 0x3ad98c6113cd14a50e1882),(85,p 0xa1082)] ?_
  decide +kernel

theorem step1524 : Forces 17 181 8 [1,0,6,0,7,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(50,p 0x861861416a36cb2b96629120831e3882),(30,p 0x861861416a36baea94628f1c831a3082),(42,p 0x86185b356a32baea92628f1c831a3082),(736,p 0x86185b356a32baa890628d1883162882),(32,p 0x8616db316a2ebaa890628d1883162882),(2,p 0x8616d9316a2eaa688e628d1883162882),(32,p 0x8616d9316a2eaa688e628d1483162882),(52,p 0x85b6572d6a2a8a278c628910830e1882),(364,p 0x10b6cae5ad455144f18c50e1882),(53,p 0x10b6cae5ad45513cf18c50e1882),(34,p 0xd6b4b96b51344f18c60e1882),(126,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step1525 : Forces 17 181 8 [1,0,6,0,0,7,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(40,p 0x861861416a36cb259cc55120831e3882),(21,p 0x861861416a36cae59cc55120831e3882),(30,p 0x861861416a36cae51cc4d11c831e3882),(81,p 0x861861416a36cae51cc4cf1c831a3082),(545,p 0x86185b356a32baa49cc44d1883162882),(192,p 0x8616d9316a2eaa241cc3cb1083122082),(20,p 0x8616d9316a2aaa241cc3491083122082),(91,p 0x85d6d92d6a2a8a239cc34910830e1882),(293,p 0x85b6572d6a2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step1526 : Forces 17 181 8 [1,0,6,0,0,0,7,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(187,p 0x861861416a36c9883975511c831e3882),(54,p 0x861861416a36c9683954d11c831e3882),(214,p 0x86185b356a32a94839344d1883162882),(106,p 0x86185b356a32a94839144d1483162882),(107,p 0x8617db316a2ea9283913cb1483122082),(321,p 0x8616d9316a2ea9283913cb1483122082),(241,p 0x216d95cb5a8aa2420e3cb10840e1882)] ?_
  decide +kernel

theorem step1527 : Forces 17 181 8 [1,0,6,0,0,0,0,7,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(68,p 0x861861416a366a5065755120831e3882),(60,p 0x861861416a3662505d755120831e3882),(612,p 0x86185b356a325a5055344d1883162882),(42,p 0x86185b356a2e5a5055344d1883162882),(43,p 0x8616d9316a2e52504513cb1083122082),(76,p 0x8616d9316a2e525045134b1083122082),(43,p 0x8616d9316a2a52504513491083122082),(8,p 0x85b6592d6a2a4a5044f34910830e1882),(375,p 0x85b6572d6a12949134b10840e1882),(25,p 0x216d95cb5a84a523cd14a50e1882),(315,p 0x18c60a1082)] ?_
  decide +kernel

theorem step1528 : Forces 17 181 8 [1,0,6,0,0,0,0,0,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x861861416a1ab4995d754f1c831e3882),(129,p 0x861861396a1ab4995d544f1c831a3082),(42,p 0x86185d356a18b49755344f18831a3082),(428,p 0x86185b356a18b49755344d1883162882),(256,p 0x8616d9316a16b4954513cb1483122082),(43,p 0x42eb6c98b5154513491083122082),(299,p 0x10b6cae5ad44513cb10840e1882),(171,p 0x3ad98c6113cd14a50e1882),(85,p 0xa1082)] ?_
  decide +kernel

theorem step1529 : Forces 17 181 8 [1,0,6,0,0,0,0,0,0,4,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x86185062c83146d95d754f1c831e3882),(129,p 0x86185062c73146d95d544f1c831a3082),(42,p 0x86184e62c6b1465755344f18831a3082),(428,p 0x86184d62c6b1465755344d1883162882),(256,p 0x8616cc62c63145d54513cb1483122082),(43,p 0x85d6cc62c63145554513491083122082),(299,p 0x42d98c6154513cb10840e1882),(171,p 0x3ad98c6113cd14a50e1882),(85,p 0xa1082)] ?_
  decide +kernel

theorem step1530 : Forces 17 181 8 [1,0,6,0,0,0,0,0,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x86141ac366ad465755544d1883162882),(416,p 0x86141ac366ad465755144d1883162882),(834,p 0x85b35ac325ad455144f34910830e1882)] ?_
  decide +kernel

theorem step1531 : Forces 17 181 8 [1,0,6,0,0,0,0,0,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(128,p 0x8507350c282d46d95d754f1c831e3882),(97,p 0x8507350c282d46d95d54cf1c831a3082),(59,p 0x8507350ba6ad46d755544f18831a3082),(53,p 0x8507350ba6ad465755344f1883162882),(59,p 0x8507350b66ad465755344f1883162882),(27,p 0x8507350b66ad45d755344d1883162882),(229,p 0x8507350b66ad45d755144d1883162882),(28,p 0x8507350b66ad45d555144b1483122082),(353,p 0x850734db262d45d54d13cb1083122082),(50,p 0x850734dae5ad455344f34910830e1882)] ?_
  decide +kernel

theorem step1532 : Forces 17 181 8 [1,0,6,0,0,0,0,0,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 10003 [(185,p 0x430c282d46595d55511c831a3082),(74,p 0x430c282d46595d544f18831a3082),(37,p 0x430ba6ad465755344f1883162882),(136,p 0x430b262d465755144d1883162882),(185,p 0x430b262d46555513cd1483122082),(135,p 0x430b262d45d55513cd1483122082),(99,p 0x42db262d45d54d13cd1483122082),(62,p 0x42db262d45d54513cd1483122082),(99,p 0x42db262d45d54513cb1083122082),(209,p 0xeb2b96b5154513cd10840e1882),(82,p 0xdb2b96b51344f34b10840e1882),(264,p 0x32b96b51344f34b10840e1882),(82,p 0xc96b59344f34b10840e1882)] ?_
  decide +kernel

theorem step777 : Forces 17 181 7 [1,0,6,0,0,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1522⟩, True.intro⟩, step1523⟩, step1524⟩, step1525⟩, step1526⟩, step1527⟩, step1528⟩, True.intro⟩, step1529⟩, step1530⟩, step1531⟩, step1532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step778 : Forces 17 181 7 [1,0,0,6,0,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(65,p 0x10c30c282d46d96574c829079e3882),(78,p 0x10c30c272d46595d544829079a3082),(89,p 0x10c30c26ad46575d544829079a3082),(77,p 0x10c30c26ad46575d544829069a3082),(139,p 0x10c30be6ad46575534472906962882),(94,p 0x10c30ba62d46575533c72906962882),(166,p 0x10c30b662d46575533c72905962882),(281,p 0x10c2db262d45d54d13462904922082),(17,p 0x10c2db262d45534d13452904922082),(53,p 0x10b6cb25ad455144f2c52904922082),(36,p 0x10738c96b59344f18c60a1082),(8,p 0x1ce70a1082),(697,p 0xa1082)] ?_
  decide +kernel

theorem step779 : Forces 17 181 7 [1,0,0,0,6,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(307,p 0x10c30c282d46d95d528c52279e3882),(61,p 0x10c30b662d465755120c51a6962882),(368,p 0x10c30b662d465755120c51a5962882),(62,p 0x10c2eb662d45d755120c51a5962882),(61,p 0x10c2cae5ad455344f18c51638e1882),(123,p 0x10b6cae5ad455344d18c51238e1882),(61,p 0x10b6cae5ad45513cd18c51238e1882),(61,p 0x84d6b4b96b51344f34631438e1882)] ?_
  decide +kernel

theorem step780 : Forces 17 181 7 [1,0,0,0,0,6,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(41,p 0x10c30c282d46d964b398aa279e3882),(47,p 0x10c30c282d46d95cb398aa279e3882),(7,p 0x10c30c282d46d95cb398aa279a3082),(122,p 0x10c30c282d46595ca3989a279a3082),(177,p 0x10c30ba6ad465954a39889e69a3082),(68,p 0x10c30b66ad465754a39889e6962882),(122,p 0x10c30b66ad465754a39889a6962882),(286,p 0x10c2eb262d45d54483987964922082),(149,p 0x10c2db262d45d54483987964922082),(122,p 0x10b6cae5ad45513c739869238e1882)] ?_
  decide +kernel

theorem step781 : Forces 17 181 7 [1,0,0,0,0,0,6,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10006 [(250,p 0x10c30c282d46d931072eaa279e3882),(51,p 0x10c30c282d46d92d072aaa279e3882),(33,p 0x10c30be6ad46572d072689e6962882),(67,p 0x10c30b662d465529072289e5962882),(66,p 0x10c30b662d45d529072279a5962882),(17,p 0x10c30b262d45d52907227965922082),(518,p 0x10c2eb262d45d52507227965922082),(50,p 0x10b6cb25ad455121071e59238e1882)] ?_
  decide +kernel

end Pure17L181
