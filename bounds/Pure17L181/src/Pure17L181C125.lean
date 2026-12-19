import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17078 : Forces 17 181 12 [1,3,0,0,0,9,0,0,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step34482 : Forces 17 181 13 [1,3,11,0,0,9,0,0,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e62678c41862083102),(4,p 0x8506b109ab5195d728e62278c41862083102),(12,p 0x8506b0e9ab5195d524e62278c41852082902),(8,p 0x84d6b0c98b51755320e61e58841842082102),(4,p 0xd6b4c96b5154511ce61a2108),(2,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step34483 : Forces 17 181 13 [1,3,11,12,0,9,0,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a8caea9273111ca40c51852882942),(769,p 0x1b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step34484 : Forces 17 181 13 [1,3,11,0,12,9,0,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 40 [(2,p 0x42835884e5a8cb2a94730939478c41862083102),(1,p 0x42835874d5a8caea94730839478c41862083102),(1,p 0xd6b462d65513c73982108),(1,p 0x9a239ce),(1,p 0x2239ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step58265 : Forces 17 181 14 [1,3,11,0,0,9,12,0,0,7,0,5,0,10,6,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e29062678c41862083102),(4,p 0x42835884d5a8cae5a0e29062278c41862083102),(12,p 0x42835874d5a8cae520e25062278c41852082902),(8,p 0x426b5864c5a8baa4a0e21061e58841842082102),(4,p 0x35ad325ad455121071a2108),(2,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step58266 : Forces 17 181 14 [1,3,11,13,0,9,12,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac3a6ad4657290714831118a40c51862883142),(555,p 0x42735864c5a8baa420e21061e2948),(556,p 0xd6b4c96b51544841c314a)] ?_
  decide +kernel

theorem step58267 : Forces 17 181 14 [1,3,11,0,13,9,12,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step149259 : Forces 17 181 18 [1,3,11,0,0,9,12,13,0,7,0,5,0,10,6,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step149260 : Forces 17 181 18 [1,3,11,17,0,9,12,13,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10003 [(580,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(145,p 0x109ed619316a2e525025271e2948),(869,p 0x1d35ac3262d45494a0314a),(145,p 0x94a4294a)] ?_
  decide +kernel

theorem step176703 : Forces 17 181 20 [1,3,11,0,17,9,12,13,0,7,0,5,0,10,6,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step176704 : Forces 17 181 20 [1,3,11,19,17,9,12,13,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step176705 : Forces 17 181 20 [1,3,11,0,17,9,12,13,19,7,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step176706 : Forces 17 181 20 [1,3,11,0,17,9,12,13,0,7,19,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step176707 : Forces 17 181 20 [1,3,11,0,17,9,12,13,0,7,0,5,19,10,6,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step170157 : Forces 17 181 19 [1,3,11,0,17,9,12,13,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step176703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176705⟩, True.intro⟩, step176706⟩, True.intro⟩, step176707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149261 : Forces 17 181 18 [1,3,11,0,17,9,12,13,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 13 16 ?_ step170157
  decide +kernel

theorem step149262 : Forces 17 181 18 [1,3,11,0,0,9,12,13,17,7,0,5,0,10,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x213dac3262d42d691e58841842082102),(2857,p 0x2d6b162108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step149263 : Forces 17 181 18 [1,3,11,0,0,9,12,13,0,7,17,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step149264 : Forces 17 181 18 [1,3,11,0,0,9,12,13,0,7,0,5,17,10,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e29262678c41862083102),(4,p 0x426ad464b4a05a4e29262278c41862083102),(12,p 0x3a6ad464b4a0524e25262278c41852082902),(8,p 0x19316a2e525025271e58841842082102),(4,p 0x325ad429291a2108),(2,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step118493 : Forces 17 181 17 [1,3,11,0,0,9,12,13,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step149259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149260⟩, step149261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149262⟩, True.intro⟩, step149263⟩, True.intro⟩, step149264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93905 : Forces 17 181 16 [1,3,11,0,0,9,12,13,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 13 15 ?_ step118493
  decide +kernel

theorem step74850 : Forces 17 181 15 [1,3,11,0,0,9,12,13,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 0 3 ?_ step93905
  decide +kernel

theorem step58268 : Forces 17 181 14 [1,3,11,0,0,9,12,13,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 1 3 ?_ step74850
  decide +kernel

theorem step58269 : Forces 17 181 14 [1,3,11,0,0,9,12,0,13,7,0,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step58270 : Forces 17 181 14 [1,3,11,0,0,9,12,0,0,7,13,5,0,10,6,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step58271 : Forces 17 181 14 [1,3,11,0,0,9,12,0,0,7,0,5,13,10,6,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step34485 : Forces 17 181 13 [1,3,11,0,0,9,12,0,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step58265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58266⟩, step58267⟩, True.intro⟩, True.intro⟩, step58268⟩, step58269⟩, True.intro⟩, step58270⟩, True.intro⟩, step58271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58272 : Forces 17 181 14 [1,3,11,0,0,9,0,12,0,7,0,5,0,10,6,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step58273 : Forces 17 181 14 [1,3,11,13,0,9,0,12,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9999 [(45,p 0x2141ac4272d464c4a0b9473111ca40c51862883142),(448,p 0x2141ac3a6ad464b4a0a9473111ca40c51862883142),(269,p 0x42735864c5a8a94941120e61e3148),(359,p 0x3a6b5864c5a8a94941120e61a2948),(224,p 0xe9ad619316a2a5250447398314a),(359,p 0xe9ad619316a2a4a50447398314a)] ?_
  decide +kernel

theorem step58274 : Forces 17 181 14 [1,3,11,0,13,9,0,12,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9998 [(114,p 0x2141ac4282d46cc4a0b94730a39488c41862083102),(227,p 0x2141ac4272d464c4a0a94730939478c41862083102),(341,p 0x2141ac3a6ad464c4a0a94730839478c41862083102),(113,p 0x2141ac366ad464b4a0a92730839468a41852082902),(796,p 0x39ce)] ?_
  decide +kernel

theorem step149265 : Forces 17 181 18 [1,3,11,0,0,9,13,12,0,7,0,5,0,10,6,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step149266 : Forces 17 181 18 [1,3,11,17,0,9,13,12,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10003 [(580,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(145,p 0x109ed619316a2e525025271e2948),(869,p 0x1d35ac3262d45494a0314a),(145,p 0x94a4294a)] ?_
  decide +kernel

theorem step176708 : Forces 17 181 20 [1,3,11,0,17,9,13,12,0,7,0,5,0,10,6,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step176709 : Forces 17 181 20 [1,3,11,19,17,9,13,12,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step176710 : Forces 17 181 20 [1,3,11,0,17,9,13,12,19,7,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step176711 : Forces 17 181 20 [1,3,11,0,17,9,13,12,0,7,19,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step176712 : Forces 17 181 20 [1,3,11,0,17,9,13,12,0,7,0,5,19,10,6,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step170158 : Forces 17 181 19 [1,3,11,0,17,9,13,12,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step176708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176710⟩, True.intro⟩, step176711⟩, True.intro⟩, step176712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149267 : Forces 17 181 18 [1,3,11,0,17,9,13,12,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 13 16 ?_ step170158
  decide +kernel

theorem step176713 : Forces 17 181 20 [1,3,11,0,0,9,13,12,17,7,0,5,0,10,6,2] [19] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step176714 : Forces 17 181 20 [1,3,11,19,0,9,13,12,17,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step177687 : Forces 17 181 21 [1,3,11,0,19,9,13,12,17,7,0,5,0,10,6,2] [20] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step177688 : Forces 17 181 21 [1,3,11,20,19,9,13,12,17,7,0,5,0,10,6,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step177689 : Forces 17 181 21 [1,3,11,0,19,9,13,12,17,7,20,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step177690 : Forces 17 181 21 [1,3,11,0,19,9,13,12,17,7,0,5,20,10,6,2] [] Required := by
  refine collision 7 10 12 15 36 ?_
  decide +kernel

theorem step176715 : Forces 17 181 20 [1,3,11,0,19,9,13,12,17,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step177687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177689⟩, True.intro⟩, step177690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176716 : Forces 17 181 20 [1,3,11,0,0,9,13,12,17,7,19,5,0,10,6,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step176717 : Forces 17 181 20 [1,3,11,0,0,9,13,12,17,7,0,5,19,10,6,2] [] Required := by
  refine collision 7 9 12 14 29 ?_
  decide +kernel

theorem step170159 : Forces 17 181 19 [1,3,11,0,0,9,13,12,17,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step176713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176714⟩, step176715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176716⟩, True.intro⟩, step176717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149268 : Forces 17 181 18 [1,3,11,0,0,9,13,12,17,7,0,5,0,10,6,2] [] Required := by
  refine advance 13 16 ?_ step170159
  decide +kernel

theorem step149269 : Forces 17 181 18 [1,3,11,0,0,9,13,12,0,7,17,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step149270 : Forces 17 181 18 [1,3,11,0,0,9,13,12,0,7,0,5,17,10,6,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step118494 : Forces 17 181 17 [1,3,11,0,0,9,13,12,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step149265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149266⟩, step149267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149268⟩, True.intro⟩, step149269⟩, True.intro⟩, step149270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93906 : Forces 17 181 16 [1,3,11,0,0,9,13,12,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 13 15 ?_ step118494
  decide +kernel

theorem step74851 : Forces 17 181 15 [1,3,11,0,0,9,13,12,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 0 3 ?_ step93906
  decide +kernel

theorem step58275 : Forces 17 181 14 [1,3,11,0,0,9,13,12,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 1 3 ?_ step74851
  decide +kernel

theorem step58276 : Forces 17 181 14 [1,3,11,0,0,9,0,12,13,7,0,5,0,10,6,2] [] Required := by
  refine priced 9999 [(119,p 0x2141ac3a6ad4316918b41528e62678c41862083102),(299,p 0x2141ac366ad4316918b41528e62268c41852082902),(239,p 0x2141ac366ad4316916b41528e62268c41852082902),(298,p 0x2141ac366ad4316916b41524e61e68a41852082902),(30,p 0xe9ad619316a16b4911ce61a58841842082102),(239,p 0xd6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step58277 : Forces 17 181 14 [1,3,11,0,0,9,0,12,0,7,13,5,0,10,6,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step58278 : Forces 17 181 14 [1,3,11,0,0,9,0,12,0,7,0,5,13,10,6,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step34486 : Forces 17 181 13 [1,3,11,0,0,9,0,12,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step58272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58273⟩, step58274⟩, True.intro⟩, step58275⟩, True.intro⟩, step58276⟩, True.intro⟩, step58277⟩, True.intro⟩, step58278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34487 : Forces 17 181 13 [1,3,11,0,0,9,0,0,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step34488 : Forces 17 181 13 [1,3,11,0,0,9,0,0,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 9998 [(142,p 0x42835841ab1cd51b6592ce62678e41872083902),(122,p 0x42835841ab1ad51965728e62678c41862083102),(142,p 0x42835841ab1ad51965728e62278c41862083102),(263,p 0x42835841ab1ad5195d728e62278c41862083102),(102,p 0x2135ac1ad5974d120e61a48841842082102),(20,p 0x1ad6974d11ce61648841842082102),(385,p 0x6b5a4d11ce7162108)] ?_
  decide +kernel

theorem step34489 : Forces 17 181 13 [1,3,11,0,0,9,0,0,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e62678c41862083102),(4,p 0x109ab5195d728e62278c41862083102),(12,p 0xe9ab5195d524e62278c41852082902),(8,p 0xc98b51755320e61e58841842082102),(4,p 0xc96b5154511ce61a2108),(2,p 0x5ad64d11ce7162108)] ?_
  decide +kernel

theorem step17079 : Forces 17 181 12 [1,3,11,0,0,9,0,0,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step34482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34483⟩, step34484⟩, True.intro⟩, step34485⟩, step34486⟩, step34487⟩, True.intro⟩, step34488⟩, True.intro⟩, step34489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17080 : Forces 17 181 12 [1,3,0,11,0,9,0,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9999 [(22,p 0x8506b10a0b51d65930e62641483c718838c2),(234,p 0x8506b109cb51965528e622394834618830c2),(435,p 0x8506b0e9ab51965528e622394834618830c2),(123,p 0x8506b0d98b51955524e61e314824418820c2),(145,p 0x1d35ac3262d4553448398314a24418820c2),(11,p 0x2d6b2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step17081 : Forces 17 181 12 [1,3,0,0,11,9,0,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10005 [(115,p 0x8506b10a0b51b65928e61472913c718838c2),(230,p 0x8506b109ab51965728e612728f34618830c2),(460,p 0x8506b0e9ab5195d524e610728f34518828c2),(229,p 0x9a239ce1c318818c2)] ?_
  decide +kernel

theorem step34490 : Forces 17 181 13 [1,3,0,0,0,9,11,0,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step34491 : Forces 17 181 13 [1,3,12,0,0,9,11,0,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step34492 : Forces 17 181 13 [1,3,0,12,0,9,11,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10002 [(73,p 0x4283588505a8db2620e2d062641483c718838c2),(266,p 0x42835884d5a8cb2520e290622394834618830c2),(267,p 0x42835874d5a8cb2520e290622394834618830c2),(201,p 0x4283586cc5a8caa520e25061e31482c418820c2),(184,p 0x3a6b5864c5a8aa6420e21061a294824418820c2)] ?_
  decide +kernel

theorem step34493 : Forces 17 181 13 [1,3,0,0,12,9,11,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 5001 [(168,p 0x4283588505a8db2620e29061482913c718838c2),(67,p 0x42835874d5a8cae520e290612828f34618830c2),(134,p 0x4283586cd5a8caa520e250610828d2c518828c2),(67,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step58279 : Forces 17 181 14 [1,3,0,0,0,9,11,12,0,7,0,5,0,10,6,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step58280 : Forces 17 181 14 [1,3,13,0,0,9,11,12,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step58281 : Forces 17 181 14 [1,3,0,13,0,9,11,12,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10002 [(108,p 0x2141ac427ad464c4a05a4e29262241483c618830c2),(107,p 0x2141ac4272d464c4a05a4e292622414834618830c2),(538,p 0x2141ac3a6ad464b4a0524e292622394834518828c2),(322,p 0x74d6b0c98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step58282 : Forces 17 181 14 [1,3,0,0,13,9,11,12,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10003 [(385,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(384,p 0x10a0d61b316a325250292712930d2c518828c2)] ?_
  decide +kernel

theorem step58283 : Forces 17 181 14 [1,3,0,0,0,9,11,12,13,7,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step58284 : Forces 17 181 14 [1,3,0,0,0,9,11,12,0,7,13,5,0,10,6,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step58285 : Forces 17 181 14 [1,3,0,0,0,9,11,12,0,7,0,5,13,10,6,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step34494 : Forces 17 181 13 [1,3,0,0,0,9,11,12,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step58279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58280⟩, step58281⟩, step58282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58283⟩, True.intro⟩, step58284⟩, True.intro⟩, step58285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34495 : Forces 17 181 13 [1,3,0,0,0,9,11,0,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 10005 [(108,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(430,p 0x4283587cd5a862d264a41c520c44f34618830c2),(322,p 0x4283586cc5a862d254a41c4a0c3cd2c418820c2),(108,p 0x1ad68c5ac42103491c318818c2),(215,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step34496 : Forces 17 181 13 [1,3,0,0,0,9,11,0,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 10004 [(97,p 0x42835841ab20d51d64c41c5a0c44f34618830c2),(486,p 0x42835841ab1ad5195cb41c520c44f34618830c2),(97,p 0x42835841ab1ad5195cb41c520c44f34518828c2),(679,p 0xd6b4aa2420e3491c318818c2)] ?_
  decide +kernel

theorem step34497 : Forces 17 181 13 [1,3,0,0,0,9,11,0,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step17082 : Forces 17 181 12 [1,3,0,0,0,9,11,0,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step34490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34491⟩, step34492⟩, step34493⟩, True.intro⟩, True.intro⟩, step34494⟩, step34495⟩, True.intro⟩, step34496⟩, True.intro⟩, step34497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34498 : Forces 17 181 13 [1,3,0,0,0,9,0,11,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step34499 : Forces 17 181 13 [1,3,12,0,0,9,0,11,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step34500 : Forces 17 181 13 [1,3,0,12,0,9,0,11,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10004 [(303,p 0x42835884d5a8c98941728e622414834618830c2),(152,p 0x4283587cd5a8c98941728e622414834618830c2),(227,p 0x42835874d5a8c96941524e622394834518828c2),(303,p 0x3e735864c5a8a94941320e61a294824418820c2),(76,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step34501 : Forces 17 181 13 [1,3,0,0,12,9,0,11,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9997 [(42,p 0x4283588505a8d98941928e61472913c718838c2),(168,p 0x42835884e5a8c98941528e612729134618830c2),(336,p 0x42835884e5a8c98941528e612728f34618830c2),(168,p 0x42835874d5a8c98941528e612728f34618830c2),(42,p 0x4283586cc5a8c94941524e610728d2c518828c2),(168,p 0x94a439ce1c318818c2),(421,p 0x739c18c6)] ?_
  decide +kernel

theorem step58286 : Forces 17 181 14 [1,3,0,0,0,9,12,11,0,7,0,5,0,10,6,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step58287 : Forces 17 181 14 [1,3,13,0,0,9,12,11,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step58288 : Forces 17 181 14 [1,3,0,13,0,9,12,11,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10002 [(108,p 0x2141ac427ad464c4a05a4e29262241483c618830c2),(107,p 0x2141ac4272d464c4a05a4e292622414834618830c2),(538,p 0x2141ac3a6ad464b4a0524e292622394834518828c2),(322,p 0x74d6b0c98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step58289 : Forces 17 181 14 [1,3,0,0,13,9,12,11,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10003 [(385,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(384,p 0x10a0d61b316a325250292712930d2c518828c2)] ?_
  decide +kernel

theorem step58290 : Forces 17 181 14 [1,3,0,0,0,9,12,11,13,7,0,5,0,10,6,2] [] Required := by
  refine priced 10002 [(175,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(527,p 0x8506b0e9ab50c5a45ad044f34518828c2),(351,p 0x426b5864c5a85ad23cb24418820c2),(175,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step58291 : Forces 17 181 14 [1,3,0,0,0,9,12,11,0,7,13,5,0,10,6,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step58292 : Forces 17 181 14 [1,3,0,0,0,9,12,11,0,7,0,5,13,10,6,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step34502 : Forces 17 181 13 [1,3,0,0,0,9,12,11,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step58286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58287⟩, step58288⟩, step58289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58290⟩, True.intro⟩, step58291⟩, True.intro⟩, step58292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34503 : Forces 17 181 13 [1,3,0,0,0,9,0,11,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x4283586cd5a862d231682a51cc44d34518828c2)] ?_
  decide +kernel

theorem step34504 : Forces 17 181 13 [1,3,0,0,0,9,0,11,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 10003 [(139,p 0x42835841ab20d51b31283259cc4d13c618830c2),(52,p 0x42835841ab20d51b31283259cc4d134618830c2),(121,p 0x42835841ab1ed51931282e51cc4d134618830c2),(18,p 0x42835841ab1ed51931282e51cc45134618830c2),(312,p 0x42835841ab1ad51931282e51cc44f34618830c2),(156,p 0xd9ad61525282241cc34b24418820c2),(104,p 0x1ad6894a441ce2c91c318818c2),(199,p 0x1ad6894a439ce2c91c318818c2),(105,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step34505 : Forces 17 181 13 [1,3,0,0,0,9,0,11,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step17083 : Forces 17 181 12 [1,3,0,0,0,9,0,11,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step34498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34499⟩, step34500⟩, step34501⟩, True.intro⟩, step34502⟩, True.intro⟩, step34503⟩, True.intro⟩, step34504⟩, True.intro⟩, step34505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17084 : Forces 17 181 12 [1,3,0,0,0,9,0,0,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step17085 : Forces 17 181 12 [1,3,0,0,0,9,0,0,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step17086 : Forces 17 181 12 [1,3,0,0,0,9,0,0,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 11 13 13 15 16 ?_
  decide +kernel

theorem step6697 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step17078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17079⟩, step17080⟩, step17081⟩, True.intro⟩, step17082⟩, step17083⟩, step17084⟩, True.intro⟩, step17085⟩, True.intro⟩, step17086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
