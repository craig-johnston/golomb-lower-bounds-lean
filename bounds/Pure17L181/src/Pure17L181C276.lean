import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77368 : Forces 17 181 15 [1,3,8,0,0,6,0,13,0,9,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step77369 : Forces 17 181 15 [1,3,8,14,0,6,0,13,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step77370 : Forces 17 181 15 [1,3,8,0,14,6,0,13,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(261,p 0x86141ac426ad464c4a0b94730939478c41862083102),(174,p 0x86141ac3a6ad464b4a0a94730839478c41862083102),(174,p 0x86141ac366ad464b4a0a94730839478c41862083102),(174,p 0x86141ac366ad464b4a0a92730839468c41862083102),(782,p 0x1f35ad16b5894a439ce),(435,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step96585 : Forces 17 181 16 [1,3,8,0,0,6,14,13,0,9,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step96586 : Forces 17 181 16 [1,3,8,15,0,6,14,13,0,9,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step96587 : Forces 17 181 16 [1,3,8,0,15,6,14,13,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(769,p 0x218506b0d9ab5192d2814938a49878c41862083102),(1539,p 0xf9ad68b5ac4a52)] ?_
  decide +kernel

theorem step121821 : Forces 17 181 17 [1,3,8,0,0,6,14,13,15,9,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step121822 : Forces 17 181 17 [1,3,8,16,0,6,14,13,15,9,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step121823 : Forces 17 181 17 [1,3,8,0,16,6,14,13,15,9,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x430a0d61d356a18b48b5a078c41862083102),(370,p 0x426b5a64b5a82108),(1482,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step151289 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,16,10,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa2678c41862083102),(4,p 0x218506b0835635aa2278c41862083102),(12,p 0x218506b0735635aa2278c41852082902),(8,p 0x86135ac1e58841842082102),(4,p 0x2135ad1a2108),(2,p 0x2135ad162108)] ?_
  decide +kernel

theorem step151290 : Forces 17 181 18 [1,3,8,17,0,6,14,13,15,9,16,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step151291 : Forces 17 181 18 [1,3,8,0,17,6,14,13,15,9,16,10,0,0,5,2] [] Required := by
  refine collision 4 8 8 12 50 ?_
  decide +kernel

theorem step151292 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,16,10,17,0,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step151293 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,16,10,0,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step121824 : Forces 17 181 17 [1,3,8,0,0,6,14,13,15,9,16,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step151289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151290⟩, step151291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151292⟩, step151293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151294 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,0,10,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab50c5a462d02d672678c41862083102),(4,p 0x10a0e69073109ab50c5a45ad02d672278c41862083102),(12,p 0x850734839874d5a862d22d682278c41852082902),(8,p 0x2141cd3262d42d691e58841842082102),(4,p 0x20e7192d6a1a2108),(2,p 0x839c2d6b162108)] ?_
  decide +kernel

theorem step151295 : Forces 17 181 18 [1,3,8,17,0,6,14,13,15,9,0,10,16,0,5,2] [] Required := by
  refine collision 1 4 7 9 28 ?_
  decide +kernel

theorem step151296 : Forces 17 181 18 [1,3,8,0,17,6,14,13,15,9,0,10,16,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step151297 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,17,10,16,0,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step151298 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,0,10,16,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step121825 : Forces 17 181 17 [1,3,8,0,0,6,14,13,15,9,0,10,16,0,5,2] [] Required := by
  refine splitGap ?_ step151294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151295⟩, step151296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151297⟩, True.intro⟩, True.intro⟩, step151298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151299 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step151300 : Forces 17 181 18 [1,3,8,17,0,6,14,13,15,9,0,10,0,16,5,2] [] Required := by
  refine collision 1 4 7 9 28 ?_
  decide +kernel

theorem step151301 : Forces 17 181 18 [1,3,8,0,17,6,14,13,15,9,0,10,0,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step151302 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,17,10,0,16,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step151303 : Forces 17 181 18 [1,3,8,0,0,6,14,13,15,9,0,10,17,16,5,2] [] Required := by
  refine collision 5 8 12 14 33 ?_
  decide +kernel

theorem step121826 : Forces 17 181 17 [1,3,8,0,0,6,14,13,15,9,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step151299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151300⟩, step151301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151302⟩, True.intro⟩, step151303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96588 : Forces 17 181 16 [1,3,8,0,0,6,14,13,15,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step121821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121822⟩, step121823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121824⟩, True.intro⟩, step121825⟩, step121826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121827 : Forces 17 181 17 [1,3,8,0,0,6,14,13,0,9,15,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step121828 : Forces 17 181 17 [1,3,8,16,0,6,14,13,0,9,15,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step121829 : Forces 17 181 17 [1,3,8,0,16,6,14,13,0,9,15,10,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x218506b0835641aa3662502d2716930a49489041872083902),(527,p 0x109ad68a4a42108),(526,p 0x3a6b5a)] ?_
  decide +kernel

theorem step121830 : Forces 17 181 17 [1,3,8,0,0,6,14,13,16,9,15,10,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step151304 : Forces 17 181 18 [1,3,8,0,0,6,14,13,0,9,15,10,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151305 : Forces 17 181 18 [1,3,8,17,0,6,14,13,0,9,15,10,16,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step151306 : Forces 17 181 18 [1,3,8,0,17,6,14,13,0,9,15,10,16,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step151307 : Forces 17 181 18 [1,3,8,0,0,6,14,13,17,9,15,10,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 26 ?_
  decide +kernel

theorem step151308 : Forces 17 181 18 [1,3,8,0,0,6,14,13,0,9,15,10,16,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step121831 : Forces 17 181 17 [1,3,8,0,0,6,14,13,0,9,15,10,16,0,5,2] [] Required := by
  refine splitGap ?_ step151304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151305⟩, step151306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121832 : Forces 17 181 17 [1,3,8,0,0,6,14,13,0,9,15,10,0,16,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d60e6ac6b5464b4a0524e29262278c41862083102),(2,p 0xe9ad61525281a48841842082102),(4,p 0x366b5829291a2108)] ?_
  decide +kernel

theorem step96589 : Forces 17 181 16 [1,3,8,0,0,6,14,13,0,9,15,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step121827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121828⟩, step121829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121831⟩, step121832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121833 : Forces 17 181 17 [1,3,8,0,0,6,14,13,0,9,0,10,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step121834 : Forces 17 181 17 [1,3,8,16,0,6,14,13,0,9,0,10,15,0,5,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step121835 : Forces 17 181 17 [1,3,8,0,16,6,14,13,0,9,0,10,15,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938949878c41862083102),(2308,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step121836 : Forces 17 181 17 [1,3,8,0,0,6,14,13,16,9,0,10,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step121837 : Forces 17 181 17 [1,3,8,0,0,6,14,13,0,9,16,10,15,0,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step151309 : Forces 17 181 18 [1,3,8,0,0,6,14,13,0,9,0,10,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e29262678c41862083102),(4,p 0x426ad464b4a05a4e29262278c41862083102),(12,p 0x3a6ad464b4a0524e25262278c41852082902),(8,p 0x19316a2e525025271e58841842082102),(4,p 0x325ad429291a2108),(2,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step151310 : Forces 17 181 18 [1,3,8,17,0,6,14,13,0,9,0,10,15,16,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step151311 : Forces 17 181 18 [1,3,8,0,17,6,14,13,0,9,0,10,15,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step170760 : Forces 17 181 19 [1,3,8,0,0,6,14,13,17,9,0,10,15,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x109ab50c5a462d02d672678c41862083102),(4,p 0x109ab50c5a45ad02d672278c41862083102),(12,p 0x74d5a862d22d682278c41852082902),(8,p 0x3262d42d691e58841842082102),(4,p 0x192d6a1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step170761 : Forces 17 181 19 [1,3,8,18,0,6,14,13,17,9,0,10,15,16,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step170762 : Forces 17 181 19 [1,3,8,0,18,6,14,13,17,9,0,10,15,16,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step170763 : Forces 17 181 19 [1,3,8,0,0,6,14,13,17,9,18,10,15,16,5,2] [] Required := by
  refine collision 5 10 10 14 59 ?_
  decide +kernel

theorem step151312 : Forces 17 181 18 [1,3,8,0,0,6,14,13,17,9,0,10,15,16,5,2] [] Required := by
  refine splitGap ?_ step170760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170761⟩, step170762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151313 : Forces 17 181 18 [1,3,8,0,0,6,14,13,0,9,17,10,15,16,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step121838 : Forces 17 181 17 [1,3,8,0,0,6,14,13,0,9,0,10,15,16,5,2] [] Required := by
  refine splitGap ?_ step151309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151310⟩, step151311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151312⟩, True.intro⟩, step151313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96590 : Forces 17 181 16 [1,3,8,0,0,6,14,13,0,9,0,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step121833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121834⟩, step121835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121836⟩, True.intro⟩, step121837⟩, True.intro⟩, True.intro⟩, step121838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96591 : Forces 17 181 16 [1,3,8,0,0,6,14,13,0,9,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step77371 : Forces 17 181 15 [1,3,8,0,0,6,14,13,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step96585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96586⟩, step96587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96588⟩, True.intro⟩, step96589⟩, True.intro⟩, step96590⟩, step96591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96592 : Forces 17 181 16 [1,3,8,0,0,6,0,13,14,9,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad4316918b41728e62678c41862083102),(4,p 0x86141ac426ad4316916b41728e62278c41862083102),(12,p 0x86141ac3a6ad4316916b41524e62278c41852082902),(8,p 0x4309ad619316a16b49320e61e58841842082102),(4,p 0x84d6b4c96b5111ce61a2108),(2,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step96593 : Forces 17 181 16 [1,3,8,15,0,6,0,13,14,9,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step96594 : Forces 17 181 16 [1,3,8,0,15,6,0,13,14,9,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(370,p 0x430a0d61d356a18b48b5a0a94730839478c41862083102),(371,p 0x430a0d61b356a18b48b5a0a94730839468c41862083102),(740,p 0x85b35ac325ad43c73982108),(741,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step121839 : Forces 17 181 17 [1,3,8,0,0,6,15,13,14,9,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step121840 : Forces 17 181 17 [1,3,8,16,0,6,15,13,14,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step121841 : Forces 17 181 17 [1,3,8,0,16,6,15,13,14,9,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x430a0d61d356a18b48b5a078c41862083102),(370,p 0x426b5a64b5a82108),(1482,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step121842 : Forces 17 181 17 [1,3,8,0,0,6,15,13,14,9,16,10,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x218506b0735635aa2278c41862083102),(1579,p 0x216cd6b06922106)] ?_
  decide +kernel

theorem step121843 : Forces 17 181 17 [1,3,8,0,0,6,15,13,14,9,0,10,16,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839874d5a862d22d682268c41862083102),(1667,p 0xe7385ad6)] ?_
  decide +kernel

theorem step121844 : Forces 17 181 17 [1,3,8,0,0,6,15,13,14,9,0,10,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step96595 : Forces 17 181 16 [1,3,8,0,0,6,15,13,14,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step121839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121840⟩, step121841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121842⟩, True.intro⟩, step121843⟩, step121844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96596 : Forces 17 181 16 [1,3,8,0,0,6,0,13,14,9,15,10,0,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x218506b0835639aa1ad49728e62278c41862083102),(312,p 0x10c2835839ab1ad51528e62278c41862083102),(937,p 0x10b66b584473986922106)] ?_
  decide +kernel

theorem step96597 : Forces 17 181 16 [1,3,8,0,0,6,0,13,14,9,0,10,15,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad4316916b41528e62268c41862083102),(1667,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step121845 : Forces 17 181 17 [1,3,8,0,0,6,0,13,14,9,0,10,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e62678c41862083102),(4,p 0x2141ac426ad4316916b41728e62278c41862083102),(12,p 0x2141ac3a6ad4316916b41524e62278c41852082902),(8,p 0x109ad619316a16b49320e61e58841842082102),(4,p 0xd6b4c96b5111ce61a2108),(2,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step121846 : Forces 17 181 17 [1,3,8,16,0,6,0,13,14,9,0,10,0,15,5,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step121847 : Forces 17 181 17 [1,3,8,0,16,6,0,13,14,9,0,10,0,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step121848 : Forces 17 181 17 [1,3,8,0,0,6,16,13,14,9,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step121849 : Forces 17 181 17 [1,3,8,0,0,6,0,13,14,9,16,10,0,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835839ab1ad51528e62268c41862083102),(2,p 0x366b584473986922106)] ?_
  decide +kernel

theorem step121850 : Forces 17 181 17 [1,3,8,0,0,6,0,13,14,9,0,10,16,15,5,2] [] Required := by
  refine collision 7 10 12 15 36 ?_
  decide +kernel

theorem step96598 : Forces 17 181 16 [1,3,8,0,0,6,0,13,14,9,0,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step121845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121846⟩, step121847⟩, True.intro⟩, step121848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121849⟩, True.intro⟩, step121850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77372 : Forces 17 181 15 [1,3,8,0,0,6,0,13,14,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step96592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96593⟩, step96594⟩, True.intro⟩, step96595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96596⟩, True.intro⟩, step96597⟩, step96598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96599 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,14,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step96600 : Forces 17 181 16 [1,3,8,15,0,6,0,13,0,9,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step96601 : Forces 17 181 16 [1,3,8,0,15,6,0,13,0,9,14,10,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x430a0d60e6ac6b5464b4a0a94730839478c41862083102),(1539,p 0xe9ad6894a439ce)] ?_
  decide +kernel

theorem step121851 : Forces 17 181 17 [1,3,8,0,0,6,15,13,0,9,14,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step121852 : Forces 17 181 17 [1,3,8,16,0,6,15,13,0,9,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step121853 : Forces 17 181 17 [1,3,8,0,16,6,15,13,0,9,14,10,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x218506b0835641aa3662502d2716930a49489041872083902),(527,p 0x109ad68a4a42108),(526,p 0x3a6b5a)] ?_
  decide +kernel

theorem step121854 : Forces 17 181 17 [1,3,8,0,0,6,15,13,16,9,14,10,0,0,5,2] [] Required := by
  refine priced 10002 [(164,p 0x430a0d6106ac835435a92a88e41872083902),(328,p 0x430a0d6106ac735435a92678e41862083102),(328,p 0x85d35ac1a48841842082102),(655,p 0x216cd6b06922106)] ?_
  decide +kernel

theorem step121855 : Forces 17 181 17 [1,3,8,0,0,6,15,13,0,9,14,10,16,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c73946cc4a0524e29262278c41862083102)] ?_
  decide +kernel

theorem step121856 : Forces 17 181 17 [1,3,8,0,0,6,15,13,0,9,14,10,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96602 : Forces 17 181 16 [1,3,8,0,0,6,15,13,0,9,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step121851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121852⟩, step121853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121855⟩, step121856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96603 : Forces 17 181 16 [1,3,8,0,0,6,0,13,15,9,14,10,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step96604 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,14,10,15,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x42839a41cc20e58f728d98941728e62278c41862083102),(384,p 0x2141cd20e61072cc96941728e62278c41862083102)] ?_
  decide +kernel

theorem step96605 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,14,10,0,15,5,2] [] Required := by
  refine priced 9998 [(526,p 0x2141ac20d58e6a8c98941528e62278c41862083102),(527,p 0x74d6b0a92941120e61a48841842082102),(1052,p 0x35ad14948f1ce61a2108)] ?_
  decide +kernel

theorem step77373 : Forces 17 181 15 [1,3,8,0,0,6,0,13,0,9,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step96599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96600⟩, step96601⟩, True.intro⟩, step96602⟩, True.intro⟩, step96603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96604⟩, step96605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96606 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,0,10,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step96607 : Forces 17 181 16 [1,3,8,15,0,6,0,13,0,9,0,10,14,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42839a41cc3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x20e7192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step96608 : Forces 17 181 16 [1,3,8,0,15,6,0,13,0,9,0,10,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(834,p 0x39ce16b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step121857 : Forces 17 181 17 [1,3,8,0,0,6,15,13,0,9,0,10,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step121858 : Forces 17 181 17 [1,3,8,16,0,6,15,13,0,9,0,10,14,0,5,2] [] Required := by
  refine collision 2 4 11 13 24 ?_
  decide +kernel

theorem step121859 : Forces 17 181 17 [1,3,8,0,16,6,15,13,0,9,0,10,14,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938949878c41862083102),(2308,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step121860 : Forces 17 181 17 [1,3,8,0,0,6,15,13,16,9,0,10,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839874d5a862d22d682268c41862083102),(1667,p 0xe7385ad6)] ?_
  decide +kernel

theorem step121861 : Forces 17 181 17 [1,3,8,0,0,6,15,13,0,9,16,10,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c73946cc4a0524e29262278c41862083102)] ?_
  decide +kernel

theorem step121862 : Forces 17 181 17 [1,3,8,0,0,6,15,13,0,9,0,10,14,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step96609 : Forces 17 181 16 [1,3,8,0,0,6,15,13,0,9,0,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step121857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121858⟩, step121859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121860⟩, True.intro⟩, step121861⟩, True.intro⟩, True.intro⟩, step121862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96610 : Forces 17 181 16 [1,3,8,0,0,6,0,13,15,9,0,10,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step96611 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,15,10,14,0,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step96612 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,0,10,14,15,5,2] [] Required := by
  refine priced 9996 [(361,p 0x84e5a8c96941528e62278c41862083102),(241,p 0x74d5a8c96941528e62268c41862083102),(482,p 0x6cc5a8b94941320e61e58841842082102),(482,p 0x12948739c294a)] ?_
  decide +kernel

theorem step77374 : Forces 17 181 15 [1,3,8,0,0,6,0,13,0,9,0,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step96606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96607⟩, step96608⟩, True.intro⟩, step96609⟩, True.intro⟩, step96610⟩, True.intro⟩, step96611⟩, True.intro⟩, True.intro⟩, step96612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96613 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,0,10,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step96614 : Forces 17 181 16 [1,3,8,15,0,6,0,13,0,9,0,10,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step96615 : Forces 17 181 16 [1,3,8,0,15,6,0,13,0,9,0,10,0,14,5,2] [] Required := by
  refine collision 4 6 13 16 21 ?_
  decide +kernel

theorem step96616 : Forces 17 181 16 [1,3,8,0,0,6,15,13,0,9,0,10,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step121863 : Forces 17 181 17 [1,3,8,0,0,6,0,13,15,9,0,10,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e62678c41862083102),(4,p 0x2141ac426ad4316916b41728e62278c41862083102),(12,p 0x2141ac3a6ad4316916b41524e62278c41852082902),(8,p 0x109ad619316a16b49320e61e58841842082102),(4,p 0xd6b4c96b5111ce61a2108),(2,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step121864 : Forces 17 181 17 [1,3,8,16,0,6,0,13,15,9,0,10,0,14,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step121865 : Forces 17 181 17 [1,3,8,0,16,6,0,13,15,9,0,10,0,14,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d61d356a18b48b5a0a94730839468c41862083102),(769,p 0xd6b45ad63c73982108),(770,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step151314 : Forces 17 181 18 [1,3,8,0,0,6,16,13,15,9,0,10,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step151315 : Forces 17 181 18 [1,3,8,17,0,6,16,13,15,9,0,10,0,14,5,2] [] Required := by
  refine collision 1 4 7 9 28 ?_
  decide +kernel

theorem step151316 : Forces 17 181 18 [1,3,8,0,17,6,16,13,15,9,0,10,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step151317 : Forces 17 181 18 [1,3,8,0,0,6,16,13,15,9,17,10,0,14,5,2] [] Required := by
  refine priced 2 [(1,p 0x6cd6b06922106)] ?_
  decide +kernel

theorem step151318 : Forces 17 181 18 [1,3,8,0,0,6,16,13,15,9,0,10,17,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x74d5a862d22d682268c41862083102),(2,p 0x64b5a86922106)] ?_
  decide +kernel

theorem step121866 : Forces 17 181 17 [1,3,8,0,0,6,16,13,15,9,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step151314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151315⟩, step151316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151317⟩, True.intro⟩, step151318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121867 : Forces 17 181 17 [1,3,8,0,0,6,0,13,15,9,16,10,0,14,5,2] [] Required := by
  refine priced 33 [(1,p 0x42835841ab1ad51528e62278c41862083102),(1,p 0x4283583dab1ad51528e62268c41862083102),(4,p 0x366b584473986922106)] ?_
  decide +kernel

theorem step121868 : Forces 17 181 17 [1,3,8,0,0,6,0,13,15,9,0,10,16,14,5,2] [] Required := by
  refine collision 7 10 12 16 37 ?_
  decide +kernel

theorem step96617 : Forces 17 181 16 [1,3,8,0,0,6,0,13,15,9,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step121863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121864⟩, step121865⟩, True.intro⟩, step121866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121867⟩, True.intro⟩, step121868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96618 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,15,10,0,14,5,2] [] Required := by
  refine priced 9998 [(526,p 0x2141ac20d58e6a8c98941528e62278c41862083102),(527,p 0x74d6b0a92941120e61a48841842082102),(1052,p 0x35ad14948f1ce61a2108)] ?_
  decide +kernel

theorem step96619 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,9,0,10,15,14,5,2] [] Required := by
  refine priced 9996 [(361,p 0x84e5a8c96941528e62278c41862083102),(241,p 0x74d5a8c96941528e62268c41862083102),(482,p 0x6cc5a8b94941320e61e58841842082102),(482,p 0x12948739c294a)] ?_
  decide +kernel

theorem step77375 : Forces 17 181 15 [1,3,8,0,0,6,0,13,0,9,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step96613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96614⟩, step96615⟩, True.intro⟩, step96616⟩, True.intro⟩, step96617⟩, True.intro⟩, step96618⟩, True.intro⟩, step96619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60658 : Forces 17 181 14 [1,3,8,0,0,6,0,13,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step77368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77369⟩, step77370⟩, True.intro⟩, step77371⟩, True.intro⟩, step77372⟩, True.intro⟩, step77373⟩, True.intro⟩, step77374⟩, step77375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77376 : Forces 17 181 15 [1,3,8,0,0,6,0,0,13,9,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step77377 : Forces 17 181 15 [1,3,8,14,0,6,0,0,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step77378 : Forces 17 181 15 [1,3,8,0,14,6,0,0,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(244,p 0x86141ac3a6ad431692ea94730839478c41862083102),(244,p 0x86141ac366ad431692ea94730839478c41862083102),(244,p 0x86141ac366ad431692ea92730839468c41862083102),(731,p 0x216cd6b0c96b5113c73982108),(976,p 0x3a6b5a2d6b2239ce)] ?_
  decide +kernel

theorem step96620 : Forces 17 181 16 [1,3,8,0,0,6,14,0,13,9,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step96621 : Forces 17 181 16 [1,3,8,15,0,6,14,0,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1111,p 0x85b35ac325ad44c841c314a),(555,p 0x2135ad16b588420294a)] ?_
  decide +kernel

theorem step96622 : Forces 17 181 16 [1,3,8,0,15,6,14,0,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x430a0d621356a1ab499290714830941478e41872083902),(328,p 0x430a0d61b356a18b497290714830841478c41862083102),(492,p 0x2135ad16b5884202108),(1639,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step121869 : Forces 17 181 17 [1,3,8,0,0,6,14,15,13,9,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step121870 : Forces 17 181 17 [1,3,8,16,0,6,14,15,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 28 ?_
  decide +kernel

theorem step121871 : Forces 17 181 17 [1,3,8,0,16,6,14,15,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step121872 : Forces 17 181 17 [1,3,8,0,0,6,14,15,13,9,16,10,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step151319 : Forces 17 181 18 [1,3,8,0,0,6,14,15,13,9,0,10,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab50c5a462d02d672678c41862083102),(4,p 0x10a0e69073109ab50c5a45ad02d672278c41862083102),(12,p 0x850734839874d5a862d22d682278c41852082902),(8,p 0x2141cd3262d42d691e58841842082102),(4,p 0x20e7192d6a1a2108),(2,p 0x839c2d6b162108)] ?_
  decide +kernel

theorem step151320 : Forces 17 181 18 [1,3,8,17,0,6,14,15,13,9,0,10,16,0,5,2] [] Required := by
  refine collision 1 4 7 9 28 ?_
  decide +kernel

theorem step151321 : Forces 17 181 18 [1,3,8,0,17,6,14,15,13,9,0,10,16,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step151322 : Forces 17 181 18 [1,3,8,0,0,6,14,15,13,9,17,10,16,0,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step151323 : Forces 17 181 18 [1,3,8,0,0,6,14,15,13,9,0,10,16,17,5,2] [] Required := by
  refine collision 8 10 13 15 22 ?_
  decide +kernel

theorem step121873 : Forces 17 181 17 [1,3,8,0,0,6,14,15,13,9,0,10,16,0,5,2] [] Required := by
  refine splitGap ?_ step151319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151320⟩, step151321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151322⟩, True.intro⟩, True.intro⟩, step151323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151324 : Forces 17 181 18 [1,3,8,0,0,6,14,15,13,9,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d672678c41862083102),(4,p 0x8506b109ab50c5a45ad02d672278c41862083102),(12,p 0x42835874d5a862d22d682278c41852082902),(8,p 0x2135ac3262d42d691e58841842082102),(4,p 0x1ad6992d6a1a2108),(2,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step151325 : Forces 17 181 18 [1,3,8,17,0,6,14,15,13,9,0,10,0,16,5,2] [] Required := by
  refine collision 1 4 7 9 28 ?_
  decide +kernel

theorem step151326 : Forces 17 181 18 [1,3,8,0,17,6,14,15,13,9,0,10,0,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step151327 : Forces 17 181 18 [1,3,8,0,0,6,14,15,13,9,17,10,0,16,5,2] [] Required := by
  refine priced 2 [(1,p 0x6cd6b06922106)] ?_
  decide +kernel

theorem step151328 : Forces 17 181 18 [1,3,8,0,0,6,14,15,13,9,0,10,17,16,5,2] [] Required := by
  refine collision 5 9 11 15 48 ?_
  decide +kernel

theorem step121874 : Forces 17 181 17 [1,3,8,0,0,6,14,15,13,9,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step151324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151325⟩, step151326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151327⟩, True.intro⟩, step151328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96623 : Forces 17 181 16 [1,3,8,0,0,6,14,15,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step121869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121870⟩, step121871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121872⟩, True.intro⟩, step121873⟩, step121874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121875 : Forces 17 181 17 [1,3,8,0,0,6,14,0,13,9,15,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step121876 : Forces 17 181 17 [1,3,8,16,0,6,14,0,13,9,15,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step121877 : Forces 17 181 17 [1,3,8,0,16,6,14,0,13,9,15,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step121878 : Forces 17 181 17 [1,3,8,0,0,6,14,16,13,9,15,10,0,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x430a0d6106ac735435a92278c41862083102),(312,p 0x218506b0735635aa2278c41862083102),(938,p 0x216cd6b06922106)] ?_
  decide +kernel

theorem step121879 : Forces 17 181 17 [1,3,8,0,0,6,14,0,13,9,15,10,16,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0e690730839639ca325a0e29062278c41862083102)] ?_
  decide +kernel

theorem step121880 : Forces 17 181 17 [1,3,8,0,0,6,14,0,13,9,15,10,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step96624 : Forces 17 181 16 [1,3,8,0,0,6,14,0,13,9,15,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step121875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121876⟩, step121877⟩, True.intro⟩, True.intro⟩, step121878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121879⟩, step121880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121881 : Forces 17 181 17 [1,3,8,0,0,6,14,0,13,9,0,10,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step121882 : Forces 17 181 17 [1,3,8,16,0,6,14,0,13,9,0,10,15,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141cd20e61d356a18b49729071283111ca40c51852882942),(769,p 0x41ce325ad44c841c314a)] ?_
  decide +kernel

theorem step121883 : Forces 17 181 17 [1,3,8,0,16,6,14,0,13,9,0,10,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step151329 : Forces 17 181 18 [1,3,8,0,0,6,14,16,13,9,0,10,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab50c5a462d02d672678c41862083102),(4,p 0x10a0e69073109ab50c5a45ad02d672278c41862083102),(12,p 0x850734839874d5a862d22d682278c41852082902),(8,p 0x2141cd3262d42d691e58841842082102),(4,p 0x20e7192d6a1a2108),(2,p 0x839c2d6b162108)] ?_
  decide +kernel

theorem step151330 : Forces 17 181 18 [1,3,8,17,0,6,14,16,13,9,0,10,15,0,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step151331 : Forces 17 181 18 [1,3,8,0,17,6,14,16,13,9,0,10,15,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141cd20e61d356a18b48b5a078c41862083102),(2308,p 0xe7385ad6)] ?_
  decide +kernel

theorem step151332 : Forces 17 181 18 [1,3,8,0,0,6,14,16,13,9,17,10,15,0,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step151333 : Forces 17 181 18 [1,3,8,0,0,6,14,16,13,9,0,10,15,17,5,2] [] Required := by
  refine collision 8 10 13 15 22 ?_
  decide +kernel

theorem step121884 : Forces 17 181 17 [1,3,8,0,0,6,14,16,13,9,0,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step151329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151330⟩, step151331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151332⟩, True.intro⟩, True.intro⟩, step151333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121885 : Forces 17 181 17 [1,3,8,0,0,6,14,0,13,9,16,10,15,0,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step151334 : Forces 17 181 18 [1,3,8,0,0,6,14,0,13,9,0,10,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e29062678c41862083102),(4,p 0x426ad431692e5a0e29062278c41862083102),(12,p 0x3a6ad431692e520e25062278c41852082902),(8,p 0x3262d42d692a4a0e21061e58841842082102),(4,p 0xc96b51121071a2108),(2,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step151335 : Forces 17 181 18 [1,3,8,17,0,6,14,0,13,9,0,10,15,16,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step151336 : Forces 17 181 18 [1,3,8,0,17,6,14,0,13,9,0,10,15,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step151337 : Forces 17 181 18 [1,3,8,0,0,6,14,17,13,9,0,10,15,16,5,2] [] Required := by
  refine collision 6 8 12 14 31 ?_
  decide +kernel

theorem step151338 : Forces 17 181 18 [1,3,8,0,0,6,14,0,13,9,17,10,15,16,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step121886 : Forces 17 181 17 [1,3,8,0,0,6,14,0,13,9,0,10,15,16,5,2] [] Required := by
  refine splitGap ?_ step151334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151335⟩, step151336⟩, True.intro⟩, True.intro⟩, step151337⟩, True.intro⟩, True.intro⟩, step151338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96625 : Forces 17 181 16 [1,3,8,0,0,6,14,0,13,9,0,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step121881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121882⟩, step121883⟩, True.intro⟩, True.intro⟩, step121884⟩, True.intro⟩, True.intro⟩, step121885⟩, True.intro⟩, True.intro⟩, step121886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96626 : Forces 17 181 16 [1,3,8,0,0,6,14,0,13,9,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step77379 : Forces 17 181 15 [1,3,8,0,0,6,14,0,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step96620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96621⟩, step96622⟩, True.intro⟩, True.intro⟩, step96623⟩, True.intro⟩, True.intro⟩, step96624⟩, True.intro⟩, step96625⟩, step96626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96627 : Forces 17 181 16 [1,3,8,0,0,6,0,14,13,9,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad4316918b41728e62678c41862083102),(4,p 0x86141ac426ad4316916b41728e62278c41862083102),(12,p 0x86141ac3a6ad4316916b41524e62278c41852082902),(8,p 0x4309ad619316a16b49320e61e58841842082102),(4,p 0x84d6b4c96b5111ce61a2108),(2,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step96628 : Forces 17 181 16 [1,3,8,15,0,6,0,14,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step96629 : Forces 17 181 16 [1,3,8,0,15,6,0,14,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(370,p 0x430a0d61d356a18b48b5a0a94730839478c41862083102),(371,p 0x430a0d61b356a18b48b5a0a94730839468c41862083102),(740,p 0x85b35ac325ad43c73982108),(741,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step121887 : Forces 17 181 17 [1,3,8,0,0,6,15,14,13,9,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step121888 : Forces 17 181 17 [1,3,8,16,0,6,15,14,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step121889 : Forces 17 181 17 [1,3,8,0,16,6,15,14,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step121890 : Forces 17 181 17 [1,3,8,0,0,6,15,14,13,9,16,10,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step121891 : Forces 17 181 17 [1,3,8,0,0,6,15,14,13,9,0,10,16,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839874d5a862d22d682268c41862083102),(1667,p 0xe7385ad6)] ?_
  decide +kernel

theorem step121892 : Forces 17 181 17 [1,3,8,0,0,6,15,14,13,9,0,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step96630 : Forces 17 181 16 [1,3,8,0,0,6,15,14,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step121887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121888⟩, step121889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121890⟩, True.intro⟩, step121891⟩, step121892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96631 : Forces 17 181 16 [1,3,8,0,0,6,0,14,13,9,15,10,0,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x218506b0835639aa1ad49728e62278c41862083102),(312,p 0x10c2835839ab1ad51528e62278c41862083102),(937,p 0x10b66b584473986922106)] ?_
  decide +kernel

theorem step96632 : Forces 17 181 16 [1,3,8,0,0,6,0,14,13,9,0,10,15,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad4316916b41528e62268c41862083102),(1667,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step96633 : Forces 17 181 16 [1,3,8,0,0,6,0,14,13,9,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step77380 : Forces 17 181 15 [1,3,8,0,0,6,0,14,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step96627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96628⟩, step96629⟩, True.intro⟩, step96630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96631⟩, True.intro⟩, step96632⟩, step96633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77381 : Forces 17 181 15 [1,3,8,0,0,6,0,0,13,9,14,10,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x86141ac20d58d6a86b5265728e62278c41862083102),(666,p 0x109ad6933c73986922106)] ?_
  decide +kernel

theorem step77382 : Forces 17 181 15 [1,3,8,0,0,6,0,0,13,9,0,10,14,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x850734839884e5a86ad265528e62278c41862083102),(1,p 0x850734839874d5a862d25d528e62268c41862083102),(2,p 0x39ce2239ce)] ?_
  decide +kernel

theorem step77383 : Forces 17 181 15 [1,3,8,0,0,6,0,0,13,9,0,10,0,14,5,2] [] Required := by
  refine priced 5000 [(59,p 0x42835884e5a86ad265528e62278c41862083102),(235,p 0x42835874d5a862d25d524e62268c41862083102),(118,p 0x1d35ac325ad44d11ce61a48841842082102),(235,p 0x1b35ac325ad444f1ce61a2108),(706,p 0xd6b45ad644f1ce6162108)] ?_
  decide +kernel

theorem step60659 : Forces 17 181 14 [1,3,8,0,0,6,0,0,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step77376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77377⟩, step77378⟩, True.intro⟩, step77379⟩, step77380⟩, True.intro⟩, True.intro⟩, step77381⟩, True.intro⟩, step77382⟩, step77383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60660 : Forces 17 181 14 [1,3,8,0,0,6,0,0,0,9,13,10,0,0,5,2] [] Required := by
  refine priced 10000 [(46,p 0x10c2835841ab20d51b6592ce62688e41872083902),(138,p 0x10c2835841ab20d51b6572ce62688e41872083902),(231,p 0x10c2835841ab1cd51b65728e62278c41862083102),(184,p 0x10c283583dab1ad51965528e62278c41862083102),(277,p 0x42e9ad6154d120e61a48841842082102),(368,p 0x109ad69544f1ce61a2108)] ?_
  decide +kernel

theorem step60661 : Forces 17 181 14 [1,3,8,0,0,6,0,0,0,9,0,10,13,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x10a0e69073109cb51b65528e62278c41862083102),(192,p 0x10a0e69073109ab5195d528e62278c41862083102),(192,p 0x10a0e690730e9ab5195d528e62278c41862083102),(769,p 0xe7389a239ce),(385,p 0x2239ce)] ?_
  decide +kernel

theorem step60662 : Forces 17 181 14 [1,3,8,0,0,6,0,0,0,9,0,10,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step60663 : Forces 17 181 14 [1,3,8,0,0,6,0,0,0,9,0,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51965728e62678c41862083102),(4,p 0x2141cd4309ab5195d728e62278c41862083102),(12,p 0x2141cd42e9ab5195d524e62278c41852082902),(8,p 0x2141cd36c98b51755320e61e58841842082102),(4,p 0x41ce32c96b5154511ce61a2108),(2,p 0x41ce325ad64d11ce7162108)] ?_
  decide +kernel

theorem step60664 : Forces 17 181 14 [1,3,8,13,0,6,0,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x10a0e6a174d5a8caea92730f18a40c51862883142),(385,p 0x2141cd36c98b51755320e61e2948)] ?_
  decide +kernel

theorem step60665 : Forces 17 181 14 [1,3,8,0,13,6,0,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e6a174d5a8caea94730939478c41862083102),(1,p 0x10a0e6a174d5a8caea92730839468c41862083102),(2,p 0x1ee7192d6b2689e39cc),(1,p 0x1ce7192d6b264210)] ?_
  decide +kernel

end Pure17L181
