import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80588 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,9,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step80589 : Forces 17 181 15 [1,3,8,14,0,10,0,6,0,9,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step100673 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,9,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a0b94730939478c41862083102),(4,p 0x86141ac426ad464b4a0b94730839478c41862083102),(12,p 0x86141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x86135ac3262d45ca4a0990730739458841842082102),(4,p 0x426b5a64b5a852524473982108),(2,p 0x426b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step100674 : Forces 17 181 16 [1,3,8,15,14,10,0,6,0,9,0,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a0b94730939439c8),(4,p 0x86141ac426ad464b4a0b94730839439c8),(12,p 0x86141ac3a6ad464b4a0a92730839439c8),(8,p 0x4309ad619316a2e52504c839839ca),(4,p 0x2135ad325ad429292239cc),(2,p 0x2135ad16b5894a439ce)] ?_
  decide +kernel

theorem step100675 : Forces 17 181 16 [1,3,8,0,14,10,15,6,0,9,0,13,0,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x430a0d61d356a3262502d2714930949478c41862083102),(384,p 0x430a0d61b356a325a50292714930949478c41862083102),(1923,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step100676 : Forces 17 181 16 [1,3,8,0,14,10,0,6,15,9,0,13,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step100677 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,9,15,13,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step100678 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,9,0,13,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc366ad45cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step127074 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,9,0,13,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step127075 : Forces 17 181 17 [1,3,8,16,14,10,0,6,0,9,0,13,0,15,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step127076 : Forces 17 181 17 [1,3,8,0,14,10,16,6,0,9,0,13,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127077 : Forces 17 181 17 [1,3,8,0,14,10,0,6,16,9,0,13,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step154303 : Forces 17 181 18 [1,3,8,0,14,10,0,6,0,9,16,13,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154304 : Forces 17 181 18 [1,3,8,17,14,10,0,6,0,9,16,13,0,15,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step171667 : Forces 17 181 19 [1,3,8,0,14,10,17,6,0,9,16,13,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step171668 : Forces 17 181 19 [1,3,8,18,14,10,17,6,0,9,16,13,0,15,5,2] [] Required := by
  refine collision 1 4 10 12 29 ?_
  decide +kernel

theorem step171669 : Forces 17 181 19 [1,3,8,0,14,10,17,6,18,9,16,13,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step171670 : Forces 17 181 19 [1,3,8,0,14,10,17,6,0,9,16,13,18,15,5,2] [] Required := by
  refine collision 9 12 12 15 38 ?_
  decide +kernel

theorem step154305 : Forces 17 181 18 [1,3,8,0,14,10,17,6,0,9,16,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step171667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154306 : Forces 17 181 18 [1,3,8,0,14,10,0,6,17,9,16,13,0,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac1cd58d6a8a94730839468c41862083102),(1,p 0x6b5a4473982108)] ?_
  decide +kernel

theorem step154307 : Forces 17 181 18 [1,3,8,0,14,10,0,6,0,9,16,13,17,15,5,2] [] Required := by
  refine priced 9997 [(833,p 0x64b4a0a92730839468c41862083102),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step127078 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,9,16,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step154303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154304⟩, True.intro⟩, True.intro⟩, step154305⟩, True.intro⟩, step154306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127079 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,9,0,13,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step100679 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,9,0,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step127074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127075⟩, True.intro⟩, True.intro⟩, step127076⟩, True.intro⟩, step127077⟩, True.intro⟩, step127078⟩, True.intro⟩, step127079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80590 : Forces 17 181 15 [1,3,8,0,14,10,0,6,0,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step100673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100674⟩, True.intro⟩, True.intro⟩, step100675⟩, True.intro⟩, step100676⟩, True.intro⟩, step100677⟩, True.intro⟩, step100678⟩, step100679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100680 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,9,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step100681 : Forces 17 181 16 [1,3,8,15,0,10,14,6,0,9,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step127080 : Forces 17 181 17 [1,3,8,0,15,10,14,6,0,9,0,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step127081 : Forces 17 181 17 [1,3,8,16,15,10,14,6,0,9,0,13,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step127082 : Forces 17 181 17 [1,3,8,0,15,10,14,6,16,9,0,13,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step127083 : Forces 17 181 17 [1,3,8,0,15,10,14,6,0,9,16,13,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step127084 : Forces 17 181 17 [1,3,8,0,15,10,14,6,0,9,0,13,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step154308 : Forces 17 181 18 [1,3,8,0,15,10,14,6,0,9,0,13,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step154309 : Forces 17 181 18 [1,3,8,17,15,10,14,6,0,9,0,13,0,16,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step154310 : Forces 17 181 18 [1,3,8,0,15,10,14,6,17,9,0,13,0,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154311 : Forces 17 181 18 [1,3,8,0,15,10,14,6,0,9,17,13,0,16,5,2] [] Required := by
  refine collision 5 8 10 12 30 ?_
  decide +kernel

theorem step154312 : Forces 17 181 18 [1,3,8,0,15,10,14,6,0,9,0,13,17,16,5,2] [] Required := by
  refine collision 5 8 11 13 30 ?_
  decide +kernel

theorem step127085 : Forces 17 181 17 [1,3,8,0,15,10,14,6,0,9,0,13,0,16,5,2] [] Required := by
  refine splitGap ?_ step154308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154310⟩, True.intro⟩, step154311⟩, True.intro⟩, step154312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100682 : Forces 17 181 16 [1,3,8,0,15,10,14,6,0,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step127080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127082⟩, True.intro⟩, step127083⟩, True.intro⟩, step127084⟩, step127085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100683 : Forces 17 181 16 [1,3,8,0,0,10,14,6,15,9,0,13,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step100684 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,9,15,13,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step100685 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,9,0,13,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc366ad45cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step100686 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,9,0,13,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step80591 : Forces 17 181 15 [1,3,8,0,0,10,14,6,0,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step100680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100681⟩, step100682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100683⟩, True.intro⟩, step100684⟩, True.intro⟩, step100685⟩, step100686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80592 : Forces 17 181 15 [1,3,8,0,0,10,0,6,14,9,0,13,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(134,p 0x86141ac3a6ad4316918b41528e62268c41852082902),(357,p 0x86141ac366ad4316916b41528e62268c41852082902),(90,p 0x4309ad619316a16b49320e61a48841842082102),(133,p 0x85d35ac325ad44483986922106),(179,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step100687 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,9,14,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100688 : Forces 17 181 16 [1,3,8,15,0,10,0,6,0,9,14,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step127086 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,9,14,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x430a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x10c26b585ca4a0990730739458841842082102),(4,p 0x84d6b452524473982108),(2,p 0x2135ad12948739c2108)] ?_
  decide +kernel

theorem step127087 : Forces 17 181 17 [1,3,8,16,15,10,0,6,0,9,14,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step154313 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,9,14,13,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154314 : Forces 17 181 18 [1,3,8,17,15,10,16,6,0,9,14,13,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 32 ?_
  decide +kernel

theorem step154315 : Forces 17 181 18 [1,3,8,0,15,10,16,6,17,9,14,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step154316 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,9,14,13,17,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x42839a41cc1ce599312814938a49868c41862083102)] ?_
  decide +kernel

theorem step154317 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,9,14,13,0,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step127088 : Forces 17 181 17 [1,3,8,0,15,10,16,6,0,9,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step154313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154316⟩, step154317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127089 : Forces 17 181 17 [1,3,8,0,15,10,0,6,16,9,14,13,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step127090 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,9,14,13,16,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664c4a0a94730839468c41862083102),(1667,p 0xe73839ce)] ?_
  decide +kernel

theorem step127091 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,9,14,13,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100689 : Forces 17 181 16 [1,3,8,0,15,10,0,6,0,9,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step127086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127087⟩, True.intro⟩, True.intro⟩, step127088⟩, True.intro⟩, step127089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127090⟩, step127091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127092 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,9,14,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127093 : Forces 17 181 17 [1,3,8,16,0,10,15,6,0,9,14,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step154318 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,9,14,13,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154319 : Forces 17 181 18 [1,3,8,17,16,10,15,6,0,9,14,13,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step154320 : Forces 17 181 18 [1,3,8,0,16,10,15,6,17,9,14,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step171671 : Forces 17 181 19 [1,3,8,0,16,10,15,6,0,9,14,13,17,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step171672 : Forces 17 181 19 [1,3,8,18,16,10,15,6,0,9,14,13,17,0,5,2] [] Required := by
  refine collision 0 4 11 13 30 ?_
  decide +kernel

theorem step171673 : Forces 17 181 19 [1,3,8,0,16,10,15,6,18,9,14,13,17,0,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step171674 : Forces 17 181 19 [1,3,8,0,16,10,15,6,0,9,14,13,17,18,5,2] [] Required := by
  refine collision 5 7 13 16 25 ?_
  decide +kernel

theorem step154321 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,9,14,13,17,0,5,2] [] Required := by
  refine splitGap ?_ step171671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171675 : Forces 17 181 19 [1,3,8,0,16,10,15,6,0,9,14,13,0,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step171676 : Forces 17 181 19 [1,3,8,18,16,10,15,6,0,9,14,13,0,17,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step171677 : Forces 17 181 19 [1,3,8,0,16,10,15,6,18,9,14,13,0,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step171678 : Forces 17 181 19 [1,3,8,0,16,10,15,6,0,9,14,13,18,17,5,2] [] Required := by
  refine collision 5 8 11 13 31 ?_
  decide +kernel

theorem step154322 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,9,14,13,0,17,5,2] [] Required := by
  refine splitGap ?_ step171675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127094 : Forces 17 181 17 [1,3,8,0,16,10,15,6,0,9,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step154318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154321⟩, step154322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127095 : Forces 17 181 17 [1,3,8,0,0,10,15,6,16,9,14,13,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step154323 : Forces 17 181 18 [1,3,8,0,0,10,15,6,0,9,14,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154324 : Forces 17 181 18 [1,3,8,17,0,10,15,6,0,9,14,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step154325 : Forces 17 181 18 [1,3,8,0,17,10,15,6,0,9,14,13,16,0,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step154326 : Forces 17 181 18 [1,3,8,0,0,10,15,6,17,9,14,13,16,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step171679 : Forces 17 181 19 [1,3,8,0,0,10,15,6,0,9,14,13,16,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e29262678c41862083102),(4,p 0x64b4a05a4e29262278c41862083102),(12,p 0x64b4a0524e25262278c41852082902),(8,p 0x2e525025271e58841842082102),(4,p 0x29291a2108),(2,p 0x2529162108)] ?_
  decide +kernel

theorem step171680 : Forces 17 181 19 [1,3,8,18,0,10,15,6,0,9,14,13,16,17,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step171681 : Forces 17 181 19 [1,3,8,0,18,10,15,6,0,9,14,13,16,17,5,2] [] Required := by
  refine collision 4 7 10 13 43 ?_
  decide +kernel

theorem step171682 : Forces 17 181 19 [1,3,8,0,0,10,15,6,18,9,14,13,16,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step154327 : Forces 17 181 18 [1,3,8,0,0,10,15,6,0,9,14,13,16,17,5,2] [] Required := by
  refine splitGap ?_ step171679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171680⟩, step171681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127096 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,9,14,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step154323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154324⟩, step154325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127097 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,9,14,13,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100690 : Forces 17 181 16 [1,3,8,0,0,10,15,6,0,9,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step127092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127093⟩, step127094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127096⟩, step127097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100691 : Forces 17 181 16 [1,3,8,0,0,10,0,6,15,9,14,13,0,0,5,2] [] Required := by
  refine priced 5000 [(373,p 0x10c283583dab1ad51728e62268c41862083102),(75,p 0x4309ad61320e61a58841842082102),(149,p 0x109ad6911ce61a2108)] ?_
  decide +kernel

theorem step127098 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,9,14,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step127099 : Forces 17 181 17 [1,3,8,16,0,10,0,6,0,9,14,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step127100 : Forces 17 181 17 [1,3,8,0,16,10,0,6,0,9,14,13,15,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664c4a0a94730839468c41862083102),(1667,p 0xe73839ce)] ?_
  decide +kernel

theorem step154328 : Forces 17 181 18 [1,3,8,0,0,10,16,6,0,9,14,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154329 : Forces 17 181 18 [1,3,8,17,0,10,16,6,0,9,14,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step154330 : Forces 17 181 18 [1,3,8,0,17,10,16,6,0,9,14,13,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step154331 : Forces 17 181 18 [1,3,8,0,0,10,16,6,17,9,14,13,15,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step154332 : Forces 17 181 18 [1,3,8,0,0,10,16,6,0,9,14,13,15,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step127101 : Forces 17 181 17 [1,3,8,0,0,10,16,6,0,9,14,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step154328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154329⟩, step154330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127102 : Forces 17 181 17 [1,3,8,0,0,10,0,6,16,9,14,13,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x42839a41cc1ce59528e62268c41852082902)] ?_
  decide +kernel

theorem step127103 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,9,14,13,15,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100692 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,9,14,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step127098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127099⟩, step127100⟩, True.intro⟩, step127101⟩, True.intro⟩, step127102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127104 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,9,14,13,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step127105 : Forces 17 181 17 [1,3,8,16,0,10,0,6,0,9,14,13,0,15,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step154333 : Forces 17 181 18 [1,3,8,0,16,10,0,6,0,9,14,13,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154334 : Forces 17 181 18 [1,3,8,17,16,10,0,6,0,9,14,13,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939439c8),(4,p 0x10a0d6106ac6b5464b4a0b94730839439c8),(12,p 0x10a0d60e6ac6b5464b4a0a92730839439c8),(8,p 0x2135ac2e52504c839839ca),(4,p 0x6b5a29292239cc),(2,p 0x1ad6894a439ce)] ?_
  decide +kernel

theorem step154335 : Forces 17 181 18 [1,3,8,0,16,10,17,6,0,9,14,13,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step154336 : Forces 17 181 18 [1,3,8,0,16,10,0,6,17,9,14,13,0,15,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step171683 : Forces 17 181 19 [1,3,8,0,16,10,0,6,0,9,14,13,17,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171684 : Forces 17 181 19 [1,3,8,18,16,10,0,6,0,9,14,13,17,15,5,2] [] Required := by
  refine collision 2 6 11 16 52 ?_
  decide +kernel

theorem step171685 : Forces 17 181 19 [1,3,8,0,16,10,18,6,0,9,14,13,17,15,5,2] [] Required := by
  refine collision 4 8 11 15 50 ?_
  decide +kernel

theorem step171686 : Forces 17 181 19 [1,3,8,0,16,10,0,6,18,9,14,13,17,15,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step154337 : Forces 17 181 18 [1,3,8,0,16,10,0,6,0,9,14,13,17,15,5,2] [] Required := by
  refine splitGap ?_ step171683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171684⟩, True.intro⟩, True.intro⟩, step171685⟩, True.intro⟩, step171686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127106 : Forces 17 181 17 [1,3,8,0,16,10,0,6,0,9,14,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step154333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154334⟩, True.intro⟩, True.intro⟩, step154335⟩, True.intro⟩, step154336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127107 : Forces 17 181 17 [1,3,8,0,0,10,16,6,0,9,14,13,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127108 : Forces 17 181 17 [1,3,8,0,0,10,0,6,16,9,14,13,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127109 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,9,14,13,16,15,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step100693 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,9,14,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step127104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127105⟩, step127106⟩, True.intro⟩, step127107⟩, True.intro⟩, step127108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80593 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,9,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step100687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100688⟩, step100689⟩, True.intro⟩, step100690⟩, True.intro⟩, step100691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100692⟩, step100693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80594 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,9,0,13,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x850734839874d5a8c96941524e62268c41852082902),(527,p 0x85073483986cd5a8b96941524e62268a41852082902),(526,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step100694 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,9,0,13,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step100695 : Forces 17 181 16 [1,3,8,15,0,10,0,6,0,9,0,13,0,14,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2141ac366ad464b4a0a92731118a40c51862883142),(1111,p 0x3a6b5864b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step127110 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,9,0,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step127111 : Forces 17 181 17 [1,3,8,16,15,10,0,6,0,9,0,13,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step154338 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,9,0,13,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step154339 : Forces 17 181 18 [1,3,8,17,15,10,16,6,0,9,0,13,0,14,5,2] [] Required := by
  refine collision 3 5 5 8 32 ?_
  decide +kernel

theorem step154340 : Forces 17 181 18 [1,3,8,0,15,10,16,6,17,9,0,13,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step154341 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,9,17,13,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step154342 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,9,0,13,17,14,5,2] [] Required := by
  refine priced 9 [(1,p 0xd98b5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step127112 : Forces 17 181 17 [1,3,8,0,15,10,16,6,0,9,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step154338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154340⟩, True.intro⟩, step154341⟩, True.intro⟩, step154342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127113 : Forces 17 181 17 [1,3,8,0,15,10,0,6,16,9,0,13,0,14,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step127114 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,9,16,13,0,14,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step127115 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,9,0,13,16,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step100696 : Forces 17 181 16 [1,3,8,0,15,10,0,6,0,9,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step127110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127111⟩, True.intro⟩, True.intro⟩, step127112⟩, True.intro⟩, step127113⟩, True.intro⟩, step127114⟩, True.intro⟩, step127115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100697 : Forces 17 181 16 [1,3,8,0,0,10,15,6,0,9,0,13,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step100698 : Forces 17 181 16 [1,3,8,0,0,10,0,6,15,9,0,13,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step127116 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,9,15,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step127117 : Forces 17 181 17 [1,3,8,16,0,10,0,6,0,9,15,13,0,14,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step154343 : Forces 17 181 18 [1,3,8,0,16,10,0,6,0,9,15,13,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154344 : Forces 17 181 18 [1,3,8,17,16,10,0,6,0,9,15,13,0,14,5,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step171687 : Forces 17 181 19 [1,3,8,0,16,10,17,6,0,9,15,13,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step171688 : Forces 17 181 19 [1,3,8,18,16,10,17,6,0,9,15,13,0,14,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step171689 : Forces 17 181 19 [1,3,8,0,16,10,17,6,18,9,15,13,0,14,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step171690 : Forces 17 181 19 [1,3,8,0,16,10,17,6,0,9,15,13,18,14,5,2] [] Required := by
  refine collision 9 12 12 15 37 ?_
  decide +kernel

theorem step154345 : Forces 17 181 18 [1,3,8,0,16,10,17,6,0,9,15,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step171687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154346 : Forces 17 181 18 [1,3,8,0,16,10,0,6,17,9,15,13,0,14,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step154347 : Forces 17 181 18 [1,3,8,0,16,10,0,6,0,9,15,13,17,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x2a525044839858841842082102),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step127118 : Forces 17 181 17 [1,3,8,0,16,10,0,6,0,9,15,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step154343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154344⟩, True.intro⟩, True.intro⟩, step154345⟩, True.intro⟩, step154346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127119 : Forces 17 181 17 [1,3,8,0,0,10,16,6,0,9,15,13,0,14,5,2] [] Required := by
  refine priced 4 [(1,p 0xf9ad61529281a48841842082102)] ?_
  decide +kernel

theorem step127120 : Forces 17 181 17 [1,3,8,0,0,10,0,6,16,9,15,13,0,14,5,2] [] Required := by
  refine priced 9998 [(714,p 0x4283583dab1ad51528e62268c41862083102),(1429,p 0x6b5a20e7162108)] ?_
  decide +kernel

theorem step127121 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,9,15,13,16,14,5,2] [] Required := by
  refine collision 9 12 12 16 37 ?_
  decide +kernel

theorem step100699 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,9,15,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step127116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127117⟩, step127118⟩, True.intro⟩, step127119⟩, True.intro⟩, step127120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100700 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,9,0,13,15,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x64b5a8a94941120e61a48841842082102)] ?_
  decide +kernel

theorem step80595 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,9,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step100694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100695⟩, step100696⟩, True.intro⟩, step100697⟩, True.intro⟩, step100698⟩, True.intro⟩, step100699⟩, True.intro⟩, step100700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63984 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step80588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80589⟩, step80590⟩, True.intro⟩, step80591⟩, True.intro⟩, step80592⟩, True.intro⟩, step80593⟩, True.intro⟩, step80594⟩, step80595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63985 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,9,0,0,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a8b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step63986 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,9,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step9037 : Forces 17 181 11 [1,3,8,0,0,0,10,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(139,p 0x218618505a8d9a940c49cbaa89041882084102),(208,p 0x218616cd5a8b96940a49c9a268a41852082902),(278,p 0x2185d6cc5a8b94940a49c8a258a41852082902),(417,p 0x2185b64c5a8b94940949c89e58841842082102),(208,p 0x217db64c5a8a94940949c89a58841842082102),(556,p 0x1d6d92d6b1a294a),(277,p 0x325ad6),(348,p 0x6318)] ?_
  decide +kernel

theorem step9038 : Forces 17 181 11 [1,3,8,0,0,0,0,6,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(308,p 0x2186174d5a86ad231682aaa268c41862083102),(307,p 0x218616cd5a862d231682aaa268c41852082902),(616,p 0x10c2db262d42d692689e58841842082102),(154,p 0x216d92d6b1e6962108)] ?_
  decide +kernel

theorem step63987 : Forces 17 181 14 [1,3,8,0,0,0,0,6,0,9,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51931282eaa678c41862083102),(4,p 0x21861418b1ac5192d282eaa278c41862083102),(12,p 0x21861398b1ac5192d282a9a278c41852082902),(8,p 0x2185b318b18c51729282689e58841842082102),(4,p 0x42db2631629292279a2108),(2,p 0x10b6631825291e6962108)] ?_
  decide +kernel

theorem step63988 : Forces 17 181 14 [1,3,8,13,0,0,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x10c2e9ac58d628b96941344f18a40c51852882942),(527,p 0x10c2d9ac58c628b96941344d18a40a51852882942),(526,p 0x42db663165494a089e314a),(526,p 0x10b6c98c58a4a489e294a),(1053,p 0x1b318c1e318c)] ?_
  decide +kernel

theorem step80596 : Forces 17 181 15 [1,3,8,0,13,0,0,6,0,9,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941754931478c41862083102),(4,p 0x10c30a0c58d628c96941754831478c41862083102),(12,p 0x10c309cc58d628c9694154c831478c41852082902),(8,p 0x10c2d98c58c628b94941344731458841842082102),(4,p 0x216d9318b1494913c63142108),(2,p 0x216cc6304a523c63182108)] ?_
  decide +kernel

theorem step80597 : Forces 17 181 15 [1,3,8,14,13,0,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0baa498a1cc40c61863083182),(4,p 0x86185062c6b1464b4a0baa418a1cc40c61863083182),(12,p 0x21861398b1ac5192d282a99062873103186),(8,p 0x8616cc62c63145ca4a09a2398a),(4,p 0x10b6c98c58a4a489e318a),(2,p 0x10b6631825291e318c)] ?_
  decide +kernel

theorem step100701 : Forces 17 181 16 [1,3,8,0,13,14,0,6,0,9,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step100702 : Forces 17 181 16 [1,3,8,15,13,14,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step127122 : Forces 17 181 17 [1,3,8,0,13,14,15,6,0,9,10,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430c28316358a3262502d2714930949478c41862083102),(4,p 0x21861418b1ac5192d2816938a49878c41862083102),(12,p 0x21861398b1ac5192d2814938949878c41852082902),(8,p 0x10c2d98c58c628b94940949c58841842082102),(4,p 0x10b6c98c58a4a42108),(2,p 0x42d98c6094a42108)] ?_
  decide +kernel

theorem step127123 : Forces 17 181 17 [1,3,8,16,13,14,15,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 29 ?_
  decide +kernel

theorem step127124 : Forces 17 181 17 [1,3,8,0,13,14,15,6,16,9,10,0,0,0,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step127125 : Forces 17 181 17 [1,3,8,0,13,14,15,6,0,9,10,16,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step127126 : Forces 17 181 17 [1,3,8,0,13,14,15,6,0,9,10,0,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x850734e9ac58d628b96940a49c68a41852082902),(1,p 0x1ce70c6304a52),(1,p 0xe7386318)] ?_
  decide +kernel

theorem step127127 : Forces 17 181 17 [1,3,8,0,13,14,15,6,0,9,10,0,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step100703 : Forces 17 181 16 [1,3,8,0,13,14,15,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step127122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127124⟩, True.intro⟩, True.intro⟩, step127125⟩, step127126⟩, step127127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100704 : Forces 17 181 16 [1,3,8,0,13,14,0,6,15,9,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(586,p 0x430c28316358a18c48c620b94730939478c41862083102),(73,p 0x10c2d9ac58c628990730739468a41852082902),(220,p 0x10c2d98c58c628990730739458841842082102),(73,p 0x8616cc62c63144c839858841842082102),(257,p 0x42d98c60739c2108)] ?_
  decide +kernel

theorem step127128 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,9,10,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x430a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x10c26b585ca4a0990730739458841842082102),(4,p 0x84d6b452524473982108),(2,p 0x2135ad12948739c2108)] ?_
  decide +kernel

theorem step127129 : Forces 17 181 17 [1,3,8,16,13,14,0,6,0,9,10,15,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step154348 : Forces 17 181 18 [1,3,8,0,13,14,16,6,0,9,10,15,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154349 : Forces 17 181 18 [1,3,8,17,13,14,16,6,0,9,10,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154350 : Forces 17 181 18 [1,3,8,0,13,14,16,6,17,9,10,15,0,0,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step154351 : Forces 17 181 18 [1,3,8,0,13,14,16,6,0,9,10,15,17,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x42839a41cc1ce599312816938949868c41862083102)] ?_
  decide +kernel

theorem step154352 : Forces 17 181 18 [1,3,8,0,13,14,16,6,0,9,10,15,0,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step127130 : Forces 17 181 17 [1,3,8,0,13,14,16,6,0,9,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step154348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154351⟩, step154352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127131 : Forces 17 181 17 [1,3,8,0,13,14,0,6,16,9,10,15,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step127132 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,9,10,15,16,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6907307b9664c4a0b92730839468c41862083102),(834,p 0xe73839ce)] ?_
  decide +kernel

theorem step154353 : Forces 17 181 18 [1,3,8,0,13,14,0,6,0,9,10,15,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154354 : Forces 17 181 18 [1,3,8,17,13,14,0,6,0,9,10,15,0,16,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154355 : Forces 17 181 18 [1,3,8,0,13,14,17,6,0,9,10,15,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154356 : Forces 17 181 18 [1,3,8,0,13,14,0,6,17,9,10,15,0,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154357 : Forces 17 181 18 [1,3,8,0,13,14,0,6,0,9,10,15,17,16,5,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839468c41862083102)] ?_
  decide +kernel

theorem step127133 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,9,10,15,0,16,5,2] [] Required := by
  refine splitGap ?_ step154353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154354⟩, True.intro⟩, True.intro⟩, step154355⟩, True.intro⟩, step154356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100705 : Forces 17 181 16 [1,3,8,0,13,14,0,6,0,9,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step127128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127129⟩, True.intro⟩, True.intro⟩, step127130⟩, True.intro⟩, step127131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127132⟩, step127133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100706 : Forces 17 181 16 [1,3,8,0,13,14,0,6,0,9,10,0,15,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42839a84d62c6b145cb4a0a90730839468a41852082902),(555,p 0x42839a74d62c6b145cb4a0a90730839468a41852082902),(1111,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step100707 : Forces 17 181 16 [1,3,8,0,13,14,0,6,0,9,10,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step80598 : Forces 17 181 15 [1,3,8,0,13,14,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100702⟩, True.intro⟩, True.intro⟩, step100703⟩, True.intro⟩, step100704⟩, True.intro⟩, True.intro⟩, step100705⟩, step100706⟩, step100707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80599 : Forces 17 181 15 [1,3,8,0,13,0,14,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x86174d62c6b145cb4a0524e44831468a41852082902),(1,p 0x7db318c1294863182108),(1,p 0x3ad98c6094a4318c),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step80600 : Forces 17 181 15 [1,3,8,0,13,0,0,6,14,9,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(458,p 0x86185062c6b14318918c41754931478c41862083102),(153,p 0x430ba6b16358a18c49544731468c41852082902),(458,p 0x2185b318b18c51344731458841842082102),(229,p 0x10b663183c63182108)] ?_
  decide +kernel

theorem step80601 : Forces 17 181 15 [1,3,8,0,13,0,0,6,0,9,10,14,0,0,5,2] [] Required := by
  refine priced 10000 [(638,p 0x86141ac1cd58d6a8c9894174c831468c41862083102),(213,p 0x86139ac1ad58d6a8c96941544831468a41852082902),(426,p 0x84d6b44a524463182108),(851,p 0x1d35ad1e318c),(212,p 0x1e318c)] ?_
  decide +kernel

theorem step80602 : Forces 17 181 15 [1,3,8,0,13,0,0,6,0,9,10,0,14,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x85073509ac58d628b96941544831468a41852082902),(588,p 0x850734e9ac58d628b96941544831458a41852082902),(589,p 0xe738631825291e318c)] ?_
  decide +kernel

theorem step80603 : Forces 17 181 15 [1,3,8,0,13,0,0,6,0,9,10,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step63989 : Forces 17 181 14 [1,3,8,0,13,0,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80597⟩, True.intro⟩, step80598⟩, step80599⟩, True.intro⟩, step80600⟩, True.intro⟩, True.intro⟩, step80601⟩, step80602⟩, step80603⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
