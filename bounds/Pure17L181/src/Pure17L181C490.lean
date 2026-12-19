import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80508 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,10,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step80509 : Forces 17 181 15 [1,3,8,14,0,9,0,6,0,10,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step80510 : Forces 17 181 15 [1,3,8,0,14,9,0,6,0,10,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x86141ac3a6ad464b4a0a94730839468c41862083102),(834,p 0x1d35ad16b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step100505 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,10,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step100506 : Forces 17 181 16 [1,3,8,15,0,9,14,6,0,10,0,13,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step100507 : Forces 17 181 16 [1,3,8,0,15,9,14,6,0,10,0,13,0,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x430a0d61d356a3262502d2714930949478c41862083102),(384,p 0x430a0d61b356a325a50292714930949478c41862083102),(1923,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step100508 : Forces 17 181 16 [1,3,8,0,0,9,14,6,15,10,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(446,p 0x218506b0d9ab50c5a462d02d672678c41862083102),(358,p 0x42e9ad6192d6a1a48841842082102),(1250,p 0x10b66b5864b5a86922106),(267,p 0x426b5a2d6b1a2108)] ?_
  decide +kernel

theorem step126822 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,10,15,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step126823 : Forces 17 181 17 [1,3,8,16,0,9,14,6,0,10,15,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step126824 : Forces 17 181 17 [1,3,8,0,16,9,14,6,0,10,15,13,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step126825 : Forces 17 181 17 [1,3,8,0,0,9,14,6,16,10,15,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x218506b0735635aa2278c41852082902),(769,p 0x216cd6b06922106)] ?_
  decide +kernel

theorem step126826 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,10,15,13,16,0,5,2] [] Required := by
  refine collision 5 8 11 13 29 ?_
  decide +kernel

theorem step126827 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,10,15,13,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100509 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,10,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step126822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126823⟩, step126824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126826⟩, step126827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126828 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,10,0,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step126829 : Forces 17 181 17 [1,3,8,16,0,9,14,6,0,10,0,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step126830 : Forces 17 181 17 [1,3,8,0,16,9,14,6,0,10,0,13,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step126831 : Forces 17 181 17 [1,3,8,0,0,9,14,6,16,10,0,13,15,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x85073483986cd5a862d22d682268c41852082902),(417,p 0x109ce6992d6a1a48841842082102),(833,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step126832 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,10,16,13,15,0,5,2] [] Required := by
  refine collision 5 8 10 12 29 ?_
  decide +kernel

theorem step126833 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,10,0,13,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100510 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,10,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step126828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126829⟩, step126830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126831⟩, True.intro⟩, step126832⟩, True.intro⟩, True.intro⟩, step126833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100511 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,10,0,13,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step80511 : Forces 17 181 15 [1,3,8,0,0,9,14,6,0,10,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step100505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100506⟩, step100507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100508⟩, True.intro⟩, step100509⟩, True.intro⟩, step100510⟩, step100511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80512 : Forces 17 181 15 [1,3,8,0,0,9,0,6,14,10,0,13,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(134,p 0x86141ac3a6ad4316918b41528e62268c41852082902),(357,p 0x86141ac366ad4316916b41528e62268c41852082902),(90,p 0x4309ad619316a16b49320e61a48841842082102),(133,p 0x85d35ac325ad44483986922106),(179,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step100512 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,14,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100513 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,10,14,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step100514 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,10,14,13,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step100515 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,10,14,13,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step100516 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,10,14,13,0,0,5,2] [] Required := by
  refine priced 5000 [(373,p 0x10c283583dab1ad51728e62268c41862083102),(75,p 0x4309ad61320e61a58841842082102),(149,p 0x109ad6911ce61a2108)] ?_
  decide +kernel

theorem step126834 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,14,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step126835 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,10,14,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step126836 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,10,14,13,15,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664c4a0a94730839468c41862083102),(1667,p 0xe73839ce)] ?_
  decide +kernel

theorem step154118 : Forces 17 181 18 [1,3,8,0,0,9,16,6,0,10,14,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154119 : Forces 17 181 18 [1,3,8,17,0,9,16,6,0,10,14,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step154120 : Forces 17 181 18 [1,3,8,0,17,9,16,6,0,10,14,13,15,0,5,2] [] Required := by
  refine collision 4 7 10 13 42 ?_
  decide +kernel

theorem step154121 : Forces 17 181 18 [1,3,8,0,0,9,16,6,17,10,14,13,15,0,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step154122 : Forces 17 181 18 [1,3,8,0,0,9,16,6,0,10,14,13,15,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step126837 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,10,14,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step154118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154119⟩, step154120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126838 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,10,14,13,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x42839a41cc1ce59528e62268c41852082902)] ?_
  decide +kernel

theorem step154123 : Forces 17 181 18 [1,3,8,0,0,9,0,6,0,10,14,13,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step154124 : Forces 17 181 18 [1,3,8,17,0,9,0,6,0,10,14,13,15,16,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step171603 : Forces 17 181 19 [1,3,8,0,17,9,0,6,0,10,14,13,15,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171604 : Forces 17 181 19 [1,3,8,18,17,9,0,6,0,10,14,13,15,16,5,2] [] Required := by
  refine collision 3 6 11 14 44 ?_
  decide +kernel

theorem step171605 : Forces 17 181 19 [1,3,8,0,17,9,18,6,0,10,14,13,15,16,5,2] [] Required := by
  refine collision 4 7 11 14 44 ?_
  decide +kernel

theorem step171606 : Forces 17 181 19 [1,3,8,0,17,9,0,6,18,10,14,13,15,16,5,2] [] Required := by
  refine collision 8 10 11 13 28 ?_
  decide +kernel

theorem step154125 : Forces 17 181 18 [1,3,8,0,17,9,0,6,0,10,14,13,15,16,5,2] [] Required := by
  refine splitGap ?_ step171603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171604⟩, True.intro⟩, True.intro⟩, step171605⟩, True.intro⟩, step171606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154126 : Forces 17 181 18 [1,3,8,0,0,9,17,6,0,10,14,13,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154127 : Forces 17 181 18 [1,3,8,0,0,9,0,6,17,10,14,13,15,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step126839 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,14,13,15,16,5,2] [] Required := by
  refine splitGap ?_ step154123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154124⟩, step154125⟩, True.intro⟩, step154126⟩, True.intro⟩, step154127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100517 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,14,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step126834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126835⟩, step126836⟩, True.intro⟩, step126837⟩, True.intro⟩, step126838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126840 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,14,13,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step126841 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,10,14,13,0,15,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step154128 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,10,14,13,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154129 : Forces 17 181 18 [1,3,8,17,16,9,0,6,0,10,14,13,0,15,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step171607 : Forces 17 181 19 [1,3,8,0,16,9,17,6,0,10,14,13,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step171608 : Forces 17 181 19 [1,3,8,18,16,9,17,6,0,10,14,13,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step171609 : Forces 17 181 19 [1,3,8,0,16,9,17,6,18,10,14,13,0,15,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step176865 : Forces 17 181 20 [1,3,8,0,16,9,17,6,0,10,14,13,18,15,5,2] [19] Required := by
  refine priced 282 [(4,p 0x3262502d2714930949478c41862083102),(4,p 0x192d2816938a49878c41862083102),(12,p 0x192d2814938949878c41852082902),(8,p 0xb94940949c58841842082102),(4,p 0xa4a42108),(2,p 0x94a42108)] ?_
  decide +kernel

theorem step176866 : Forces 17 181 20 [1,3,8,19,16,9,17,6,0,10,14,13,18,15,5,2] [] Required := by
  refine collision 1 5 11 14 46 ?_
  decide +kernel

theorem step176867 : Forces 17 181 20 [1,3,8,0,16,9,17,6,19,10,14,13,18,15,5,2] [] Required := by
  refine collision 5 9 11 15 51 ?_
  decide +kernel

theorem step171610 : Forces 17 181 19 [1,3,8,0,16,9,17,6,0,10,14,13,18,15,5,2] [] Required := by
  refine splitGap ?_ step176865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154130 : Forces 17 181 18 [1,3,8,0,16,9,17,6,0,10,14,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step171607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154131 : Forces 17 181 18 [1,3,8,0,16,9,0,6,17,10,14,13,0,15,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step154132 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,10,14,13,17,15,5,2] [] Required := by
  refine collision 9 12 12 15 37 ?_
  decide +kernel

theorem step126842 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,10,14,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step154128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154129⟩, True.intro⟩, True.intro⟩, step154130⟩, True.intro⟩, step154131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126843 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,10,14,13,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step126844 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,10,14,13,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step154133 : Forces 17 181 18 [1,3,8,0,0,9,0,6,0,10,14,13,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step154134 : Forces 17 181 18 [1,3,8,17,0,9,0,6,0,10,14,13,16,15,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step171611 : Forces 17 181 19 [1,3,8,0,17,9,0,6,0,10,14,13,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171612 : Forces 17 181 19 [1,3,8,18,17,9,0,6,0,10,14,13,16,15,5,2] [] Required := by
  refine collision 3 6 11 14 44 ?_
  decide +kernel

theorem step171613 : Forces 17 181 19 [1,3,8,0,17,9,18,6,0,10,14,13,16,15,5,2] [] Required := by
  refine collision 4 7 11 14 44 ?_
  decide +kernel

theorem step171614 : Forces 17 181 19 [1,3,8,0,17,9,0,6,18,10,14,13,16,15,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step154135 : Forces 17 181 18 [1,3,8,0,17,9,0,6,0,10,14,13,16,15,5,2] [] Required := by
  refine splitGap ?_ step171611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171612⟩, True.intro⟩, True.intro⟩, step171613⟩, True.intro⟩, step171614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154136 : Forces 17 181 18 [1,3,8,0,0,9,17,6,0,10,14,13,16,15,5,2] [] Required := by
  refine priced 4 [(1,p 0x1529281a48841842082102)] ?_
  decide +kernel

theorem step154137 : Forces 17 181 18 [1,3,8,0,0,9,0,6,17,10,14,13,16,15,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step126845 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,14,13,16,15,5,2] [] Required := by
  refine splitGap ?_ step154133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154134⟩, step154135⟩, True.intro⟩, step154136⟩, True.intro⟩, step154137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100518 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,14,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step126840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126841⟩, step126842⟩, True.intro⟩, step126843⟩, True.intro⟩, step126844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80513 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,10,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step100512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100513⟩, step100514⟩, True.intro⟩, step100515⟩, True.intro⟩, step100516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100517⟩, step100518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100519 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,0,13,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step100520 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,10,0,13,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step100521 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,10,0,13,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc366ad45cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step100522 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,10,0,13,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc366ad45cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step100523 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,10,0,13,14,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x42839a41cc366ad4316916b41528e62268c41862083102),(667,p 0x42839a41cc366ad4316916b41528e62268a41852082902)] ?_
  decide +kernel

theorem step126846 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,15,13,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step126847 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,10,15,13,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step126848 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,10,15,13,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step126849 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,10,15,13,14,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step126850 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,10,15,13,14,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x42839a41cc1ce59528e62268c41852082902)] ?_
  decide +kernel

theorem step126851 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,15,13,14,16,5,2] [] Required := by
  refine priced 9998 [(833,p 0xc96941524e62268c41852082902),(417,p 0xa94941120e61a48841842082102),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step100524 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,15,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step126846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126847⟩, step126848⟩, True.intro⟩, step126849⟩, True.intro⟩, step126850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100525 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,0,13,14,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step80514 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,10,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step100519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100520⟩, step100521⟩, True.intro⟩, step100522⟩, True.intro⟩, step100523⟩, True.intro⟩, step100524⟩, True.intro⟩, True.intro⟩, step100525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100526 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,0,13,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step100527 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,10,0,13,0,14,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2141ac366ad464b4a0a92731118a40c51862883142),(1111,p 0x3a6b5864b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step126852 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,10,0,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step126853 : Forces 17 181 17 [1,3,8,16,15,9,0,6,0,10,0,13,0,14,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step126854 : Forces 17 181 17 [1,3,8,0,15,9,16,6,0,10,0,13,0,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0d98b5172d2814938949868c41852082902),(1,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step126855 : Forces 17 181 17 [1,3,8,0,15,9,0,6,16,10,0,13,0,14,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d61b356a18b48b5a0a94730839468c41862083102),(1667,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step154138 : Forces 17 181 18 [1,3,8,0,15,9,0,6,0,10,16,13,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154139 : Forces 17 181 18 [1,3,8,17,15,9,0,6,0,10,16,13,0,14,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step154140 : Forces 17 181 18 [1,3,8,0,15,9,17,6,0,10,16,13,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step154141 : Forces 17 181 18 [1,3,8,0,15,9,0,6,17,10,16,13,0,14,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac1cd58d6a8a94730839468c41862083102),(1,p 0x6b5a4473982108)] ?_
  decide +kernel

theorem step154142 : Forces 17 181 18 [1,3,8,0,15,9,0,6,0,10,16,13,17,14,5,2] [] Required := by
  refine priced 9997 [(833,p 0x64b4a0a92730839468c41862083102),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step126856 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,10,16,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step154138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154139⟩, True.intro⟩, True.intro⟩, step154140⟩, True.intro⟩, step154141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126857 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,10,0,13,16,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x3662d45cb4a0a92730839468c41852082902),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step100528 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,10,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step126852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126853⟩, True.intro⟩, True.intro⟩, step126854⟩, True.intro⟩, step126855⟩, True.intro⟩, step126856⟩, True.intro⟩, step126857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100529 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,10,0,13,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step100530 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,10,0,13,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step126858 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,15,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step126859 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,10,15,13,0,14,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step126860 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,10,15,13,0,14,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step126861 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,10,15,13,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step126862 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,10,15,13,0,14,5,2] [] Required := by
  refine priced 10000 [(645,p 0x42835839ab1ad51528e62268c41862083102),(323,p 0x109ad61320e61a58841842082102),(645,p 0x1ad6911ce61a2108)] ?_
  decide +kernel

theorem step126863 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,15,13,16,14,5,2] [] Required := by
  refine priced 9998 [(833,p 0xc96941524e62268c41852082902),(417,p 0xa94941120e61a48841842082102),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step100531 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,15,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step126858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126859⟩, step126860⟩, True.intro⟩, step126861⟩, True.intro⟩, step126862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100532 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,0,13,15,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x64b5a8a94941120e61a48841842082102)] ?_
  decide +kernel

theorem step80515 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,10,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step100526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100527⟩, step100528⟩, True.intro⟩, step100529⟩, True.intro⟩, step100530⟩, True.intro⟩, step100531⟩, True.intro⟩, step100532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63957 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,10,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step80508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80509⟩, step80510⟩, True.intro⟩, step80511⟩, True.intro⟩, step80512⟩, True.intro⟩, step80513⟩, True.intro⟩, step80514⟩, step80515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80516 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,10,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step80517 : Forces 17 181 15 [1,3,8,14,0,9,0,6,0,10,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(617,p 0x8507350b662d45cb4a0a92731118a40c51862883142),(371,p 0x10a0e69b64c5a8a94941120e61a2948),(740,p 0x839c6d92d6a2a5250448398314a)] ?_
  decide +kernel

theorem step80518 : Forces 17 181 15 [1,3,8,0,14,9,0,6,0,10,0,0,13,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x8507350b66ad45cb4a0a92730839468c41852082902),(1,p 0xe738c96b5894a439ce)] ?_
  decide +kernel

theorem step80519 : Forces 17 181 15 [1,3,8,0,0,9,14,6,0,10,0,0,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x8507350b66ad45cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step80520 : Forces 17 181 15 [1,3,8,0,0,9,0,6,14,10,0,0,13,0,5,2] [] Required := by
  refine priced 9997 [(204,p 0x8507350b66ad4316916b41528e62268c41862083102),(612,p 0x8507350b66ad4316916b41524e62268a41852082902),(408,p 0x42839a6d9316a16b49320e61e58841842082102),(205,p 0x739c64b5ac294a)] ?_
  decide +kernel

theorem step100533 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,14,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100534 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,10,14,0,13,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42839a84d62c6b145cb4a0a92731118a40c51862883142),(833,p 0x850734d98c58c628b94941320e61e2948)] ?_
  decide +kernel

theorem step100535 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,10,14,0,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step100536 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,10,14,0,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step100537 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,10,14,0,13,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x42839a84f62c6b14318918c41728e62668c41862083102),(1,p 0x10a0e69b318b18c51320e61a58841842082102)] ?_
  decide +kernel

theorem step126864 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,14,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step126865 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,10,14,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step154143 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,10,14,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a0b94730939478c41862083102),(4,p 0x10a0e690730839664b4a0b94730839478c41862083102),(12,p 0x10a0e690730739664b4a0a92730839478c41852082902),(8,p 0x42839a5ca4a0990730739458841842082102),(4,p 0x1073852524473982108),(2,p 0x41ce12948739c2108)] ?_
  decide +kernel

theorem step154144 : Forces 17 181 18 [1,3,8,17,16,9,0,6,0,10,14,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step154145 : Forces 17 181 18 [1,3,8,0,16,9,17,6,0,10,14,15,13,0,5,2] [] Required := by
  refine collision 4 7 10 13 42 ?_
  decide +kernel

theorem step154146 : Forces 17 181 18 [1,3,8,0,16,9,0,6,17,10,14,15,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x2141cd20e60e72ca94730839468c41862083102),(1667,p 0xe73839ce)] ?_
  decide +kernel

theorem step154147 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,10,14,15,13,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step126866 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,10,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step154143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154144⟩, True.intro⟩, True.intro⟩, step154145⟩, True.intro⟩, step154146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154148 : Forces 17 181 18 [1,3,8,0,0,9,16,6,0,10,14,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154149 : Forces 17 181 18 [1,3,8,17,0,9,16,6,0,10,14,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step154150 : Forces 17 181 18 [1,3,8,0,17,9,16,6,0,10,14,15,13,0,5,2] [] Required := by
  refine collision 4 7 10 13 42 ?_
  decide +kernel

theorem step154151 : Forces 17 181 18 [1,3,8,0,0,9,16,6,17,10,14,15,13,0,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step154152 : Forces 17 181 18 [1,3,8,0,0,9,16,6,0,10,14,15,13,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step126867 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,10,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step154148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154149⟩, step154150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126868 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,10,14,15,13,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x42839a41cc1ce59528e62268c41852082902)] ?_
  decide +kernel

theorem step126869 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,10,14,15,13,16,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step100538 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step126864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126865⟩, step126866⟩, True.intro⟩, step126867⟩, True.intro⟩, step126868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100539 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,10,14,0,13,15,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cc62ca94941120e61a48841842082102),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step80521 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,10,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step100533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100534⟩, step100535⟩, True.intro⟩, step100536⟩, True.intro⟩, step100537⟩, True.intro⟩, True.intro⟩, step100538⟩, True.intro⟩, step100539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80522 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,10,0,14,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a8b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step80523 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,10,0,0,13,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b64b5a8a94941120e61a48841842082102)] ?_
  decide +kernel

theorem step63958 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,10,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step80516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80517⟩, step80518⟩, True.intro⟩, step80519⟩, True.intro⟩, step80520⟩, True.intro⟩, step80521⟩, step80522⟩, True.intro⟩, step80523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63959 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,10,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step63960 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,0,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b36c98941728e62678c41862083102),(4,p 0x21861418b36c96941728e62278c41862083102),(12,p 0x21861398b36c96941524e62278c41852082902),(8,p 0x2185b318b32b94941320e61e58841842082102),(4,p 0x85b64c62cb9494911ce61a2108),(2,p 0x85b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step63961 : Forces 17 181 14 [1,3,8,13,0,9,0,6,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x10c30a0c59b64c4a0b9473131ca40c51862883142),(334,p 0x10c2d9ac5995cb4a0990730d18a40a51852882942),(1000,p 0x2175b318b2ea92941120e61a2948)] ?_
  decide +kernel

theorem step80524 : Forces 17 181 15 [1,3,8,0,13,9,0,6,0,0,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a0b94730939478c41862083102),(4,p 0x10c30a0c59b64b4a0b94730839478c41862083102),(12,p 0x10c309cc59b64b4a0a92730839478c41852082902),(8,p 0x10c2d98c5995ca4a0990730739458841842082102),(4,p 0x216d9318b2e52524473982108),(2,p 0x216cc630a92948739c2108)] ?_
  decide +kernel

theorem step80525 : Forces 17 181 15 [1,3,8,14,13,9,0,6,0,0,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step80526 : Forces 17 181 15 [1,3,8,0,13,9,14,6,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 10004 [(133,p 0x86185062cdb262502d2714930949489041872083902),(534,p 0x86185062cdb262502d2714930949478c41862083102),(666,p 0x10b663185494a42108),(667,p 0xd6b45294)] ?_
  decide +kernel

theorem step80527 : Forces 17 181 15 [1,3,8,0,13,9,0,6,14,0,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(606,p 0x86185062cd98a48c520b94730939478c41862083102),(55,p 0x8616cd62cc96a48b520992730839468c41862083102),(221,p 0x8616cc62cc96a48a520990730739458841842082102),(358,p 0x85b318c14a50739c2108)] ?_
  decide +kernel

theorem step100540 : Forces 17 181 16 [1,3,8,0,13,9,0,6,0,14,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step100541 : Forces 17 181 16 [1,3,8,15,13,9,0,6,0,14,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step100542 : Forces 17 181 16 [1,3,8,0,13,9,15,6,0,14,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step100543 : Forces 17 181 16 [1,3,8,0,13,9,0,6,15,14,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(633,p 0x430c28316358a18c48c620b94730939478c41862083102),(126,p 0x10c2d9ac58c628992730839468c41862083102),(254,p 0x42db263164473982108)] ?_
  decide +kernel

theorem step100544 : Forces 17 181 16 [1,3,8,0,13,9,0,6,0,14,10,15,0,0,5,2] [] Required := by
  refine priced 10003 [(566,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(189,p 0x430a0d60f6ac6b5464b4a0a92730839478c41862083102),(188,p 0x84d6b44a524473982108),(189,p 0x74d6b439ce)] ?_
  decide +kernel

theorem step126870 : Forces 17 181 17 [1,3,8,0,13,9,0,6,0,14,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step126871 : Forces 17 181 17 [1,3,8,16,13,9,0,6,0,14,10,0,15,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step126872 : Forces 17 181 17 [1,3,8,0,13,9,16,6,0,14,10,0,15,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step126873 : Forces 17 181 17 [1,3,8,0,13,9,0,6,16,14,10,0,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step126874 : Forces 17 181 17 [1,3,8,0,13,9,0,6,0,14,10,16,15,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0e690730839664c4a0b94730939478c41862083102),(196,p 0x10a0e69073073965cb4a0a92730839468c41862083102),(589,p 0xe73839ce)] ?_
  decide +kernel

theorem step154153 : Forces 17 181 18 [1,3,8,0,13,9,0,6,0,14,10,0,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154154 : Forces 17 181 18 [1,3,8,17,13,9,0,6,0,14,10,0,15,16,5,2] [] Required := by
  refine collision 2 5 12 16 38 ?_
  decide +kernel

theorem step154155 : Forces 17 181 18 [1,3,8,0,13,9,17,6,0,14,10,0,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154156 : Forces 17 181 18 [1,3,8,0,13,9,0,6,17,14,10,0,15,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154157 : Forces 17 181 18 [1,3,8,0,13,9,0,6,0,14,10,17,15,16,5,2] [] Required := by
  refine priced 9997 [(833,p 0x64b4a0a92730839468c41862083102),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step126875 : Forces 17 181 17 [1,3,8,0,13,9,0,6,0,14,10,0,15,16,5,2] [] Required := by
  refine splitGap ?_ step154153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154154⟩, True.intro⟩, True.intro⟩, step154155⟩, True.intro⟩, step154156⟩, True.intro⟩, True.intro⟩, step154157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100545 : Forces 17 181 16 [1,3,8,0,13,9,0,6,0,14,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step126870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126871⟩, True.intro⟩, True.intro⟩, step126872⟩, True.intro⟩, step126873⟩, True.intro⟩, True.intro⟩, step126874⟩, True.intro⟩, step126875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100546 : Forces 17 181 16 [1,3,8,0,13,9,0,6,0,14,10,0,0,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step80528 : Forces 17 181 15 [1,3,8,0,13,9,0,6,0,14,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100541⟩, True.intro⟩, True.intro⟩, step100542⟩, True.intro⟩, step100543⟩, True.intro⟩, True.intro⟩, step100544⟩, step100545⟩, step100546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80529 : Forces 17 181 15 [1,3,8,0,13,9,0,6,0,0,10,14,0,0,5,2] [] Required := by
  refine priced 10004 [(561,p 0x86141ac20d59b64c4a0b94730939478c41862083102),(187,p 0x86141ac20d59b64b4a0a92730839478c41862083102),(280,p 0x2135ad2e4a524473982108)] ?_
  decide +kernel

theorem step80530 : Forces 17 181 15 [1,3,8,0,13,9,0,6,0,0,10,0,14,0,5,2] [] Required := by
  refine priced 10000 [(513,p 0x8507350a0c59b64c4a0b94730939478c41862083102),(256,p 0x85073509cc59b5cb4a0a92730839468c41862083102),(257,p 0x20e70c630ba64a504473982108),(256,p 0x1ce70a52839ce),(256,p 0xe7385294)] ?_
  decide +kernel

theorem step80531 : Forces 17 181 15 [1,3,8,0,13,9,0,6,0,0,10,0,0,14,5,2] [] Required := by
  refine priced 10004 [(345,p 0x4309ec59b64b4a0a92730839468c41862083102),(345,p 0x4309cc59b5cb4a0992730839468c41862083102),(344,p 0x1b64c62cba64a504473982108),(1380,p 0x1b318c2e992940839c2108),(345,p 0x3663185494a439ce)] ?_
  decide +kernel

theorem step63962 : Forces 17 181 14 [1,3,8,0,13,9,0,6,0,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80525⟩, True.intro⟩, True.intro⟩, step80526⟩, True.intro⟩, step80527⟩, step80528⟩, True.intro⟩, step80529⟩, step80530⟩, step80531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80532 : Forces 17 181 15 [1,3,8,0,0,9,13,6,0,0,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a05a4e29262678c41862083102),(4,p 0x10c30a0c59b64b4a05a4e29262278c41862083102),(12,p 0x10c309cc59b64b4a0524e25262278c41852082902),(8,p 0x8616cc62ccae525025271e58841842082102),(4,p 0x10b6c98c59729291a2108),(2,p 0x42d98c6152529162108)] ?_
  decide +kernel

theorem step80533 : Forces 17 181 15 [1,3,8,14,0,9,13,6,0,0,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step80534 : Forces 17 181 15 [1,3,8,0,14,9,13,6,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 10004 [(133,p 0x86185062cdb262502d2714930949489041872083902),(534,p 0x86185062cdb262502d2714930949478c41862083102),(666,p 0x10b663185494a42108),(667,p 0xd6b45294)] ?_
  decide +kernel

theorem step80535 : Forces 17 181 15 [1,3,8,0,0,9,13,6,14,0,10,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x86185062cd98a48c5205a8e29462678c41862083102),(1,p 0x2185b318b325a9229481e58841842082102),(1,p 0x10b66318294a162108)] ?_
  decide +kernel

theorem step80536 : Forces 17 181 15 [1,3,8,0,0,9,13,6,0,14,10,0,0,0,5,2] [] Required := by
  refine priced 10006 [(135,p 0x86185062c6b1464c4a05a4e29262688e41862083102),(406,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(270,p 0x10bad98c59525281a48841842082102),(811,p 0x42db263164c94a06922106)] ?_
  decide +kernel

theorem step80537 : Forces 17 181 15 [1,3,8,0,0,9,13,6,0,0,10,14,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x86141ac20d59b64c4a05a4e29262678c41862083102),(294,p 0x10ba6b585d325281a48841842082102),(589,p 0x42d9ad6174c94a06922106),(294,p 0xd6b45294)] ?_
  decide +kernel

theorem step100547 : Forces 17 181 16 [1,3,8,0,0,9,13,6,0,0,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a05a4e29262678c41862083102),(4,p 0x8507350a0c59b64b4a05a4e29262278c41862083102),(12,p 0x85073509cc59b64b4a0524e25262278c41852082902),(8,p 0x42839a6cc62ccae525025271e58841842082102),(4,p 0x10738c98c59729291a2108),(2,p 0x41ce18c6152529162108)] ?_
  decide +kernel

theorem step100548 : Forces 17 181 16 [1,3,8,15,0,9,13,6,0,0,10,0,14,0,5,2] [] Required := by
  refine priced 9998 [(227,p 0x42839a85062cdb262502d2716931324a41051882884142),(455,p 0x2139cd3663165d525281a2948),(1363,p 0x10738d98c5975494a0314a),(455,p 0x10738c98c5974c94a0314a)] ?_
  decide +kernel

theorem step100549 : Forces 17 181 16 [1,3,8,0,15,9,13,6,0,0,10,0,14,0,5,2] [] Required := by
  refine priced 9996 [(571,p 0x42839a85062cdb25a502d2714930949488e41872083902),(286,p 0x1073863185c94a42108),(2286,p 0x739c318c2a4a52)] ?_
  decide +kernel

theorem step100550 : Forces 17 181 16 [1,3,8,0,0,9,13,6,15,0,10,0,14,0,5,2] [] Required := by
  refine priced 137 [(1,p 0x42839a85062cd98a48c5205a8e29462688e41862083102),(7,p 0x42839a85062cd98a48c5205a8e29462678c41862083102),(4,p 0x10a0e69b318b325a9229481e58841842082102),(2,p 0x84e734d98c59729491a48841842082102),(3,p 0x107386318294a162108)] ?_
  decide +kernel

theorem step126876 : Forces 17 181 17 [1,3,8,0,0,9,13,6,0,15,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step126877 : Forces 17 181 17 [1,3,8,16,0,9,13,6,0,15,10,0,14,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step126878 : Forces 17 181 17 [1,3,8,0,16,9,13,6,0,15,10,0,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step126879 : Forces 17 181 17 [1,3,8,0,0,9,13,6,16,15,10,0,14,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step126880 : Forces 17 181 17 [1,3,8,0,0,9,13,6,0,15,10,16,14,0,5,2] [] Required := by
  refine priced 10002 [(492,p 0x10a0e690730839664c4a05a4e29262688c41862083102),(164,p 0x2141cd2e525025271e58841842082102),(164,p 0x109ce69525281a48841842082102),(819,p 0x839c4c94a06922106)] ?_
  decide +kernel

theorem step126881 : Forces 17 181 17 [1,3,8,0,0,9,13,6,0,15,10,0,14,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step100551 : Forces 17 181 16 [1,3,8,0,0,9,13,6,0,15,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step126876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126877⟩, step126878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126879⟩, True.intro⟩, True.intro⟩, step126880⟩, True.intro⟩, step126881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100552 : Forces 17 181 16 [1,3,8,0,0,9,13,6,0,0,10,15,14,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x42839a41cc20e59b64c4a05a4e29262678c41862083102),(313,p 0x42739a5d325281a48841842082102),(312,p 0x109ce6974c94a06922106)] ?_
  decide +kernel

theorem step100553 : Forces 17 181 16 [1,3,8,0,0,9,13,6,0,0,10,0,14,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step80538 : Forces 17 181 15 [1,3,8,0,0,9,13,6,0,0,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step100547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100548⟩, step100549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100550⟩, step100551⟩, True.intro⟩, step100552⟩, True.intro⟩, step100553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80539 : Forces 17 181 15 [1,3,8,0,0,9,13,6,0,0,10,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step63963 : Forces 17 181 14 [1,3,8,0,0,9,13,6,0,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80533⟩, step80534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80535⟩, step80536⟩, True.intro⟩, step80537⟩, step80538⟩, step80539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63964 : Forces 17 181 14 [1,3,8,0,0,9,0,6,13,0,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(613,p 0x10c30a0c59b314918a41728e62678c41862083102),(153,p 0x10c2d98c5992d4914a41320e61e58841842082102),(77,p 0x10c2d98c5972d4914a41320e61a58841842082102),(77,p 0x10c2d98c5972d4914a41120e61a58841842082102),(76,p 0x8616cc62cb94a49120e61a58841842082102),(115,p 0x216cc63052941ce7162108)] ?_
  decide +kernel

end Pure17L181
