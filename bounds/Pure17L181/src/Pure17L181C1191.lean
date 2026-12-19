import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72296 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,0,12,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e62678c41862083102),(4,p 0x218506b109ab5195d728e62278c41862083102),(12,p 0x218506b0e9ab5195d524e62278c41852082902),(8,p 0x2184d6b0c98b51755320e61e58841842082102),(4,p 0x84d6b4c96b5154511ce61a2108),(2,p 0x84d6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step72297 : Forces 17 181 14 [1,6,4,13,0,9,0,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step72298 : Forces 17 181 14 [1,6,4,0,13,9,0,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x10c283586cd5a8caea92730839468c41862083102),(417,p 0x426b5a2d6b2689e39cc),(1250,p 0xe9ad68b5ac9a239ce)] ?_
  decide +kernel

theorem step92130 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step92131 : Forces 17 181 15 [1,6,4,14,0,9,13,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step92132 : Forces 17 181 15 [1,6,4,0,14,9,13,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 10004 [(167,p 0x86141ac3a6ad4657290714830841478e41862083102),(333,p 0x86141ac3a6ad4657290712830841478e41862083102),(167,p 0x86141ac366ad4657290712830841478e41862083102),(333,p 0x2135ad2e5ad45512107122106),(2500,p 0x3a6b5a2d6b264210)] ?_
  decide +kernel

theorem step116626 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step116627 : Forces 17 181 16 [1,6,4,15,0,9,13,14,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step116628 : Forces 17 181 16 [1,6,4,0,15,9,13,14,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 10004 [(690,p 0x218506b0e9ab5192d2814938a49878e41862083102),(344,p 0x2135ad16b5894a42108),(2069,p 0xe9ad68b5ac4a52)] ?_
  decide +kernel

theorem step116629 : Forces 17 181 16 [1,6,4,0,0,9,13,14,15,8,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x10c283586cd5a862d22d682268c41852082902),(834,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step116630 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,15,12,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step116631 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,0,12,15,0,3,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step116632 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step92133 : Forces 17 181 15 [1,6,4,0,0,9,13,14,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116627⟩, step116628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116629⟩, True.intro⟩, step116630⟩, True.intro⟩, step116631⟩, step116632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92134 : Forces 17 181 15 [1,6,4,0,0,9,13,0,14,8,0,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step92135 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,14,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step116633 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,0,12,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step116634 : Forces 17 181 16 [1,6,4,15,0,9,13,0,0,8,0,12,14,0,3,2] [] Required := by
  refine collision 0 4 11 13 26 ?_
  decide +kernel

theorem step116635 : Forces 17 181 16 [1,6,4,0,15,9,13,0,0,8,0,12,14,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x42839a41cc3a6ad4657290714830841478c41862083102),(370,p 0x107385ad64c84202108),(1482,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step147815 : Forces 17 181 17 [1,6,4,0,0,9,13,15,0,8,0,12,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step147816 : Forces 17 181 17 [1,6,4,16,0,9,13,15,0,8,0,12,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 26 ?_
  decide +kernel

theorem step147817 : Forces 17 181 17 [1,6,4,0,16,9,13,15,0,8,0,12,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730d9ab519292814938949868c41852082902),(1,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step147818 : Forces 17 181 17 [1,6,4,0,0,9,13,15,16,8,0,12,14,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x85073483986cd5a862d22d682268c41852082902),(385,p 0x42839a39cc3662d42d691e58a41842082102),(384,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step147819 : Forces 17 181 17 [1,6,4,0,0,9,13,15,0,8,16,12,14,0,3,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step147820 : Forces 17 181 17 [1,6,4,0,0,9,13,15,0,8,0,12,14,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step116636 : Forces 17 181 16 [1,6,4,0,0,9,13,15,0,8,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step147815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147816⟩, step147817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147818⟩, True.intro⟩, step147819⟩, True.intro⟩, True.intro⟩, step147820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147821 : Forces 17 181 17 [1,6,4,0,0,9,13,0,15,8,0,12,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step147822 : Forces 17 181 17 [1,6,4,16,0,9,13,0,15,8,0,12,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 26 ?_
  decide +kernel

theorem step147823 : Forces 17 181 17 [1,6,4,0,16,9,13,0,15,8,0,12,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x2141cd20e61b356a18b495290712830841468c41852082902),(1,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step147824 : Forces 17 181 17 [1,6,4,0,0,9,13,16,15,8,0,12,14,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x85073483986cd5a862d22d682268c41852082902),(385,p 0x42839a39cc3662d42d691e58a41842082102),(384,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step169445 : Forces 17 181 18 [1,6,4,0,0,9,13,0,15,8,16,12,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step169446 : Forces 17 181 18 [1,6,4,17,0,9,13,0,15,8,16,12,14,0,3,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step169447 : Forces 17 181 18 [1,6,4,0,17,9,13,0,15,8,16,12,14,0,3,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step169448 : Forces 17 181 18 [1,6,4,0,0,9,13,17,15,8,16,12,14,0,3,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step169449 : Forces 17 181 18 [1,6,4,0,0,9,13,0,15,8,16,12,14,17,3,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step147825 : Forces 17 181 17 [1,6,4,0,0,9,13,0,15,8,16,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step169445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169446⟩, step169447⟩, True.intro⟩, True.intro⟩, step169448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147826 : Forces 17 181 17 [1,6,4,0,0,9,13,0,15,8,0,12,14,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step116637 : Forces 17 181 16 [1,6,4,0,0,9,13,0,15,8,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step147821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147822⟩, step147823⟩, True.intro⟩, True.intro⟩, step147824⟩, True.intro⟩, True.intro⟩, step147825⟩, True.intro⟩, True.intro⟩, step147826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116638 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,15,12,14,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x42839a41cc20e58f728db25a0e29062278e41862083102)] ?_
  decide +kernel

theorem step116639 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,0,12,14,15,3,2] [] Required := by
  refine priced 10000 [(18,p 0x84e5a8db25a0e29062689041872083902),(114,p 0x84d5a8db25a0e29062678e41872083902),(18,p 0x84d5a8cb25a0e29062678e41872083902),(246,p 0x74d5a8cae520e29062268c41862083102),(13,p 0x74d5a8cae520e25062268c41852082902),(42,p 0x6cc5a8bae4a0e21061e68a41852082902),(505,p 0x6cc5a8baa4a0e21061e58a41842082102),(41,p 0x3262d455321071a58a41842082102),(44,p 0x325ad455321071a58a41842082102),(4,p 0x325ad455321071a48841842082102),(41,p 0x325ad455321071648841842082102),(91,p 0x325ad44d121071648841842082102),(5,p 0x62d64d121071648841842082102),(986,p 0x5ad64c8420294a),(135,p 0x2d6b264210)] ?_
  decide +kernel

theorem step92136 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step116633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116634⟩, step116635⟩, True.intro⟩, True.intro⟩, step116636⟩, step116637⟩, True.intro⟩, step116638⟩, True.intro⟩, True.intro⟩, step116639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92137 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step72299 : Forces 17 181 14 [1,6,4,0,0,9,13,0,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step92130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92131⟩, step92132⟩, True.intro⟩, True.intro⟩, step92133⟩, step92134⟩, True.intro⟩, step92135⟩, True.intro⟩, step92136⟩, step92137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92138 : Forces 17 181 15 [1,6,4,0,0,9,0,13,0,8,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92139 : Forces 17 181 15 [1,6,4,14,0,9,0,13,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step92140 : Forces 17 181 15 [1,6,4,0,14,9,0,13,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x86141ac366ad464b4a0a94730839468c41862083102),(834,p 0x1f35ad16b5894a439ce),(833,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step116640 : Forces 17 181 16 [1,6,4,0,0,9,14,13,0,8,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step116641 : Forces 17 181 16 [1,6,4,15,0,9,14,13,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step116642 : Forces 17 181 16 [1,6,4,0,15,9,14,13,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 10004 [(690,p 0x218506b0e9ab5192d2814938a49878e41862083102),(344,p 0x2135ad16b5894a42108),(2069,p 0xe9ad68b5ac4a52)] ?_
  decide +kernel

theorem step116643 : Forces 17 181 16 [1,6,4,0,0,9,14,13,15,8,0,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step116644 : Forces 17 181 16 [1,6,4,0,0,9,14,13,0,8,15,12,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step116645 : Forces 17 181 16 [1,6,4,0,0,9,14,13,0,8,0,12,15,0,3,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step116646 : Forces 17 181 16 [1,6,4,0,0,9,14,13,0,8,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step92141 : Forces 17 181 15 [1,6,4,0,0,9,14,13,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116641⟩, step116642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116643⟩, True.intro⟩, step116644⟩, True.intro⟩, step116645⟩, step116646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92142 : Forces 17 181 15 [1,6,4,0,0,9,0,13,14,8,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x86141ac366ad4316916b41524e62268c41852082902),(278,p 0x4309ad619316a16b49320e61e58841842082102),(278,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step116647 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,14,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step116648 : Forces 17 181 16 [1,6,4,15,0,9,0,13,0,8,14,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 26 ?_
  decide +kernel

theorem step116649 : Forces 17 181 16 [1,6,4,0,15,9,0,13,0,8,14,12,0,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x430a0d60d6ac6b5464b4a0a92730839468c41862083102),(1,p 0x2135ad12948739c2108),(4,p 0xe9ad6894a439ce)] ?_
  decide +kernel

theorem step147827 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,14,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step147828 : Forces 17 181 17 [1,6,4,16,0,9,15,13,0,8,14,12,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 26 ?_
  decide +kernel

theorem step147829 : Forces 17 181 17 [1,6,4,0,16,9,15,13,0,8,14,12,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x10c2835835ab1ad5192d2814938949868c41862083102),(715,p 0x426b5a2929122106),(1428,p 0x74d6b44a52)] ?_
  decide +kernel

theorem step147830 : Forces 17 181 17 [1,6,4,0,0,9,15,13,16,8,14,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step147831 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,14,12,16,0,3,2] [] Required := by
  refine collision 6 8 11 13 28 ?_
  decide +kernel

theorem step147832 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,14,12,0,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xe9ad61525281a48841842082102),(1,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step116650 : Forces 17 181 16 [1,6,4,0,0,9,15,13,0,8,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147828⟩, step147829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147831⟩, step147832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116651 : Forces 17 181 16 [1,6,4,0,0,9,0,13,15,8,14,12,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x10c2835835ab1ad51524e62268c41852082902),(834,p 0x10b66b584473986922106)] ?_
  decide +kernel

theorem step116652 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,14,12,15,0,3,2] [] Required := by
  refine priced 9998 [(256,p 0x42839a41cc20e590728d98941728e62678e41862083102),(257,p 0x42839a41cc20e58e728d98941728e62278e41862083102),(128,p 0x2141cd20e60e72cc96941524e62268c41862083102),(256,p 0x850734b94941120e61e58841842082102)] ?_
  decide +kernel

theorem step116653 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,14,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step92143 : Forces 17 181 15 [1,6,4,0,0,9,0,13,0,8,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116648⟩, step116649⟩, True.intro⟩, step116650⟩, True.intro⟩, step116651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116652⟩, step116653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92144 : Forces 17 181 15 [1,6,4,0,0,9,0,13,0,8,0,12,14,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x85073483986cd5a8c96941524e62268c41852082902),(185,p 0x42839a64c5a8a92941120e61a48841842082102),(185,p 0x7b9c2d6b12948739c294a),(185,p 0x39ce16b58739c294a),(556,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step92145 : Forces 17 181 15 [1,6,4,0,0,9,0,13,0,8,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step72300 : Forces 17 181 14 [1,6,4,0,0,9,0,13,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step92138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92139⟩, step92140⟩, True.intro⟩, step92141⟩, True.intro⟩, step92142⟩, True.intro⟩, step92143⟩, True.intro⟩, step92144⟩, step92145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72301 : Forces 17 181 14 [1,6,4,0,0,9,0,0,13,8,0,12,0,0,3,2] [] Required := by
  refine priced 10003 [(122,p 0x10c2835884e5a86ad265728e62678e41862083102),(732,p 0x10c283586cd5a862d25d524e62268c41852082902),(61,p 0x85b35ac325ad44d11ce61a48841842082102),(122,p 0x216cd6b0c96b5134473986922106),(61,p 0x216cd6b0c96b5113c73986922106),(365,p 0x2135ad2e5ad444f1ce6162108)] ?_
  decide +kernel

theorem step72302 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,13,12,0,0,3,2] [] Required := by
  refine priced 9999 [(294,p 0x10c2835841ab1cd51b65728e62278e41862083102),(294,p 0x10c2835841ab1ad51b65728e62278e41862083102),(588,p 0x10b66b585514473986922106),(295,p 0x426b5a5513c73986922106)] ?_
  decide +kernel

theorem step72303 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,0,12,13,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730e9ab5195d524e62268c41852082902)] ?_
  decide +kernel

theorem step72304 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,0,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step54082 : Forces 17 181 13 [1,6,4,0,0,9,0,0,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step72296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72297⟩, step72298⟩, True.intro⟩, step72299⟩, step72300⟩, step72301⟩, True.intro⟩, step72302⟩, True.intro⟩, step72303⟩, step72304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72305 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,0,0,12,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51965728e62678c41862083102),(4,p 0x2141cd4309ab5195d728e62278c41862083102),(12,p 0x2141cd42e9ab5195d524e62278c41852082902),(8,p 0x2141cd36c98b51755320e61e58841842082102),(4,p 0x41ce32c96b5154511ce61a2108),(2,p 0x41ce325ad64d11ce7162108)] ?_
  decide +kernel

theorem step72306 : Forces 17 181 14 [1,6,4,13,0,9,0,0,0,8,0,0,12,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x10a0e6a18505a8db2b9673151ca40e51872883942),(129,p 0x10a0e6a184e5a8db2b9473111ca40e51862883142),(42,p 0x10a0e6a174d5a8caea9273111ca40c51862883142),(428,p 0x10a0e6a16cd5a8caea92731118a40c51852882942),(256,p 0x42839a6d9316a2eaa241cc3c52902946),(43,p 0x84e734db262d4555448398314a),(299,p 0x10738cae5ad4551447398294a),(171,p 0xe738631844739c294a)] ?_
  decide +kernel

theorem step72307 : Forces 17 181 14 [1,6,4,0,13,9,0,0,0,8,0,0,12,0,3,2] [] Required := by
  refine priced 9996 [(253,p 0x10a0e6a17cd5a8caea94730839478e41862083102),(253,p 0x10a0e6a16cd5a8caea94730839468c41862083102),(253,p 0x10a0e6a16cd5a8caea92730839468c41862083102),(254,p 0x10738cae5ad44d13c73982108),(126,p 0x10738c96b59344739c2108),(1519,p 0x739c64b5ac9a239ce)] ?_
  decide +kernel

theorem step92146 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,0,0,12,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step92147 : Forces 17 181 15 [1,6,4,14,0,9,13,0,0,8,0,0,12,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x8507350c282d46d92d071683151ca40e51872883942),(129,p 0x8507350c272d46d92d071483111ca40e51862883142),(42,p 0x8507350ba6ad465729071283111ca40c51862883142),(428,p 0x8507350b66ad4657290712831118a40c51852882942),(256,p 0x2141cd36c98b51754841c420c3c52902946),(43,p 0x42739a6d9316a2aa908388418314a),(299,p 0x41ce32b96b51544841c294a),(171,p 0x39ce18c608420294a)] ?_
  decide +kernel

theorem step92148 : Forces 17 181 15 [1,6,4,0,14,9,13,0,0,8,0,0,12,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x8507350ba6ad4657290714830841478e41862083102),(1429,p 0x1ee7192d6b264210),(714,p 0x192d6b264210)] ?_
  decide +kernel

theorem step116654 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,0,0,12,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step116655 : Forces 17 181 16 [1,6,4,15,0,9,13,14,0,8,0,0,12,0,3,2] [] Required := by
  refine priced 3333 [(111,p 0x42839a85b356a325a5029271493111ca40e51872883942),(278,p 0x42839a6d9316a2e525025271e2948),(222,p 0x41ce32b96b50a4a4314a)] ?_
  decide +kernel

theorem step116656 : Forces 17 181 16 [1,6,4,0,15,9,13,14,0,8,0,0,12,0,3,2] [] Required := by
  refine priced 5001 [(349,p 0x2141cd42e9ab5192d2814938a49878c41862083102),(116,p 0x850734db25ad45494a048841842082102),(814,p 0x739c64b5ac4a52)] ?_
  decide +kernel

theorem step116657 : Forces 17 181 16 [1,6,4,0,0,9,13,14,15,8,0,0,12,0,3,2] [] Required := by
  refine priced 9997 [(370,p 0x10a0e6a16cd5a862d22d682268c41862083102),(1111,p 0x850734db262d42d691e58841842082102),(1112,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step147833 : Forces 17 181 17 [1,6,4,0,0,9,13,14,0,8,15,0,12,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step147834 : Forces 17 181 17 [1,6,4,16,0,9,13,14,0,8,15,0,12,0,3,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step147835 : Forces 17 181 17 [1,6,4,0,16,9,13,14,0,8,15,0,12,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x10a0e6a1358b1ac5192d2814938949868c41862083102),(555,p 0x42839a6cd62c63145ca4a058a41842082102),(1667,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step147836 : Forces 17 181 17 [1,6,4,0,0,9,13,14,16,8,15,0,12,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x42839a84d62c6b1431892268c41862083102),(1111,p 0x2141cd366316318a1e58841842082102),(1112,p 0xc630294a)] ?_
  decide +kernel

theorem step169450 : Forces 17 181 18 [1,6,4,0,0,9,13,14,0,8,15,16,12,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step169451 : Forces 17 181 18 [1,6,4,17,0,9,13,14,0,8,15,16,12,0,3,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step169452 : Forces 17 181 18 [1,6,4,0,17,9,13,14,0,8,15,16,12,0,3,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step169453 : Forces 17 181 18 [1,6,4,0,0,9,13,14,17,8,15,16,12,0,3,2] [] Required := by
  refine collision 7 9 10 12 31 ?_
  decide +kernel

theorem step169454 : Forces 17 181 18 [1,6,4,0,0,9,13,14,0,8,15,16,12,17,3,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step147837 : Forces 17 181 17 [1,6,4,0,0,9,13,14,0,8,15,16,12,0,3,2] [] Required := by
  refine splitGap ?_ step169450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169451⟩, step169452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147838 : Forces 17 181 17 [1,6,4,0,0,9,13,14,0,8,15,0,12,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xd98c59525281a48841842082102),(1,p 0x18c6094a4294a)] ?_
  decide +kernel

theorem step116658 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,15,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step147833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147834⟩, step147835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147836⟩, True.intro⟩, True.intro⟩, step147837⟩, True.intro⟩, step147838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116659 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,0,15,12,0,3,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step116660 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,0,0,12,15,3,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step92149 : Forces 17 181 15 [1,6,4,0,0,9,13,14,0,8,0,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step116654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116655⟩, step116656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116657⟩, True.intro⟩, step116658⟩, step116659⟩, True.intro⟩, step116660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92150 : Forces 17 181 15 [1,6,4,0,0,9,13,0,14,8,0,0,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step92151 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,14,0,12,0,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step116661 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,0,14,12,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step116662 : Forces 17 181 16 [1,6,4,15,0,9,13,0,0,8,0,14,12,0,3,2] [] Required := by
  refine collision 0 4 11 13 26 ?_
  decide +kernel

theorem step116663 : Forces 17 181 16 [1,6,4,0,15,9,13,0,0,8,0,14,12,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x42839a41cc3a6ad4657290714830841478c41862083102),(370,p 0x107385ad64c84202108),(1482,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step116664 : Forces 17 181 16 [1,6,4,0,0,9,13,15,0,8,0,14,12,0,3,2] [] Required := by
  refine priced 10000 [(110,p 0x42839a41cc426ad464b4a0524e29262278c41862083102),(769,p 0x42839a41cc366ad464b4a0524e25262268c41852082902),(220,p 0x850734c96b51525281a48841842082102),(439,p 0x39ce16b5894a4294a)] ?_
  decide +kernel

theorem step116665 : Forces 17 181 16 [1,6,4,0,0,9,13,0,15,8,0,14,12,0,3,2] [] Required := by
  refine priced 10000 [(110,p 0x42839a41cc426ad435692e520e29062278c41862083102),(769,p 0x42839a41cc366ad431692e520e25062268c41852082902),(220,p 0x850734c96b51321071a48841842082102),(439,p 0x39ce16b588420294a)] ?_
  decide +kernel

theorem step147839 : Forces 17 181 17 [1,6,4,0,0,9,13,0,0,8,15,14,12,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072ccb25a0e29062678c41862083102),(4,p 0x2141cd20e61072ccae5a0e29062278c41862083102),(12,p 0x2141cd20e60e72ccae520e25062278c41852082902),(8,p 0x850734baa4a0e21061e58841842082102),(4,p 0x839c55121071a2108),(2,p 0x20e7132108162108)] ?_
  decide +kernel

theorem step147840 : Forces 17 181 17 [1,6,4,16,0,9,13,0,0,8,15,14,12,0,3,2] [] Required := by
  refine collision 1 4 11 13 26 ?_
  decide +kernel

theorem step147841 : Forces 17 181 17 [1,6,4,0,16,9,13,0,0,8,15,14,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd20e61072c83946d92d0714830941478e41872083902),(1,p 0x39ce264210)] ?_
  decide +kernel

theorem step147842 : Forces 17 181 17 [1,6,4,0,0,9,13,16,0,8,15,14,12,0,3,2] [] Required := by
  refine collision 6 8 10 12 29 ?_
  decide +kernel

theorem step147843 : Forces 17 181 17 [1,6,4,0,0,9,13,0,16,8,15,14,12,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x10a0e690730839641ca325a0e29062678e41872083902),(1,p 0x2141cd2a420e21061e58841842082102)] ?_
  decide +kernel

theorem step147844 : Forces 17 181 17 [1,6,4,0,0,9,13,0,0,8,15,14,12,16,3,2] [] Required := by
  refine priced 10002 [(8,p 0xdb2620e2d062a89041872083902),(162,p 0xdb25a0e29062678e41862083102),(28,p 0xcb25a0e29062678c41862083102),(97,p 0xcae5a0e29062278c41862083102),(161,p 0xcae520e29062278c41862083102),(154,p 0xcae520e29062268c41862083102),(295,p 0xbaa4a0e21061e58841842082102),(115,p 0xaa6420e21061a48841842082102),(38,p 0x2a99083884186922106),(12,p 0x55121071a2108),(154,p 0x4c8420314a)] ?_
  decide +kernel

theorem step116666 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,15,14,12,0,3,2] [] Required := by
  refine splitGap ?_ step147839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147840⟩, step147841⟩, True.intro⟩, True.intro⟩, step147842⟩, step147843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116667 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,0,14,12,15,3,2] [] Required := by
  refine priced 9997 [(769,p 0x74d5a8cae520e25062278c41852082902),(769,p 0xc96b5154c841c6922106)] ?_
  decide +kernel

theorem step92152 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,0,14,12,0,3,2] [] Required := by
  refine splitGap ?_ step116661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116662⟩, step116663⟩, True.intro⟩, True.intro⟩, step116664⟩, step116665⟩, True.intro⟩, step116666⟩, True.intro⟩, True.intro⟩, step116667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92153 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,0,0,12,14,3,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5932108162108)] ?_
  decide +kernel

theorem step72308 : Forces 17 181 14 [1,6,4,0,0,9,13,0,0,8,0,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step92146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92147⟩, step92148⟩, True.intro⟩, True.intro⟩, step92149⟩, step92150⟩, True.intro⟩, step92151⟩, step92152⟩, True.intro⟩, step92153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72309 : Forces 17 181 14 [1,6,4,0,0,9,0,13,0,8,0,0,12,0,3,2] [] Required := by
  refine priced 9997 [(98,p 0x10a0e6a16cd5a8c96941524e62268c41862083102),(686,p 0x10a0e6a16cd5a8c96941524e62268c41852082902),(196,p 0x10a0e69b6cc5a8b94941120e61e58a41842082102),(196,p 0x10a0e69b64b5a8a92941120e61a48841842082102),(589,p 0x1ce7192d6b12948739c294a),(588,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step72310 : Forces 17 181 14 [1,6,4,0,0,9,0,0,13,8,0,0,12,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x10a0e6a16cd5a862d25d524e62268c41852082902),(477,p 0x10738cae5ad444f1ce6162108),(476,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step72311 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,13,0,12,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x10a0e69b358b18c51755120e61e58a41842082102),(1666,p 0x18c61344739c294a)] ?_
  decide +kernel

theorem step72312 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,0,13,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730e9ab5195d524e62268c41852082902)] ?_
  decide +kernel

theorem step72313 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,0,0,12,13,3,2] [] Required := by
  refine priced 10000 [(18,p 0x4309cb51b65728e62689041872083902),(114,p 0x4309ab51b65728e62678e41872083902),(18,p 0x4309ab51965728e62678e41872083902),(246,p 0x42e9ab5195d528e62268c41862083102),(13,p 0x42e9ab5195d524e62268c41852082902),(42,p 0x3ad98b5175d320e61e68a41852082902),(464,p 0x3ad98b51755320e61e58a41842082102),(41,p 0x36d98b51755320e61e58a41842082102),(41,p 0x36c98b5154d11ce61a58a41842082102),(5,p 0x36c96b5154d11ce61a58a41842082102),(39,p 0x32c96b5154d11ce61a58a41842082102),(4,p 0x32c96b5154d11ce61a48841842082102),(41,p 0x32c96b5154d11ce61648841842082102),(91,p 0xcb25ad44d120e71648841842082102),(5,p 0x3262d64d120e71648841842082102),(986,p 0xc96b59344739c294a),(135,p 0x64b5ac9a239ce)] ?_
  decide +kernel

theorem step54083 : Forces 17 181 13 [1,6,4,0,0,9,0,0,0,8,0,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step72305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72306⟩, step72307⟩, True.intro⟩, step72308⟩, step72309⟩, step72310⟩, True.intro⟩, step72311⟩, step72312⟩, True.intro⟩, step72313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54084 : Forces 17 181 13 [1,6,4,0,0,9,0,0,0,8,0,0,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad64d11ce7162108)] ?_
  decide +kernel

theorem step54085 : Forces 17 181 13 [1,6,4,0,0,0,9,0,0,8,0,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x430c309ab51964b41caa678c41862083102),(4,p 0x430c309ab5195cb41caa278c41862083102),(12,p 0x430c2e9ab5195ca41c9a278c41852082902),(8,p 0x430b6c98b51754941c89e58841842082102),(4,p 0x42db2c96b51544841c79a2108),(2,p 0x42db25ad64c84206962108)] ?_
  decide +kernel

theorem step54086 : Forces 17 181 13 [1,6,4,12,0,0,9,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x218618505a8db25a0e5d51ca40e51872883942),(129,p 0x2186184e5a8db25a0e5511ca40e51862883142),(42,p 0x2186174d5a8cae520e4d11ca40c51862883142),(428,p 0x218616cd5a8cae520e4d118a40c51852882942),(256,p 0x8616d9316a2ea9083913c52902946),(43,p 0x10badb262d4555210722314a),(299,p 0x10b6cae5ad455121071e294a),(171,p 0xeb6631821081a294a)] ?_
  decide +kernel

end Pure17L181
