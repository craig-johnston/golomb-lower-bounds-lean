import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step91578 : Forces 17 181 15 [1,6,4,0,0,12,8,0,0,9,0,13,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step91579 : Forces 17 181 15 [1,6,4,14,0,12,8,0,0,9,0,13,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step91580 : Forces 17 181 15 [1,6,4,0,14,12,8,0,0,9,0,13,0,0,3,2] [] Required := by
  refine priced 10004 [(167,p 0x86141ac3a6ad4657290714830841478e41862083102),(333,p 0x86141ac3a6ad4657290712830841478e41862083102),(167,p 0x86141ac366ad4657290712830841478e41862083102),(333,p 0x2135ad2e5ad45512107122106),(2500,p 0x3a6b5a2d6b264210)] ?_
  decide +kernel

theorem step115786 : Forces 17 181 16 [1,6,4,0,0,12,8,14,0,9,0,13,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step115787 : Forces 17 181 16 [1,6,4,15,0,12,8,14,0,9,0,13,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step115788 : Forces 17 181 16 [1,6,4,0,15,12,8,14,0,9,0,13,0,0,3,2] [] Required := by
  refine priced 10004 [(690,p 0x218506b0e9ab5192d2814938a49878e41862083102),(344,p 0x2135ad16b5894a42108),(2069,p 0xe9ad68b5ac4a52)] ?_
  decide +kernel

theorem step115789 : Forces 17 181 16 [1,6,4,0,0,12,8,14,15,9,0,13,0,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x86135ac3262d42d691e58a41842082102),(1666,p 0x1ad68b5ac294a)] ?_
  decide +kernel

theorem step146813 : Forces 17 181 17 [1,6,4,0,0,12,8,14,0,9,15,13,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step146814 : Forces 17 181 17 [1,6,4,16,0,12,8,14,0,9,15,13,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146815 : Forces 17 181 17 [1,6,4,0,16,12,8,14,0,9,15,13,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step146816 : Forces 17 181 17 [1,6,4,0,0,12,8,14,16,9,15,13,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x430a0d6106ac835435a92a89041872083902),(3,p 0x86135ac1e58841842082102),(1,p 0xd6b4294a)] ?_
  decide +kernel

theorem step168790 : Forces 17 181 18 [1,6,4,0,0,12,8,14,0,9,15,13,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168791 : Forces 17 181 18 [1,6,4,17,0,12,8,14,0,9,15,13,16,0,3,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step168792 : Forces 17 181 18 [1,6,4,0,17,12,8,14,0,9,15,13,16,0,3,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step176279 : Forces 17 181 19 [1,6,4,0,0,12,8,14,17,9,15,13,16,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step176280 : Forces 17 181 19 [1,6,4,18,0,12,8,14,17,9,15,13,16,0,3,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step177559 : Forces 17 181 20 [1,6,4,0,18,12,8,14,17,9,15,13,16,0,3,2] [19] Required := by
  refine priced 282 [(8,p 0x2141cd20e61072c78c41862083102),(12,p 0x2141cd20e60e72c78c41852082902),(8,p 0x85073458841842082102),(6,p 0x107382108)] ?_
  decide +kernel

theorem step177560 : Forces 17 181 20 [1,6,4,19,18,12,8,14,17,9,15,13,16,0,3,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step177561 : Forces 17 181 20 [1,6,4,0,18,12,8,14,17,9,15,13,16,19,3,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step176281 : Forces 17 181 19 [1,6,4,0,18,12,8,14,17,9,15,13,16,0,3,2] [] Required := by
  refine splitGap ?_ step177559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176282 : Forces 17 181 19 [1,6,4,0,0,12,8,14,17,9,15,13,16,18,3,2] [] Required := by
  refine collision 6 9 12 16 39 ?_
  decide +kernel

theorem step168793 : Forces 17 181 18 [1,6,4,0,0,12,8,14,17,9,15,13,16,0,3,2] [] Required := by
  refine splitGap ?_ step176279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176280⟩, step176281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168794 : Forces 17 181 18 [1,6,4,0,0,12,8,14,0,9,15,13,16,17,3,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step146817 : Forces 17 181 17 [1,6,4,0,0,12,8,14,0,9,15,13,16,0,3,2] [] Required := by
  refine splitGap ?_ step168790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168791⟩, step168792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146818 : Forces 17 181 17 [1,6,4,0,0,12,8,14,0,9,15,13,0,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xe9ad61525281a48841842082102),(1,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step115790 : Forces 17 181 16 [1,6,4,0,0,12,8,14,0,9,15,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step146813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146814⟩, step146815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146817⟩, step146818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146819 : Forces 17 181 17 [1,6,4,0,0,12,8,14,0,9,0,13,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step146820 : Forces 17 181 17 [1,6,4,16,0,12,8,14,0,9,0,13,15,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146821 : Forces 17 181 17 [1,6,4,0,16,12,8,14,0,9,0,13,15,0,3,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step146822 : Forces 17 181 17 [1,6,4,0,0,12,8,14,16,9,0,13,15,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x85073483986cd5a862d22d682278c41852082902),(953,p 0x2141cd3262d42d691e58841842082102),(952,p 0xb5ac294a)] ?_
  decide +kernel

theorem step168795 : Forces 17 181 18 [1,6,4,0,0,12,8,14,0,9,16,13,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168796 : Forces 17 181 18 [1,6,4,17,0,12,8,14,0,9,16,13,15,0,3,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step168797 : Forces 17 181 18 [1,6,4,0,17,12,8,14,0,9,16,13,15,0,3,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step176283 : Forces 17 181 19 [1,6,4,0,0,12,8,14,17,9,16,13,15,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step176284 : Forces 17 181 19 [1,6,4,18,0,12,8,14,17,9,16,13,15,0,3,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step176285 : Forces 17 181 19 [1,6,4,0,18,12,8,14,17,9,16,13,15,0,3,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step176286 : Forces 17 181 19 [1,6,4,0,0,12,8,14,17,9,16,13,15,18,3,2] [] Required := by
  refine collision 9 12 12 16 38 ?_
  decide +kernel

theorem step168798 : Forces 17 181 18 [1,6,4,0,0,12,8,14,17,9,16,13,15,0,3,2] [] Required := by
  refine splitGap ?_ step176283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176284⟩, step176285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168799 : Forces 17 181 18 [1,6,4,0,0,12,8,14,0,9,16,13,15,17,3,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step146823 : Forces 17 181 17 [1,6,4,0,0,12,8,14,0,9,16,13,15,0,3,2] [] Required := by
  refine splitGap ?_ step168795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168796⟩, step168797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146824 : Forces 17 181 17 [1,6,4,0,0,12,8,14,0,9,0,13,15,16,3,2] [] Required := by
  refine collision 5 8 12 15 34 ?_
  decide +kernel

theorem step115791 : Forces 17 181 16 [1,6,4,0,0,12,8,14,0,9,0,13,15,0,3,2] [] Required := by
  refine splitGap ?_ step146819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146820⟩, step146821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146822⟩, True.intro⟩, step146823⟩, True.intro⟩, True.intro⟩, step146824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115792 : Forces 17 181 16 [1,6,4,0,0,12,8,14,0,9,0,13,0,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91581 : Forces 17 181 15 [1,6,4,0,0,12,8,14,0,9,0,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step115786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115787⟩, step115788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115789⟩, True.intro⟩, step115790⟩, True.intro⟩, step115791⟩, step115792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115793 : Forces 17 181 16 [1,6,4,0,0,12,8,0,14,9,0,13,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step115794 : Forces 17 181 16 [1,6,4,15,0,12,8,0,14,9,0,13,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step115795 : Forces 17 181 16 [1,6,4,0,15,12,8,0,14,9,0,13,0,0,3,2] [] Required := by
  refine priced 9997 [(408,p 0x430a0d621356a1ab4992d0714830941478e41872083902),(204,p 0x430a0d61b356a18b497290714830841478e41862083102),(612,p 0x2135ad16b5884202108),(1429,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step115796 : Forces 17 181 16 [1,6,4,0,0,12,8,15,14,9,0,13,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step146825 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,15,13,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step146826 : Forces 17 181 17 [1,6,4,16,0,12,8,0,14,9,15,13,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146827 : Forces 17 181 17 [1,6,4,0,16,12,8,0,14,9,15,13,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step146828 : Forces 17 181 17 [1,6,4,0,0,12,8,16,14,9,15,13,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step168800 : Forces 17 181 18 [1,6,4,0,0,12,8,0,14,9,15,13,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168801 : Forces 17 181 18 [1,6,4,17,0,12,8,0,14,9,15,13,16,0,3,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step168802 : Forces 17 181 18 [1,6,4,0,17,12,8,0,14,9,15,13,16,0,3,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step168803 : Forces 17 181 18 [1,6,4,0,0,12,8,17,14,9,15,13,16,0,3,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step168804 : Forces 17 181 18 [1,6,4,0,0,12,8,0,14,9,15,13,16,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146829 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,15,13,16,0,3,2] [] Required := by
  refine splitGap ?_ step168800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168801⟩, step168802⟩, True.intro⟩, True.intro⟩, step168803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146830 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,15,13,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step115797 : Forces 17 181 16 [1,6,4,0,0,12,8,0,14,9,15,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step146825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146826⟩, step146827⟩, True.intro⟩, True.intro⟩, step146828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146829⟩, step146830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146831 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,0,13,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step146832 : Forces 17 181 17 [1,6,4,16,0,12,8,0,14,9,0,13,15,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146833 : Forces 17 181 17 [1,6,4,0,16,12,8,0,14,9,0,13,15,0,3,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step146834 : Forces 17 181 17 [1,6,4,0,0,12,8,16,14,9,0,13,15,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x85073483986cd5a862d22d682278c41852082902),(953,p 0x2141cd3262d42d691e58841842082102),(952,p 0xb5ac294a)] ?_
  decide +kernel

theorem step168805 : Forces 17 181 18 [1,6,4,0,0,12,8,0,14,9,16,13,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168806 : Forces 17 181 18 [1,6,4,17,0,12,8,0,14,9,16,13,15,0,3,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step168807 : Forces 17 181 18 [1,6,4,0,17,12,8,0,14,9,16,13,15,0,3,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step168808 : Forces 17 181 18 [1,6,4,0,0,12,8,17,14,9,16,13,15,0,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step168809 : Forces 17 181 18 [1,6,4,0,0,12,8,0,14,9,16,13,15,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146835 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,16,13,15,0,3,2] [] Required := by
  refine splitGap ?_ step168805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168806⟩, step168807⟩, True.intro⟩, True.intro⟩, step168808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146836 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,0,13,15,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step115798 : Forces 17 181 16 [1,6,4,0,0,12,8,0,14,9,0,13,15,0,3,2] [] Required := by
  refine splitGap ?_ step146831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146832⟩, step146833⟩, True.intro⟩, True.intro⟩, step146834⟩, True.intro⟩, True.intro⟩, step146835⟩, True.intro⟩, True.intro⟩, step146836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115799 : Forces 17 181 16 [1,6,4,0,0,12,8,0,14,9,0,13,0,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91582 : Forces 17 181 15 [1,6,4,0,0,12,8,0,14,9,0,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step115793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115794⟩, step115795⟩, True.intro⟩, True.intro⟩, step115796⟩, True.intro⟩, True.intro⟩, step115797⟩, True.intro⟩, step115798⟩, step115799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115800 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,14,13,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e29062678c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e29062278c41862083102),(12,p 0x86141ac1cd58d6a8cae520e25062278c41852082902),(8,p 0x2184d6b0baa4a0e21061e58841842082102),(4,p 0x426b5a55121071a2108),(2,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step115801 : Forces 17 181 16 [1,6,4,15,0,12,8,0,0,9,14,13,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d60e6ac6b5465729071283111ca40c51852882942),(769,p 0x42d9ad6154c841c314a)] ?_
  decide +kernel

theorem step115802 : Forces 17 181 16 [1,6,4,0,15,12,8,0,0,9,14,13,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step115803 : Forces 17 181 16 [1,6,4,0,0,12,8,15,0,9,14,13,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step146837 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,14,13,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step146838 : Forces 17 181 17 [1,6,4,16,0,12,8,0,15,9,14,13,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step146839 : Forces 17 181 17 [1,6,4,0,16,12,8,0,15,9,14,13,0,0,3,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step146840 : Forces 17 181 17 [1,6,4,0,0,12,8,16,15,9,14,13,0,0,3,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step168810 : Forces 17 181 18 [1,6,4,0,0,12,8,0,15,9,14,13,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168811 : Forces 17 181 18 [1,6,4,17,0,12,8,0,15,9,14,13,16,0,3,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step168812 : Forces 17 181 18 [1,6,4,0,17,12,8,0,15,9,14,13,16,0,3,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step168813 : Forces 17 181 18 [1,6,4,0,0,12,8,17,15,9,14,13,16,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168814 : Forces 17 181 18 [1,6,4,0,0,12,8,0,15,9,14,13,16,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146841 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,14,13,16,0,3,2] [] Required := by
  refine splitGap ?_ step168810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168811⟩, step168812⟩, True.intro⟩, True.intro⟩, step168813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146842 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,14,13,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step115804 : Forces 17 181 16 [1,6,4,0,0,12,8,0,15,9,14,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step146837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146838⟩, step146839⟩, True.intro⟩, True.intro⟩, step146840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146841⟩, step146842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146843 : Forces 17 181 17 [1,6,4,0,0,12,8,0,0,9,14,13,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072ccb25a0e29062678c41862083102),(4,p 0x2141cd20e61072ccae5a0e29062278c41862083102),(12,p 0x2141cd20e60e72ccae520e25062278c41852082902),(8,p 0x850734baa4a0e21061e58841842082102),(4,p 0x839c55121071a2108),(2,p 0x20e7132108162108)] ?_
  decide +kernel

theorem step146844 : Forces 17 181 17 [1,6,4,16,0,12,8,0,0,9,14,13,15,0,3,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step146845 : Forces 17 181 17 [1,6,4,0,16,12,8,0,0,9,14,13,15,0,3,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step146846 : Forces 17 181 17 [1,6,4,0,0,12,8,16,0,9,14,13,15,0,3,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step168815 : Forces 17 181 18 [1,6,4,0,0,12,8,0,16,9,14,13,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168816 : Forces 17 181 18 [1,6,4,17,0,12,8,0,16,9,14,13,15,0,3,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step168817 : Forces 17 181 18 [1,6,4,0,17,12,8,0,16,9,14,13,15,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x850734839841cb1ee5192d0714830941478e41872083902),(2,p 0x20e7112107122106)] ?_
  decide +kernel

theorem step168818 : Forces 17 181 18 [1,6,4,0,0,12,8,17,16,9,14,13,15,0,3,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step168819 : Forces 17 181 18 [1,6,4,0,0,12,8,0,16,9,14,13,15,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146847 : Forces 17 181 17 [1,6,4,0,0,12,8,0,16,9,14,13,15,0,3,2] [] Required := by
  refine splitGap ?_ step168815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168816⟩, step168817⟩, True.intro⟩, True.intro⟩, step168818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146848 : Forces 17 181 17 [1,6,4,0,0,12,8,0,0,9,14,13,15,16,3,2] [] Required := by
  refine collision 9 12 12 16 36 ?_
  decide +kernel

theorem step115805 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,14,13,15,0,3,2] [] Required := by
  refine splitGap ?_ step146843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146844⟩, step146845⟩, True.intro⟩, True.intro⟩, step146846⟩, step146847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115806 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,14,13,0,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91583 : Forces 17 181 15 [1,6,4,0,0,12,8,0,0,9,14,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step115800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115801⟩, step115802⟩, True.intro⟩, True.intro⟩, step115803⟩, step115804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115805⟩, step115806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115807 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,0,13,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step115808 : Forces 17 181 16 [1,6,4,15,0,12,8,0,0,9,0,13,14,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x42839a41cc3a6ad465729071283111ca40c51852882942),(769,p 0x10738c96b5154c841c314a)] ?_
  decide +kernel

theorem step115809 : Forces 17 181 16 [1,6,4,0,15,12,8,0,0,9,0,13,14,0,3,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step146849 : Forces 17 181 17 [1,6,4,0,0,12,8,15,0,9,0,13,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step146850 : Forces 17 181 17 [1,6,4,16,0,12,8,15,0,9,0,13,14,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146851 : Forces 17 181 17 [1,6,4,0,16,12,8,15,0,9,0,13,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730d9ab519292814938949868c41852082902),(1,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step168820 : Forces 17 181 18 [1,6,4,0,0,12,8,15,16,9,0,13,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab50c5a462d02d672678c41862083102),(4,p 0x10a0e69073109ab50c5a45ad02d672278c41862083102),(12,p 0x850734839874d5a862d22d682278c41852082902),(8,p 0x2141cd3262d42d691e58841842082102),(4,p 0x20e7192d6a1a2108),(2,p 0x839c2d6b162108)] ?_
  decide +kernel

theorem step168821 : Forces 17 181 18 [1,6,4,17,0,12,8,15,16,9,0,13,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168822 : Forces 17 181 18 [1,6,4,0,17,12,8,15,16,9,0,13,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730d9ab50c5a468c41852082902),(1,p 0xe7385ad6)] ?_
  decide +kernel

theorem step168823 : Forces 17 181 18 [1,6,4,0,0,12,8,15,16,9,17,13,14,0,3,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step168824 : Forces 17 181 18 [1,6,4,0,0,12,8,15,16,9,0,13,14,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146852 : Forces 17 181 17 [1,6,4,0,0,12,8,15,16,9,0,13,14,0,3,2] [] Required := by
  refine splitGap ?_ step168820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168821⟩, step168822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168823⟩, True.intro⟩, True.intro⟩, step168824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168825 : Forces 17 181 18 [1,6,4,0,0,12,8,15,0,9,16,13,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168826 : Forces 17 181 18 [1,6,4,17,0,12,8,15,0,9,16,13,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168827 : Forces 17 181 18 [1,6,4,0,17,12,8,15,0,9,16,13,14,0,3,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step168828 : Forces 17 181 18 [1,6,4,0,0,12,8,15,17,9,16,13,14,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168829 : Forces 17 181 18 [1,6,4,0,0,12,8,15,0,9,16,13,14,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146853 : Forces 17 181 17 [1,6,4,0,0,12,8,15,0,9,16,13,14,0,3,2] [] Required := by
  refine splitGap ?_ step168825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168826⟩, step168827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146854 : Forces 17 181 17 [1,6,4,0,0,12,8,15,0,9,0,13,14,16,3,2] [] Required := by
  refine collision 5 8 12 16 35 ?_
  decide +kernel

theorem step115810 : Forces 17 181 16 [1,6,4,0,0,12,8,15,0,9,0,13,14,0,3,2] [] Required := by
  refine splitGap ?_ step146849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146850⟩, step146851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146852⟩, True.intro⟩, step146853⟩, True.intro⟩, True.intro⟩, step146854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146855 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,0,13,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step146856 : Forces 17 181 17 [1,6,4,16,0,12,8,0,15,9,0,13,14,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146857 : Forces 17 181 17 [1,6,4,0,16,12,8,0,15,9,0,13,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x2141cd20e61b356a18b495290712830841468c41852082902),(1,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step146858 : Forces 17 181 17 [1,6,4,0,0,12,8,16,15,9,0,13,14,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step168830 : Forces 17 181 18 [1,6,4,0,0,12,8,0,15,9,16,13,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168831 : Forces 17 181 18 [1,6,4,17,0,12,8,0,15,9,16,13,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168832 : Forces 17 181 18 [1,6,4,0,17,12,8,0,15,9,16,13,14,0,3,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step168833 : Forces 17 181 18 [1,6,4,0,0,12,8,17,15,9,16,13,14,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168834 : Forces 17 181 18 [1,6,4,0,0,12,8,0,15,9,16,13,14,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146859 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,16,13,14,0,3,2] [] Required := by
  refine splitGap ?_ step168830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168831⟩, step168832⟩, True.intro⟩, True.intro⟩, step168833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146860 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,0,13,14,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step115811 : Forces 17 181 16 [1,6,4,0,0,12,8,0,15,9,0,13,14,0,3,2] [] Required := by
  refine splitGap ?_ step146855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146856⟩, step146857⟩, True.intro⟩, True.intro⟩, step146858⟩, True.intro⟩, True.intro⟩, step146859⟩, True.intro⟩, True.intro⟩, step146860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146861 : Forces 17 181 17 [1,6,4,0,0,12,8,0,0,9,15,13,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072ccb25a0e29062678c41862083102),(4,p 0x2141cd20e61072ccae5a0e29062278c41862083102),(12,p 0x2141cd20e60e72ccae520e25062278c41852082902),(8,p 0x850734baa4a0e21061e58841842082102),(4,p 0x839c55121071a2108),(2,p 0x20e7132108162108)] ?_
  decide +kernel

theorem step146862 : Forces 17 181 17 [1,6,4,16,0,12,8,0,0,9,15,13,14,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146863 : Forces 17 181 17 [1,6,4,0,16,12,8,0,0,9,15,13,14,0,3,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step146864 : Forces 17 181 17 [1,6,4,0,0,12,8,16,0,9,15,13,14,0,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step168835 : Forces 17 181 18 [1,6,4,0,0,12,8,0,16,9,15,13,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168836 : Forces 17 181 18 [1,6,4,17,0,12,8,0,16,9,15,13,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168837 : Forces 17 181 18 [1,6,4,0,17,12,8,0,16,9,15,13,14,0,3,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step168838 : Forces 17 181 18 [1,6,4,0,0,12,8,17,16,9,15,13,14,0,3,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step168839 : Forces 17 181 18 [1,6,4,0,0,12,8,0,16,9,15,13,14,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146865 : Forces 17 181 17 [1,6,4,0,0,12,8,0,16,9,15,13,14,0,3,2] [] Required := by
  refine splitGap ?_ step168835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168836⟩, step168837⟩, True.intro⟩, True.intro⟩, step168838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146866 : Forces 17 181 17 [1,6,4,0,0,12,8,0,0,9,15,13,14,16,3,2] [] Required := by
  refine priced 10000 [(18,p 0xdb25a0e29062689041872083902),(114,p 0xdb25a0e29062678e41872083902),(18,p 0xcb25a0e29062678e41872083902),(246,p 0xcae520e29062268c41862083102),(13,p 0xcae520e25062268c41852082902),(42,p 0xbae4a0e21061e68a41852082902),(505,p 0xbaa4a0e21061e58a41842082102),(85,p 0x55321071a58a41842082102),(4,p 0x55321071a48841842082102),(41,p 0x55321071648841842082102),(96,p 0x4d121071648841842082102),(986,p 0x4c8420294a),(135,p 0x264210)] ?_
  decide +kernel

theorem step115812 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,15,13,14,0,3,2] [] Required := by
  refine splitGap ?_ step146861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146862⟩, step146863⟩, True.intro⟩, True.intro⟩, step146864⟩, step146865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115813 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,0,13,14,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91584 : Forces 17 181 15 [1,6,4,0,0,12,8,0,0,9,0,13,14,0,3,2] [] Required := by
  refine splitGap ?_ step115807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115808⟩, step115809⟩, True.intro⟩, True.intro⟩, step115810⟩, step115811⟩, True.intro⟩, step115812⟩, True.intro⟩, True.intro⟩, step115813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91585 : Forces 17 181 15 [1,6,4,0,0,12,8,0,0,9,0,13,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step72032 : Forces 17 181 14 [1,6,4,0,0,12,8,0,0,9,0,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step91578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91579⟩, step91580⟩, True.intro⟩, True.intro⟩, step91581⟩, step91582⟩, True.intro⟩, step91583⟩, True.intro⟩, step91584⟩, step91585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91586 : Forces 17 181 15 [1,6,4,0,0,12,8,0,0,9,0,0,13,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step91587 : Forces 17 181 15 [1,6,4,14,0,12,8,0,0,9,0,0,13,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x8507350c272d46d92d0714831320a41051872883942),(114,p 0x8507350c26ad46d92d071483131ca40e51872883942),(18,p 0x8507350c26ad46592d071483131ca40e51872883942),(246,p 0x8507350ba6ad4657290714831118a40c51862883142),(13,p 0x8507350ba6ad4657290712831118a40c51852882942),(42,p 0x850734eb662d45d7250710830f18a40a51852882942),(464,p 0x2141cd3ad98b51754941c420c3c52902946),(41,p 0x2141cd36d98b51754941c420c3c52902946),(5,p 0x109ce69b64c5a8aa6420e3452902946),(36,p 0x20e71b64c5a8aa6420e3452902946),(5,p 0x20e71b64b5a8aa6420e3452902946),(39,p 0x20e71964b5a8aa6420e3452902946),(4,p 0x41ce32c96b5154c841c314a),(41,p 0x41ce32c96b5154c841c294a),(91,p 0x41ce32c96b51344841c294a),(5,p 0x10738c98b59344841c294a),(986,p 0x39ce325ad64c8420294a),(135,p 0x1ce7192d6b264210)] ?_
  decide +kernel

theorem step91588 : Forces 17 181 15 [1,6,4,0,14,12,8,0,0,9,0,0,13,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x8507350ba6ad4657290714830841478e41862083102),(1429,p 0x1ee7192d6b264210),(714,p 0x192d6b264210)] ?_
  decide +kernel

theorem step91589 : Forces 17 181 15 [1,6,4,0,0,12,8,14,0,9,0,0,13,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x8507350b66ad464b4a0524e25262268c41852082902),(271,p 0x8507350b66ad45ca4a0524e25262268a41852082902),(810,p 0x42839a6db316a2e525025271e58a41842082102),(271,p 0xe738c96b5894a4294a),(540,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step115814 : Forces 17 181 16 [1,6,4,0,0,12,8,0,14,9,0,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e29062678c41862083102),(4,p 0x8507350c26ad431692e5a0e29062278c41862083102),(12,p 0x8507350ba6ad431692e520e25062278c41852082902),(8,p 0x850734db262d42d692a4a0e21061e58841842082102),(4,p 0x41ce32c96b51121071a2108),(2,p 0x41ce325ad62108162108)] ?_
  decide +kernel

theorem step115815 : Forces 17 181 16 [1,6,4,15,0,12,8,0,14,9,0,0,13,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x42839a861396a1ab4992d0714831320a41051872883942),(114,p 0x42839a861356a1ab4992d071483131ca40e51872883942),(18,p 0x42839a861356a18b4992d071483131ca40e51872883942),(246,p 0x42839a85d356a18b497290714831118a40c51862883142),(13,p 0x42839a85d356a18b497290712831118a40c51852882942),(42,p 0x42839a75b316a16b497250710830f18a40a51852882942),(464,p 0x10a0e69d6cc5a85ad254941c420c3c52902946),(41,p 0x10a0e69b6cc5a85ad254941c420c3c52902946),(5,p 0x42739a6d9316a26420e3452902946),(36,p 0x839c6d9316a26420e3452902946),(5,p 0x839c6d92d6a26420e3452902946),(39,p 0x839c6592d6a26420e3452902946),(4,p 0x10738cb25ad44c841c314a),(41,p 0x10738cb25ad44c841c294a),(91,p 0x10738cb25ad444841c294a),(5,p 0x41ce3262d644841c294a),(986,p 0xe738c96b588420294a),(135,p 0x739c64b5ac4210)] ?_
  decide +kernel

theorem step115816 : Forces 17 181 16 [1,6,4,0,15,12,8,0,14,9,0,0,13,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x2141cd36c98b50b5a4a92838841858a41842082102),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step115817 : Forces 17 181 16 [1,6,4,0,0,12,8,15,14,9,0,0,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step115818 : Forces 17 181 16 [1,6,4,0,0,12,8,0,14,9,15,0,13,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x2141cd366b16318a2a4a0e21061e58a41842082102),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step146867 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,0,15,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step146868 : Forces 17 181 17 [1,6,4,16,0,12,8,0,14,9,0,15,13,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146869 : Forces 17 181 17 [1,6,4,0,16,12,8,0,14,9,0,15,13,0,3,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step146870 : Forces 17 181 17 [1,6,4,0,0,12,8,16,14,9,0,15,13,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x85073483986cd5a862d22d682278c41852082902),(953,p 0x2141cd3262d42d691e58841842082102),(952,p 0xb5ac294a)] ?_
  decide +kernel

theorem step146871 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,16,15,13,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x2141cd2a4a0e21061e58a41842082102)] ?_
  decide +kernel

theorem step146872 : Forces 17 181 17 [1,6,4,0,0,12,8,0,14,9,0,15,13,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step115819 : Forces 17 181 16 [1,6,4,0,0,12,8,0,14,9,0,15,13,0,3,2] [] Required := by
  refine splitGap ?_ step146867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146868⟩, step146869⟩, True.intro⟩, True.intro⟩, step146870⟩, True.intro⟩, True.intro⟩, step146871⟩, True.intro⟩, True.intro⟩, step146872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115820 : Forces 17 181 16 [1,6,4,0,0,12,8,0,14,9,0,0,13,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91590 : Forces 17 181 15 [1,6,4,0,0,12,8,0,14,9,0,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115815⟩, step115816⟩, True.intro⟩, True.intro⟩, step115817⟩, True.intro⟩, True.intro⟩, step115818⟩, step115819⟩, True.intro⟩, step115820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115821 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,14,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e29062678c41862083102),(4,p 0x8507350a0c58d628cae5a0e29062278c41862083102),(12,p 0x85073509cc58d628cae520e25062278c41852082902),(8,p 0x850734d98c58c628baa4a0e21061e58841842082102),(4,p 0x41ce32631655121071a2108),(2,p 0x41ce18c6132108162108)] ?_
  decide +kernel

theorem step115822 : Forces 17 181 16 [1,6,4,15,0,12,8,0,0,9,14,0,13,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x42839a85062c73146d92d0714831320a41051872883942),(114,p 0x42839a85062c6b146d92d071483131ca40e51872883942),(18,p 0x42839a85062c6b146592d071483131ca40e51872883942),(246,p 0x42839a84e62c6b14657290714831118a40c51862883142),(13,p 0x42839a84e62c6b14657290712831118a40c51852882942),(42,p 0x42839a74d62c63145d7250710830f18a40a51852882942),(464,p 0x10a0e69d358b18c51754941c420c3c52902946),(41,p 0x10a0e69b358b18c51754941c420c3c52902946),(5,p 0x84e734d98c58c628aa6420e3452902946),(36,p 0x10738d98c58c628aa6420e3452902946),(5,p 0x839c6cc62caa6420e3452902946),(39,p 0x839c64c62caa6420e3452902946),(4,p 0x10738c98c5954c841c314a),(41,p 0x10738c98c5954c841c294a),(96,p 0x10738c98c59344841c294a),(986,p 0xe73863184c8420294a),(135,p 0x739c318c264210)] ?_
  decide +kernel

theorem step115823 : Forces 17 181 16 [1,6,4,0,15,12,8,0,0,9,14,0,13,0,3,2] [] Required := by
  refine priced 10001 [(337,p 0x42839a85062c73146d72d0714830941478e41872083902),(674,p 0x2141cd366b16318a2ea92838841858a41842082102),(113,p 0x2141cd366316318a2a990838841858841842082102),(898,p 0x739c318c264210),(225,p 0xc6304210)] ?_
  decide +kernel

theorem step115824 : Forces 17 181 16 [1,6,4,0,0,12,8,15,0,9,14,0,13,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step115825 : Forces 17 181 16 [1,6,4,0,0,12,8,0,15,9,14,0,13,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x2141cd366b16318a2a4a0e21061e58a41842082102),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step146873 : Forces 17 181 17 [1,6,4,0,0,12,8,0,0,9,14,15,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072ccb25a0e29062678c41862083102),(4,p 0x2141cd20e61072ccae5a0e29062278c41862083102),(12,p 0x2141cd20e60e72ccae520e25062278c41852082902),(8,p 0x850734baa4a0e21061e58841842082102),(4,p 0x839c55121071a2108),(2,p 0x20e7132108162108)] ?_
  decide +kernel

theorem step146874 : Forces 17 181 17 [1,6,4,16,0,12,8,0,0,9,14,15,13,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step146875 : Forces 17 181 17 [1,6,4,0,16,12,8,0,0,9,14,15,13,0,3,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step146876 : Forces 17 181 17 [1,6,4,0,0,12,8,16,0,9,14,15,13,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x2141cd2e525025271e58a41842082102)] ?_
  decide +kernel

theorem step146877 : Forces 17 181 17 [1,6,4,0,0,12,8,0,16,9,14,15,13,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x2141cd2a4a0e21061e58a41842082102)] ?_
  decide +kernel

theorem step146878 : Forces 17 181 17 [1,6,4,0,0,12,8,0,0,9,14,15,13,16,3,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step115826 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,14,15,13,0,3,2] [] Required := by
  refine splitGap ?_ step146873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146874⟩, step146875⟩, True.intro⟩, True.intro⟩, step146876⟩, step146877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115827 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,14,0,13,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91591 : Forces 17 181 15 [1,6,4,0,0,12,8,0,0,9,14,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115822⟩, step115823⟩, True.intro⟩, True.intro⟩, step115824⟩, step115825⟩, True.intro⟩, True.intro⟩, step115826⟩, True.intro⟩, step115827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115828 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,0,14,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step115829 : Forces 17 181 16 [1,6,4,15,0,12,8,0,0,9,0,14,13,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x42839a41cc3a6ad465729071283111ca40c51852882942),(769,p 0x10738c96b5154c841c314a)] ?_
  decide +kernel

theorem step115830 : Forces 17 181 16 [1,6,4,0,15,12,8,0,0,9,0,14,13,0,3,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step146879 : Forces 17 181 17 [1,6,4,0,0,12,8,15,0,9,0,14,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step146880 : Forces 17 181 17 [1,6,4,16,0,12,8,15,0,9,0,14,13,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146881 : Forces 17 181 17 [1,6,4,0,16,12,8,15,0,9,0,14,13,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730d9ab519292814938949868c41852082902),(1,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step146882 : Forces 17 181 17 [1,6,4,0,0,12,8,15,16,9,0,14,13,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x85073483986cd5a862d22d682268c41852082902),(666,p 0x2141cd3262d42d691e58841842082102),(667,p 0xb5ac294a)] ?_
  decide +kernel

theorem step168840 : Forces 17 181 18 [1,6,4,0,0,12,8,15,0,9,16,14,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168841 : Forces 17 181 18 [1,6,4,17,0,12,8,15,0,9,16,14,13,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168842 : Forces 17 181 18 [1,6,4,0,17,12,8,15,0,9,16,14,13,0,3,2] [] Required := by
  refine collision 4 8 9 13 52 ?_
  decide +kernel

theorem step168843 : Forces 17 181 18 [1,6,4,0,0,12,8,15,17,9,16,14,13,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168844 : Forces 17 181 18 [1,6,4,0,0,12,8,15,0,9,16,14,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146883 : Forces 17 181 17 [1,6,4,0,0,12,8,15,0,9,16,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step168840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168841⟩, step168842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146884 : Forces 17 181 17 [1,6,4,0,0,12,8,15,0,9,0,14,13,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step115831 : Forces 17 181 16 [1,6,4,0,0,12,8,15,0,9,0,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step146879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146880⟩, step146881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146882⟩, True.intro⟩, step146883⟩, True.intro⟩, True.intro⟩, step146884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146885 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,0,14,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step146886 : Forces 17 181 17 [1,6,4,16,0,12,8,0,15,9,0,14,13,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146887 : Forces 17 181 17 [1,6,4,0,16,12,8,0,15,9,0,14,13,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x2141cd20e61b356a18b495290712830841468c41852082902),(1,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step146888 : Forces 17 181 17 [1,6,4,0,0,12,8,16,15,9,0,14,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step168845 : Forces 17 181 18 [1,6,4,0,0,12,8,0,15,9,16,14,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168846 : Forces 17 181 18 [1,6,4,17,0,12,8,0,15,9,16,14,13,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step176287 : Forces 17 181 19 [1,6,4,0,17,12,8,0,15,9,16,14,13,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e5992d0714830941478c41862083102),(4,p 0x42839a41cc20e5972d0714830841478c41862083102),(12,p 0x42839a41cc1ce597290712830841478c41852082902),(8,p 0x850734a92838841858841842082102),(4,p 0x839c44841c2108),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step176288 : Forces 17 181 19 [1,6,4,18,17,12,8,0,15,9,16,14,13,0,3,2] [] Required := by
  refine collision 2 5 9 12 39 ?_
  decide +kernel

theorem step177562 : Forces 17 181 20 [1,6,4,0,17,12,8,18,15,9,16,14,13,0,3,2] [19] Required := by
  refine priced 282 [(8,p 0x2141cd20e61072c78c41862083102),(12,p 0x2141cd20e60e72c78c41852082902),(8,p 0x85073458841842082102),(6,p 0x107382108)] ?_
  decide +kernel

theorem step177563 : Forces 17 181 20 [1,6,4,19,17,12,8,18,15,9,16,14,13,0,3,2] [] Required := by
  refine collision 0 4 10 12 30 ?_
  decide +kernel

theorem step177564 : Forces 17 181 20 [1,6,4,0,17,12,8,18,15,9,16,14,13,19,3,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step176289 : Forces 17 181 19 [1,6,4,0,17,12,8,18,15,9,16,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step177562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176290 : Forces 17 181 19 [1,6,4,0,17,12,8,0,15,9,16,14,13,18,3,2] [] Required := by
  refine priced 6 [(1,p 0xa92838841858a41842082102)] ?_
  decide +kernel

theorem step168847 : Forces 17 181 18 [1,6,4,0,17,12,8,0,15,9,16,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step176287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168848 : Forces 17 181 18 [1,6,4,0,0,12,8,17,15,9,16,14,13,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168849 : Forces 17 181 18 [1,6,4,0,0,12,8,0,15,9,16,14,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146889 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,16,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step168845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168846⟩, step168847⟩, True.intro⟩, True.intro⟩, step168848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146890 : Forces 17 181 17 [1,6,4,0,0,12,8,0,15,9,0,14,13,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step115832 : Forces 17 181 16 [1,6,4,0,0,12,8,0,15,9,0,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step146885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146886⟩, step146887⟩, True.intro⟩, True.intro⟩, step146888⟩, True.intro⟩, True.intro⟩, step146889⟩, True.intro⟩, True.intro⟩, step146890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146891 : Forces 17 181 17 [1,6,4,0,0,12,8,0,0,9,15,14,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072ccb25a0e29062678c41862083102),(4,p 0x2141cd20e61072ccae5a0e29062278c41862083102),(12,p 0x2141cd20e60e72ccae520e25062278c41852082902),(8,p 0x850734baa4a0e21061e58841842082102),(4,p 0x839c55121071a2108),(2,p 0x20e7132108162108)] ?_
  decide +kernel

theorem step146892 : Forces 17 181 17 [1,6,4,16,0,12,8,0,0,9,15,14,13,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step168850 : Forces 17 181 18 [1,6,4,0,16,12,8,0,0,9,15,14,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073083966592d0714830941478c41862083102),(4,p 0x10a0e69073083966572d0714830841478c41862083102),(12,p 0x10a0e6907307396657290712830841478c41852082902),(8,p 0x2141cd2ea92838841858841842082102),(4,p 0x20e71544841c2108),(2,p 0x839c4c84202108)] ?_
  decide +kernel

theorem step168851 : Forces 17 181 18 [1,6,4,17,16,12,8,0,0,9,15,14,13,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step176291 : Forces 17 181 19 [1,6,4,0,16,12,8,17,0,9,15,14,13,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step176292 : Forces 17 181 19 [1,6,4,18,16,12,8,17,0,9,15,14,13,0,3,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step176293 : Forces 17 181 19 [1,6,4,0,16,12,8,17,18,9,15,14,13,0,3,2] [] Required := by
  refine collision 8 10 11 13 27 ?_
  decide +kernel

theorem step176294 : Forces 17 181 19 [1,6,4,0,16,12,8,17,0,9,15,14,13,18,3,2] [] Required := by
  refine collision 4 7 12 16 36 ?_
  decide +kernel

theorem step168852 : Forces 17 181 18 [1,6,4,0,16,12,8,17,0,9,15,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step176291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168853 : Forces 17 181 18 [1,6,4,0,16,12,8,0,17,9,15,14,13,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x850734839841cb20e5192d0714830941478e41872083902),(1,p 0xe7384210)] ?_
  decide +kernel

theorem step168854 : Forces 17 181 18 [1,6,4,0,16,12,8,0,0,9,15,14,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146893 : Forces 17 181 17 [1,6,4,0,16,12,8,0,0,9,15,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step168850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168852⟩, step168853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146894 : Forces 17 181 17 [1,6,4,0,0,12,8,16,0,9,15,14,13,0,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step168855 : Forces 17 181 18 [1,6,4,0,0,12,8,0,16,9,15,14,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168856 : Forces 17 181 18 [1,6,4,17,0,12,8,0,16,9,15,14,13,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168857 : Forces 17 181 18 [1,6,4,0,17,12,8,0,16,9,15,14,13,0,3,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step168858 : Forces 17 181 18 [1,6,4,0,0,12,8,17,16,9,15,14,13,0,3,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step168859 : Forces 17 181 18 [1,6,4,0,0,12,8,0,16,9,15,14,13,17,3,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step146895 : Forces 17 181 17 [1,6,4,0,0,12,8,0,16,9,15,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step168855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168856⟩, step168857⟩, True.intro⟩, True.intro⟩, step168858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146896 : Forces 17 181 17 [1,6,4,0,0,12,8,0,0,9,15,14,13,16,3,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step115833 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,15,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step146891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146892⟩, step146893⟩, True.intro⟩, True.intro⟩, step146894⟩, step146895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115834 : Forces 17 181 16 [1,6,4,0,0,12,8,0,0,9,0,14,13,15,3,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step91592 : Forces 17 181 15 [1,6,4,0,0,12,8,0,0,9,0,14,13,0,3,2] [] Required := by
  refine splitGap ?_ step115828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115829⟩, step115830⟩, True.intro⟩, True.intro⟩, step115831⟩, step115832⟩, True.intro⟩, step115833⟩, True.intro⟩, True.intro⟩, step115834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91593 : Forces 17 181 15 [1,6,4,0,0,12,8,0,0,9,0,0,13,14,3,2] [] Required := by
  refine priced 10000 [(18,p 0x2184e5a8db25a0e29062689041872083902),(114,p 0x2184d5a8db25a0e29062678e41872083902),(18,p 0x2184d5a8cb25a0e29062678e41872083902),(246,p 0x2174d5a8cae520e29062268c41862083102),(13,p 0x2174d5a8cae520e25062268c41852082902),(42,p 0x1d6cc5a8bae4a0e21061e68a41852082902),(464,p 0x1d6cc5a8baa4a0e21061e58a41842082102),(41,p 0x1b6cc5a8baa4a0e21061e58a41842082102),(41,p 0xdb262d455321071a58a41842082102),(5,p 0xdb25ad455321071a58a41842082102),(39,p 0xcb25ad455321071a58a41842082102),(4,p 0xcb25ad455321071a48841842082102),(41,p 0xcb25ad455321071648841842082102),(91,p 0xcb25ad44d121071648841842082102),(5,p 0x3262d64d121071648841842082102),(986,p 0x325ad64c8420294a),(135,p 0x192d6b264210)] ?_
  decide +kernel

theorem step72033 : Forces 17 181 14 [1,6,4,0,0,12,8,0,0,9,0,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step91586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91587⟩, step91588⟩, True.intro⟩, True.intro⟩, step91589⟩, step91590⟩, True.intro⟩, step91591⟩, step91592⟩, True.intro⟩, step91593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72034 : Forces 17 181 14 [1,6,4,0,0,12,8,0,0,9,0,0,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5932108162108)] ?_
  decide +kernel

end Pure17L181
