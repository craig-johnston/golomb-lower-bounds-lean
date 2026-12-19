import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81857 : Forces 17 181 15 [1,3,8,0,0,9,0,10,0,6,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step81858 : Forces 17 181 15 [1,3,8,14,0,9,0,10,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step81859 : Forces 17 181 15 [1,3,8,0,14,9,0,10,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x86141ac3a6ad464b4a0a94730839468c41862083102),(834,p 0x1d35ad16b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step102186 : Forces 17 181 16 [1,3,8,0,0,9,14,10,0,6,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102187 : Forces 17 181 16 [1,3,8,15,0,9,14,10,0,6,0,13,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step102188 : Forces 17 181 16 [1,3,8,0,15,9,14,10,0,6,0,13,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step102189 : Forces 17 181 16 [1,3,8,0,0,9,14,10,15,6,0,13,0,0,5,2] [] Required := by
  refine priced 10001 [(71,p 0x218506b0d9ab50c5a462d02d672678c41862083102),(213,p 0x10c283586cd5a862d231682268c41852082902),(638,p 0x10c283586cd5a862d22d682268a41852082902),(213,p 0x42d9ad6192d6a1a48841842082102),(354,p 0x109ad6972d6a1a2108)] ?_
  decide +kernel

theorem step129045 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,15,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step129046 : Forces 17 181 17 [1,3,8,16,0,9,14,10,0,6,15,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step155855 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,15,13,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step155856 : Forces 17 181 18 [1,3,8,17,16,9,14,10,0,6,15,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step155857 : Forces 17 181 18 [1,3,8,0,16,9,14,10,17,6,15,13,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step155858 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,15,13,17,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x10a0e690730839641ca3662502d2716930a49488e41872083902)] ?_
  decide +kernel

theorem step155859 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,15,13,0,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129047 : Forces 17 181 17 [1,3,8,0,16,9,14,10,0,6,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step155855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155858⟩, step155859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129048 : Forces 17 181 17 [1,3,8,0,0,9,14,10,16,6,15,13,0,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x86141ac20d5906a86b5235a82a88e41872083902),(5,p 0x85d35ac1a48841842082102),(2,p 0x2135ad1a2108),(2,p 0x74d6b4294a)] ?_
  decide +kernel

theorem step155860 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,15,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155861 : Forces 17 181 18 [1,3,8,17,0,9,14,10,0,6,15,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step155862 : Forces 17 181 18 [1,3,8,0,17,9,14,10,0,6,15,13,16,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step155863 : Forces 17 181 18 [1,3,8,0,0,9,14,10,17,6,15,13,16,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step155864 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,15,13,16,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129049 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,15,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step155860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155861⟩, step155862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129050 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,15,13,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102190 : Forces 17 181 16 [1,3,8,0,0,9,14,10,0,6,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step129045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129046⟩, step129047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129049⟩, step129050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129051 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,0,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129052 : Forces 17 181 17 [1,3,8,16,0,9,14,10,0,6,0,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step129053 : Forces 17 181 17 [1,3,8,0,16,9,14,10,0,6,0,13,15,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(2,p 0x10a0e690730d9ab5192d2814938a49868c41852082902),(6,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129054 : Forces 17 181 17 [1,3,8,0,0,9,14,10,16,6,0,13,15,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step155865 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,16,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155866 : Forces 17 181 18 [1,3,8,17,0,9,14,10,0,6,16,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step155867 : Forces 17 181 18 [1,3,8,0,17,9,14,10,0,6,16,13,15,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step155868 : Forces 17 181 18 [1,3,8,0,0,9,14,10,17,6,16,13,15,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step155869 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,16,13,15,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129055 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,16,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step155865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155866⟩, step155867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129056 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,0,13,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102191 : Forces 17 181 16 [1,3,8,0,0,9,14,10,0,6,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step129051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129052⟩, step129053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129054⟩, True.intro⟩, step129055⟩, True.intro⟩, True.intro⟩, step129056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129057 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,0,13,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step129058 : Forces 17 181 17 [1,3,8,16,0,9,14,10,0,6,0,13,0,15,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step155870 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,0,13,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step155871 : Forces 17 181 18 [1,3,8,17,16,9,14,10,0,6,0,13,0,15,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step155872 : Forces 17 181 18 [1,3,8,0,16,9,14,10,17,6,0,13,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step155873 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,17,13,0,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step155874 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,0,13,17,15,5,2] [] Required := by
  refine collision 4 7 12 16 39 ?_
  decide +kernel

theorem step129059 : Forces 17 181 17 [1,3,8,0,16,9,14,10,0,6,0,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step155870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155872⟩, True.intro⟩, step155873⟩, True.intro⟩, step155874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129060 : Forces 17 181 17 [1,3,8,0,0,9,14,10,16,6,0,13,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step129061 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,16,13,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step155875 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,0,13,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e29262678c41862083102),(4,p 0x426ad464b4a05a4e29262278c41862083102),(12,p 0x3a6ad464b4a0524e25262278c41852082902),(8,p 0x19316a2e525025271e58841842082102),(4,p 0x325ad429291a2108),(2,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step155876 : Forces 17 181 18 [1,3,8,17,0,9,14,10,0,6,0,13,16,15,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step172106 : Forces 17 181 19 [1,3,8,0,17,9,14,10,0,6,0,13,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x21356a3262502d2714930949478c41862083102),(4,p 0x109ab5192d2816938a49878c41862083102),(12,p 0xe9ab5192d2814938949878c41852082902),(8,p 0x64c5a8b94940949c58841842082102),(4,p 0xc96b50a4a42108),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step172107 : Forces 17 181 19 [1,3,8,18,17,9,14,10,0,6,0,13,16,15,5,2] [] Required := by
  refine collision 3 6 11 14 44 ?_
  decide +kernel

theorem step172108 : Forces 17 181 19 [1,3,8,0,17,9,14,10,18,6,0,13,16,15,5,2] [] Required := by
  refine collision 5 9 11 16 51 ?_
  decide +kernel

theorem step172109 : Forces 17 181 19 [1,3,8,0,17,9,14,10,0,6,18,13,16,15,5,2] [] Required := by
  refine collision 10 12 12 14 31 ?_
  decide +kernel

theorem step155877 : Forces 17 181 18 [1,3,8,0,17,9,14,10,0,6,0,13,16,15,5,2] [] Required := by
  refine splitGap ?_ step172106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172108⟩, True.intro⟩, step172109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155878 : Forces 17 181 18 [1,3,8,0,0,9,14,10,17,6,0,13,16,15,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step155879 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,17,13,16,15,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step129062 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,0,13,16,15,5,2] [] Required := by
  refine splitGap ?_ step155875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155876⟩, step155877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155878⟩, True.intro⟩, step155879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102192 : Forces 17 181 16 [1,3,8,0,0,9,14,10,0,6,0,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step129057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129058⟩, step129059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129060⟩, True.intro⟩, step129061⟩, True.intro⟩, step129062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81860 : Forces 17 181 15 [1,3,8,0,0,9,14,10,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102187⟩, step102188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102189⟩, True.intro⟩, step102190⟩, True.intro⟩, step102191⟩, step102192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81861 : Forces 17 181 15 [1,3,8,0,0,9,0,10,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 9999 [(478,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(294,p 0x86141ac366ad4316916b41528e62268a41852082902),(257,p 0x4309ad619316a16b49320e61e58841842082102),(37,p 0x4309ad619316a16b4911ce61a58841842082102),(147,p 0x84d6b4c96b5111ce61a2108),(184,p 0x1f35ad16b58739c294a)] ?_
  decide +kernel

theorem step102193 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,14,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step102194 : Forces 17 181 16 [1,3,8,15,0,9,0,10,0,6,14,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step129063 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,14,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x430a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x10c26b585ca4a0990730739458841842082102),(4,p 0x84d6b452524473982108),(2,p 0x2135ad12948739c2108)] ?_
  decide +kernel

theorem step129064 : Forces 17 181 17 [1,3,8,16,15,9,0,10,0,6,14,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step155880 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,14,13,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step155881 : Forces 17 181 18 [1,3,8,17,15,9,16,10,0,6,14,13,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step155882 : Forces 17 181 18 [1,3,8,0,15,9,16,10,17,6,14,13,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step155883 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,14,13,17,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step155884 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,14,13,0,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step129065 : Forces 17 181 17 [1,3,8,0,15,9,16,10,0,6,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step155880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155883⟩, step155884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129066 : Forces 17 181 17 [1,3,8,0,15,9,0,10,16,6,14,13,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x86141ac1cd58d6a8b94730839468c41862083102),(834,p 0x74d6b439ce)] ?_
  decide +kernel

theorem step129067 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,14,13,16,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x2141cd20e61072c73946cc4a0b94730839478c41862083102),(263,p 0x10a0e690730739664b4a0a92730839468c41862083102),(527,p 0xe73839ce)] ?_
  decide +kernel

theorem step155885 : Forces 17 181 18 [1,3,8,0,15,9,0,10,0,6,14,13,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step155886 : Forces 17 181 18 [1,3,8,17,15,9,0,10,0,6,14,13,0,16,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939439c8),(4,p 0x10a0d6106ac6b5464b4a0b94730839439c8),(12,p 0x10a0d60e6ac6b5464b4a0a92730839439c8),(8,p 0x2135ac2e52504c839839ca),(4,p 0x6b5a29292239cc),(2,p 0x1ad6894a439ce)] ?_
  decide +kernel

theorem step155887 : Forces 17 181 18 [1,3,8,0,15,9,17,10,0,6,14,13,0,16,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step155888 : Forces 17 181 18 [1,3,8,0,15,9,0,10,17,6,14,13,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step155889 : Forces 17 181 18 [1,3,8,0,15,9,0,10,0,6,14,13,17,16,5,2] [] Required := by
  refine collision 9 12 12 14 33 ?_
  decide +kernel

theorem step129068 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,14,13,0,16,5,2] [] Required := by
  refine splitGap ?_ step155885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155886⟩, True.intro⟩, True.intro⟩, step155887⟩, True.intro⟩, step155888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102195 : Forces 17 181 16 [1,3,8,0,15,9,0,10,0,6,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step129063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129064⟩, True.intro⟩, True.intro⟩, step129065⟩, True.intro⟩, step129066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129067⟩, step129068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129069 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,14,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step129070 : Forces 17 181 17 [1,3,8,16,0,9,15,10,0,6,14,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step129071 : Forces 17 181 17 [1,3,8,0,16,9,15,10,0,6,14,13,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step129072 : Forces 17 181 17 [1,3,8,0,0,9,15,10,16,6,14,13,0,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x86141ac20d5906a86b5235a82a88e41872083902),(5,p 0x85d35ac1a48841842082102),(2,p 0x2135ad1a2108),(2,p 0x74d6b4294a)] ?_
  decide +kernel

theorem step155890 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,14,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155891 : Forces 17 181 18 [1,3,8,17,0,9,15,10,0,6,14,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step172110 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,14,13,16,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172111 : Forces 17 181 19 [1,3,8,18,17,9,15,10,0,6,14,13,16,0,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step172112 : Forces 17 181 19 [1,3,8,0,17,9,15,10,18,6,14,13,16,0,5,2] [] Required := by
  refine collision 6 9 10 13 43 ?_
  decide +kernel

theorem step172113 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,14,13,16,18,5,2] [] Required := by
  refine collision 6 8 13 16 25 ?_
  decide +kernel

theorem step155892 : Forces 17 181 18 [1,3,8,0,17,9,15,10,0,6,14,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step172110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155893 : Forces 17 181 18 [1,3,8,0,0,9,15,10,17,6,14,13,16,0,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step155894 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,14,13,16,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129073 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,14,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step155890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155891⟩, step155892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155895 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,14,13,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x2135ac2e525025271e58841842082102),(4,p 0x6b5a29291a2108),(2,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step155896 : Forces 17 181 18 [1,3,8,17,0,9,15,10,0,6,14,13,0,16,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step172114 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,14,13,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172115 : Forces 17 181 19 [1,3,8,18,17,9,15,10,0,6,14,13,0,16,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step172116 : Forces 17 181 19 [1,3,8,0,17,9,15,10,18,6,14,13,0,16,5,2] [] Required := by
  refine collision 4 8 8 12 51 ?_
  decide +kernel

theorem step172117 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,14,13,18,16,5,2] [] Required := by
  refine collision 4 7 12 16 41 ?_
  decide +kernel

theorem step155897 : Forces 17 181 18 [1,3,8,0,17,9,15,10,0,6,14,13,0,16,5,2] [] Required := by
  refine splitGap ?_ step172114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155898 : Forces 17 181 18 [1,3,8,0,0,9,15,10,17,6,14,13,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step155899 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,14,13,17,16,5,2] [] Required := by
  refine collision 9 12 12 14 33 ?_
  decide +kernel

theorem step129074 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,14,13,0,16,5,2] [] Required := by
  refine splitGap ?_ step155895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155896⟩, step155897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102196 : Forces 17 181 16 [1,3,8,0,0,9,15,10,0,6,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step129069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129070⟩, step129071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129073⟩, step129074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102197 : Forces 17 181 16 [1,3,8,0,0,9,0,10,15,6,14,13,0,0,5,2] [] Required := by
  refine priced 10001 [(298,p 0x218506b0835639aa1ad49728e62278c41862083102),(416,p 0x10c2835839ab1ad51728e62268c41862083102),(179,p 0x42e9ad61120e61a48841842082102),(357,p 0x109ad6911ce61a2108),(60,p 0x426b5a1ce7162108)] ?_
  decide +kernel

theorem step129075 : Forces 17 181 17 [1,3,8,0,0,9,0,10,0,6,14,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step129076 : Forces 17 181 17 [1,3,8,16,0,9,0,10,0,6,14,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step129077 : Forces 17 181 17 [1,3,8,0,16,9,0,10,0,6,14,13,15,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x2141cd20e61072c73946cc4a0b94730839478c41862083102),(263,p 0x10a0e690730739664b4a0a92730839468c41862083102),(527,p 0xe73839ce)] ?_
  decide +kernel

theorem step155900 : Forces 17 181 18 [1,3,8,0,0,9,16,10,0,6,14,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155901 : Forces 17 181 18 [1,3,8,17,0,9,16,10,0,6,14,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step155902 : Forces 17 181 18 [1,3,8,0,17,9,16,10,0,6,14,13,15,0,5,2] [] Required := by
  refine collision 4 7 10 13 42 ?_
  decide +kernel

theorem step155903 : Forces 17 181 18 [1,3,8,0,0,9,16,10,17,6,14,13,15,0,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step172118 : Forces 17 181 19 [1,3,8,0,0,9,16,10,0,6,14,13,15,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e29262678c41862083102),(4,p 0x64b4a05a4e29262278c41862083102),(12,p 0x64b4a0524e25262278c41852082902),(8,p 0x2e525025271e58841842082102),(4,p 0x29291a2108),(2,p 0x2529162108)] ?_
  decide +kernel

theorem step172119 : Forces 17 181 19 [1,3,8,18,0,9,16,10,0,6,14,13,15,17,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step172120 : Forces 17 181 19 [1,3,8,0,18,9,16,10,0,6,14,13,15,17,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step172121 : Forces 17 181 19 [1,3,8,0,0,9,16,10,18,6,14,13,15,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step155904 : Forces 17 181 18 [1,3,8,0,0,9,16,10,0,6,14,13,15,17,5,2] [] Required := by
  refine splitGap ?_ step172118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172119⟩, step172120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129078 : Forces 17 181 17 [1,3,8,0,0,9,16,10,0,6,14,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step155900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155901⟩, step155902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129079 : Forces 17 181 17 [1,3,8,0,0,9,0,10,16,6,14,13,15,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a41cc20e59728e62278c41862083102),(222,p 0x10a0e69320e61e58841842082102),(222,p 0x20e7111ce61a2108)] ?_
  decide +kernel

theorem step129080 : Forces 17 181 17 [1,3,8,0,0,9,0,10,0,6,14,13,15,16,5,2] [] Required := by
  refine priced 10004 [(667,p 0xc98941728e62278c41862083102),(333,p 0xa94941120e61a48841842082102),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step102198 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,14,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step129075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129076⟩, step129077⟩, True.intro⟩, step129078⟩, True.intro⟩, step129079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102199 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,14,13,0,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step81862 : Forces 17 181 15 [1,3,8,0,0,9,0,10,0,6,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102194⟩, step102195⟩, True.intro⟩, step102196⟩, True.intro⟩, step102197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102198⟩, step102199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102200 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,0,13,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step102201 : Forces 17 181 16 [1,3,8,15,0,9,0,10,0,6,0,13,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step102202 : Forces 17 181 16 [1,3,8,0,15,9,0,10,0,6,0,13,14,0,5,2] [] Required := by
  refine priced 9999 [(65,p 0x42839a41cc4272d46cc4a0b94730939478c41862083102),(327,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(196,p 0x42839a41cc366ad464b4a0a94730839468c41852082902),(327,p 0x42839a41cc366ad464b4a0a92730839468c41852082902),(980,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step129081 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,0,13,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129082 : Forces 17 181 17 [1,3,8,16,0,9,15,10,0,6,0,13,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step129083 : Forces 17 181 17 [1,3,8,0,16,9,15,10,0,6,0,13,14,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step129084 : Forces 17 181 17 [1,3,8,0,0,9,15,10,16,6,0,13,14,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step155905 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,16,13,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155906 : Forces 17 181 18 [1,3,8,17,0,9,15,10,0,6,16,13,14,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step172122 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,16,13,14,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172123 : Forces 17 181 19 [1,3,8,18,17,9,15,10,0,6,16,13,14,0,5,2] [] Required := by
  refine collision 2 5 10 13 43 ?_
  decide +kernel

theorem step172124 : Forces 17 181 19 [1,3,8,0,17,9,15,10,18,6,16,13,14,0,5,2] [] Required := by
  refine collision 6 9 10 13 43 ?_
  decide +kernel

theorem step172125 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,16,13,14,18,5,2] [] Required := by
  refine collision 6 8 13 16 25 ?_
  decide +kernel

theorem step155907 : Forces 17 181 18 [1,3,8,0,17,9,15,10,0,6,16,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step172122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155908 : Forces 17 181 18 [1,3,8,0,0,9,15,10,17,6,16,13,14,0,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step155909 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,16,13,14,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129085 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,16,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step155905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155906⟩, step155907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155910 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,0,13,14,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e29262678c41862083102),(4,p 0x426ad464b4a05a4e29262278c41862083102),(12,p 0x3a6ad464b4a0524e25262278c41852082902),(8,p 0x19316a2e525025271e58841842082102),(4,p 0x325ad429291a2108),(2,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step155911 : Forces 17 181 18 [1,3,8,17,0,9,15,10,0,6,0,13,14,16,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step172126 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,0,13,14,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x21356a3262502d2714930949478c41862083102),(4,p 0x109ab5192d2816938a49878c41862083102),(12,p 0xe9ab5192d2814938949878c41852082902),(8,p 0x64c5a8b94940949c58841842082102),(4,p 0xc96b50a4a42108),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step172127 : Forces 17 181 19 [1,3,8,18,17,9,15,10,0,6,0,13,14,16,5,2] [] Required := by
  refine collision 3 5 12 15 35 ?_
  decide +kernel

theorem step172128 : Forces 17 181 19 [1,3,8,0,17,9,15,10,18,6,0,13,14,16,5,2] [] Required := by
  refine collision 6 9 11 14 43 ?_
  decide +kernel

theorem step172129 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,18,13,14,16,5,2] [] Required := by
  refine collision 9 12 12 16 37 ?_
  decide +kernel

theorem step155912 : Forces 17 181 18 [1,3,8,0,17,9,15,10,0,6,0,13,14,16,5,2] [] Required := by
  refine splitGap ?_ step172126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172128⟩, True.intro⟩, step172129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155913 : Forces 17 181 18 [1,3,8,0,0,9,15,10,17,6,0,13,14,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step155914 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,17,13,14,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step129086 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,0,13,14,16,5,2] [] Required := by
  refine splitGap ?_ step155910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155911⟩, step155912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155913⟩, True.intro⟩, step155914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102203 : Forces 17 181 16 [1,3,8,0,0,9,15,10,0,6,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step129081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129082⟩, step129083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129084⟩, True.intro⟩, step129085⟩, True.intro⟩, True.intro⟩, step129086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102204 : Forces 17 181 16 [1,3,8,0,0,9,0,10,15,6,0,13,14,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x42839a41cc366ad4316916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step129087 : Forces 17 181 17 [1,3,8,0,0,9,0,10,0,6,15,13,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step129088 : Forces 17 181 17 [1,3,8,16,0,9,0,10,0,6,15,13,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step129089 : Forces 17 181 17 [1,3,8,0,16,9,0,10,0,6,15,13,14,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x2141cd20e61072c73946cc4a0b94730839478c41862083102),(263,p 0x10a0e690730739664b4a0a92730839468c41862083102),(527,p 0xe73839ce)] ?_
  decide +kernel

theorem step155915 : Forces 17 181 18 [1,3,8,0,0,9,16,10,0,6,15,13,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155916 : Forces 17 181 18 [1,3,8,17,0,9,16,10,0,6,15,13,14,0,5,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step155917 : Forces 17 181 18 [1,3,8,0,17,9,16,10,0,6,15,13,14,0,5,2] [] Required := by
  refine collision 4 7 10 13 42 ?_
  decide +kernel

theorem step155918 : Forces 17 181 18 [1,3,8,0,0,9,16,10,17,6,15,13,14,0,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step172130 : Forces 17 181 19 [1,3,8,0,0,9,16,10,0,6,15,13,14,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e29262678c41862083102),(4,p 0x64b4a05a4e29262278c41862083102),(12,p 0x64b4a0524e25262278c41852082902),(8,p 0x2e525025271e58841842082102),(4,p 0x29291a2108),(2,p 0x2529162108)] ?_
  decide +kernel

theorem step172131 : Forces 17 181 19 [1,3,8,18,0,9,16,10,0,6,15,13,14,17,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step172132 : Forces 17 181 19 [1,3,8,0,18,9,16,10,0,6,15,13,14,17,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step172133 : Forces 17 181 19 [1,3,8,0,0,9,16,10,18,6,15,13,14,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step155919 : Forces 17 181 18 [1,3,8,0,0,9,16,10,0,6,15,13,14,17,5,2] [] Required := by
  refine splitGap ?_ step172130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172131⟩, step172132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129090 : Forces 17 181 17 [1,3,8,0,0,9,16,10,0,6,15,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step155915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155916⟩, step155917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129091 : Forces 17 181 17 [1,3,8,0,0,9,0,10,16,6,15,13,14,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a41cc20e59728e62278c41862083102),(222,p 0x10a0e69320e61e58841842082102),(222,p 0x20e7111ce61a2108)] ?_
  decide +kernel

theorem step129092 : Forces 17 181 17 [1,3,8,0,0,9,0,10,0,6,15,13,14,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102205 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,15,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step129087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129088⟩, step129089⟩, True.intro⟩, step129090⟩, True.intro⟩, step129091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102206 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,0,13,14,15,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a8c96941524e62268c41852082902),(417,p 0x64c5a8a94941120e61a48841842082102),(833,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step81863 : Forces 17 181 15 [1,3,8,0,0,9,0,10,0,6,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step102200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102201⟩, step102202⟩, True.intro⟩, step102203⟩, True.intro⟩, step102204⟩, True.intro⟩, step102205⟩, True.intro⟩, True.intro⟩, step102206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102207 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,0,13,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step102208 : Forces 17 181 16 [1,3,8,15,0,9,0,10,0,6,0,13,0,14,5,2] [] Required := by
  refine priced 10003 [(667,p 0x2141ac3a6ad464c4a0a9473111ca40c51862883142),(666,p 0xe9ad6192d6a2a4a50448398314a)] ?_
  decide +kernel

theorem step129093 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,0,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step129094 : Forces 17 181 17 [1,3,8,16,15,9,0,10,0,6,0,13,0,14,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step155920 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,0,13,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step155921 : Forces 17 181 18 [1,3,8,17,15,9,16,10,0,6,0,13,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step155922 : Forces 17 181 18 [1,3,8,0,15,9,16,10,17,6,0,13,0,14,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d61b356a18b48b5a068c41862083102),(2000,p 0x6b5a5cb5a82108)] ?_
  decide +kernel

theorem step172134 : Forces 17 181 19 [1,3,8,0,15,9,16,10,0,6,17,13,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172135 : Forces 17 181 19 [1,3,8,18,15,9,16,10,0,6,17,13,0,14,5,2] [] Required := by
  refine collision 0 4 10 12 30 ?_
  decide +kernel

theorem step172136 : Forces 17 181 19 [1,3,8,0,15,9,16,10,18,6,17,13,0,14,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step172137 : Forces 17 181 19 [1,3,8,0,15,9,16,10,0,6,17,13,18,14,5,2] [] Required := by
  refine collision 4 8 11 15 50 ?_
  decide +kernel

theorem step155923 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,17,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step172134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155924 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,0,13,17,14,5,2] [] Required := by
  refine priced 9997 [(833,p 0xd9ab5192d2814938a49868c41862083102),(834,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step129095 : Forces 17 181 17 [1,3,8,0,15,9,16,10,0,6,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step155920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155922⟩, True.intro⟩, step155923⟩, True.intro⟩, step155924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129096 : Forces 17 181 17 [1,3,8,0,15,9,0,10,16,6,0,13,0,14,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d61b356a18b48b5a0a94730839468c41862083102),(769,p 0xd6b4b96b50739c2108),(1539,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step155925 : Forces 17 181 18 [1,3,8,0,15,9,0,10,0,6,16,13,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step155926 : Forces 17 181 18 [1,3,8,17,15,9,0,10,0,6,16,13,0,14,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step172138 : Forces 17 181 19 [1,3,8,0,15,9,17,10,0,6,16,13,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172139 : Forces 17 181 19 [1,3,8,18,15,9,17,10,0,6,16,13,0,14,5,2] [] Required := by
  refine collision 1 4 10 12 29 ?_
  decide +kernel

theorem step172140 : Forces 17 181 19 [1,3,8,0,15,9,17,10,18,6,16,13,0,14,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step177815 : Forces 17 181 21 [1,3,8,0,15,9,17,10,0,6,16,13,18,14,5,2] [20] Required := by
  refine priced 282 [(4,p 0x3262502d2714930949478c41862083102),(4,p 0x192d2816938a49878c41862083102),(12,p 0x192d2814938949878c41852082902),(8,p 0xb94940949c58841842082102),(4,p 0xa4a42108),(2,p 0x94a42108)] ?_
  decide +kernel

theorem step177816 : Forces 17 181 21 [1,3,8,20,15,9,17,10,0,6,16,13,18,14,5,2] [] Required := by
  refine collision 0 4 12 14 32 ?_
  decide +kernel

theorem step177817 : Forces 17 181 21 [1,3,8,0,15,9,17,10,20,6,16,13,18,14,5,2] [] Required := by
  refine collision 7 11 11 16 52 ?_
  decide +kernel

theorem step176953 : Forces 17 181 20 [1,3,8,0,15,9,17,10,0,6,16,13,18,14,5,2] [] Required := by
  refine splitGap ?_ step177815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172141 : Forces 17 181 19 [1,3,8,0,15,9,17,10,0,6,16,13,18,14,5,2] [] Required := by
  refine advance 13 15 ?_ step176953
  decide +kernel

theorem step155927 : Forces 17 181 18 [1,3,8,0,15,9,17,10,0,6,16,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step172138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155928 : Forces 17 181 18 [1,3,8,0,15,9,0,10,17,6,16,13,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68739c2108)] ?_
  decide +kernel

theorem step155929 : Forces 17 181 18 [1,3,8,0,15,9,0,10,0,6,16,13,17,14,5,2] [] Required := by
  refine priced 9997 [(833,p 0x64b4a0a92730839468c41862083102),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step129097 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,16,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step155925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155926⟩, True.intro⟩, True.intro⟩, step155927⟩, True.intro⟩, step155928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129098 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,0,13,16,14,5,2] [] Required := by
  refine priced 9997 [(833,p 0x3a6ad464b4a0a94730839468c41862083102),(834,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step102209 : Forces 17 181 16 [1,3,8,0,15,9,0,10,0,6,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step129093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129094⟩, True.intro⟩, True.intro⟩, step129095⟩, True.intro⟩, step129096⟩, True.intro⟩, step129097⟩, True.intro⟩, step129098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102210 : Forces 17 181 16 [1,3,8,0,0,9,15,10,0,6,0,13,0,14,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x84d6b0c98b51529281e58841842082102),(1666,p 0x35ad2e5ad429291a2108)] ?_
  decide +kernel

theorem step102211 : Forces 17 181 16 [1,3,8,0,0,9,0,10,15,6,0,13,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step102212 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,15,13,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step102213 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,0,13,15,14,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a8c96941524e62268c41852082902),(417,p 0x64c5a8a94941120e61a48841842082102),(833,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step81864 : Forces 17 181 15 [1,3,8,0,0,9,0,10,0,6,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step102207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102208⟩, step102209⟩, True.intro⟩, step102210⟩, True.intro⟩, step102211⟩, True.intro⟩, step102212⟩, True.intro⟩, step102213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65566 : Forces 17 181 14 [1,3,8,0,0,9,0,10,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step81857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81858⟩, step81859⟩, True.intro⟩, step81860⟩, True.intro⟩, step81861⟩, True.intro⟩, step81862⟩, True.intro⟩, step81863⟩, step81864⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
