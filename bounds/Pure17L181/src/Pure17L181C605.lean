import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81865 : Forces 17 181 15 [1,3,8,0,0,9,0,10,0,6,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step81866 : Forces 17 181 15 [1,3,8,14,0,9,0,10,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x8507350b66ad464b4a0a92731118a40c51862883142),(555,p 0x10a0e69b64c5a8b94941320e61e2948),(556,p 0x20e71964b5a85252447398314a)] ?_
  decide +kernel

theorem step81867 : Forces 17 181 15 [1,3,8,0,14,9,0,10,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x8507350ba6ad464b4a0a94730839468c41862083102),(834,p 0xe738c96b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step102214 : Forces 17 181 16 [1,3,8,0,0,9,14,10,0,6,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step102215 : Forces 17 181 16 [1,3,8,15,0,9,14,10,0,6,0,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step102216 : Forces 17 181 16 [1,3,8,0,15,9,14,10,0,6,0,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step102217 : Forces 17 181 16 [1,3,8,0,0,9,14,10,15,6,0,0,13,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141cd42d9ab50c5a45ad02d672678c41862083102),(4,p 0x850734db262d42d691e58841842082102),(3,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step129099 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,15,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129100 : Forces 17 181 17 [1,3,8,16,0,9,14,10,0,6,15,0,13,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step155930 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,15,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step155931 : Forces 17 181 18 [1,3,8,17,16,9,14,10,0,6,15,0,13,0,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step155932 : Forces 17 181 18 [1,3,8,0,16,9,14,10,17,6,15,0,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step172142 : Forces 17 181 19 [1,3,8,0,16,9,14,10,0,6,15,17,13,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172143 : Forces 17 181 19 [1,3,8,18,16,9,14,10,0,6,15,17,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 30 ?_
  decide +kernel

theorem step172144 : Forces 17 181 19 [1,3,8,0,16,9,14,10,18,6,15,17,13,0,5,2] [] Required := by
  refine collision 5 9 9 13 51 ?_
  decide +kernel

theorem step172145 : Forces 17 181 19 [1,3,8,0,16,9,14,10,0,6,15,17,13,18,5,2] [] Required := by
  refine collision 4 6 13 16 25 ?_
  decide +kernel

theorem step155933 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,15,17,13,0,5,2] [] Required := by
  refine splitGap ?_ step172142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155934 : Forces 17 181 18 [1,3,8,0,16,9,14,10,0,6,15,0,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129101 : Forces 17 181 17 [1,3,8,0,16,9,14,10,0,6,15,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step155930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155932⟩, True.intro⟩, True.intro⟩, step155933⟩, True.intro⟩, step155934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129102 : Forces 17 181 17 [1,3,8,0,0,9,14,10,16,6,15,0,13,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x85073509ac58d628631231882278c41862083102),(4,p 0x2141cd366316318a1e58841842082102)] ?_
  decide +kernel

theorem step155935 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,15,16,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155936 : Forces 17 181 18 [1,3,8,17,0,9,14,10,0,6,15,16,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step155937 : Forces 17 181 18 [1,3,8,0,17,9,14,10,0,6,15,16,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step155938 : Forces 17 181 18 [1,3,8,0,0,9,14,10,17,6,15,16,13,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step155939 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,15,16,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129103 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,15,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step155935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155936⟩, step155937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129104 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,15,0,13,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102218 : Forces 17 181 16 [1,3,8,0,0,9,14,10,0,6,15,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129100⟩, step129101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129102⟩, True.intro⟩, True.intro⟩, step129103⟩, True.intro⟩, step129104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129105 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,0,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129106 : Forces 17 181 17 [1,3,8,16,0,9,14,10,0,6,0,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step129107 : Forces 17 181 17 [1,3,8,0,16,9,14,10,0,6,0,15,13,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(2,p 0x10a0e690730d9ab5192d2814938a49868c41852082902),(6,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129108 : Forces 17 181 17 [1,3,8,0,0,9,14,10,16,6,0,15,13,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step155940 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,16,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155941 : Forces 17 181 18 [1,3,8,17,0,9,14,10,0,6,16,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step155942 : Forces 17 181 18 [1,3,8,0,17,9,14,10,0,6,16,15,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step155943 : Forces 17 181 18 [1,3,8,0,0,9,14,10,17,6,16,15,13,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step155944 : Forces 17 181 18 [1,3,8,0,0,9,14,10,0,6,16,15,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129109 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,16,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step155940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155941⟩, step155942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129110 : Forces 17 181 17 [1,3,8,0,0,9,14,10,0,6,0,15,13,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102219 : Forces 17 181 16 [1,3,8,0,0,9,14,10,0,6,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step129105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129106⟩, step129107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129108⟩, True.intro⟩, step129109⟩, True.intro⟩, True.intro⟩, step129110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102220 : Forces 17 181 16 [1,3,8,0,0,9,14,10,0,6,0,0,13,15,5,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step81868 : Forces 17 181 15 [1,3,8,0,0,9,14,10,0,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102215⟩, step102216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102217⟩, True.intro⟩, step102218⟩, step102219⟩, True.intro⟩, step102220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81869 : Forces 17 181 15 [1,3,8,0,0,9,0,10,14,6,0,0,13,0,5,2] [] Required := by
  refine priced 10004 [(257,p 0x8507350c272d4356918b41728e62678c41862083102),(349,p 0x8507350b66ad4316916b41528e62268c41862083102),(458,p 0x42839a6d9316a16b49320e61e58841842082102),(37,p 0x42839a6d9316a16b49120e61a58841842082102),(275,p 0xf738c96b58739c294a)] ?_
  decide +kernel

theorem step102221 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,14,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step102222 : Forces 17 181 16 [1,3,8,15,0,9,0,10,0,6,14,0,13,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42839a84d62c6b1464b4a0a92731118a40c51862883142),(666,p 0x850734d98c58c628a94941120e61a2948)] ?_
  decide +kernel

theorem step129111 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,14,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step129112 : Forces 17 181 17 [1,3,8,16,15,9,0,10,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step155945 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,14,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step155946 : Forces 17 181 18 [1,3,8,17,15,9,16,10,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step155947 : Forces 17 181 18 [1,3,8,0,15,9,16,10,17,6,14,0,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6a1358b1ac50c62468c41862083102),(1667,p 0xe7386318)] ?_
  decide +kernel

theorem step155948 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,14,17,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step155949 : Forces 17 181 18 [1,3,8,0,15,9,16,10,0,6,14,0,13,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step129113 : Forces 17 181 17 [1,3,8,0,15,9,16,10,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step155945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155947⟩, True.intro⟩, True.intro⟩, step155948⟩, True.intro⟩, step155949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129114 : Forces 17 181 17 [1,3,8,0,15,9,0,10,16,6,14,0,13,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(371,p 0x10a0e6a1358b1ac50c624a94730839468c41852082902),(370,p 0x850734d98c58c628890730739458841842082102),(741,p 0x1ce70c63039ce)] ?_
  decide +kernel

theorem step129115 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,14,16,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step155950 : Forces 17 181 18 [1,3,8,0,15,9,0,10,0,6,14,0,13,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step155951 : Forces 17 181 18 [1,3,8,17,15,9,0,10,0,6,14,0,13,16,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step155952 : Forces 17 181 18 [1,3,8,0,15,9,17,10,0,6,14,0,13,16,5,2] [] Required := by
  refine collision 5 8 12 16 36 ?_
  decide +kernel

theorem step155953 : Forces 17 181 18 [1,3,8,0,15,9,0,10,17,6,14,0,13,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step172146 : Forces 17 181 19 [1,3,8,0,15,9,0,10,0,6,14,17,13,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step172147 : Forces 17 181 19 [1,3,8,18,15,9,0,10,0,6,14,17,13,16,5,2] [] Required := by
  refine collision 1 4 12 14 29 ?_
  decide +kernel

theorem step172148 : Forces 17 181 19 [1,3,8,0,15,9,18,10,0,6,14,17,13,16,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step172149 : Forces 17 181 19 [1,3,8,0,15,9,0,10,18,6,14,17,13,16,5,2] [] Required := by
  refine collision 7 10 12 15 34 ?_
  decide +kernel

theorem step155954 : Forces 17 181 18 [1,3,8,0,15,9,0,10,0,6,14,17,13,16,5,2] [] Required := by
  refine splitGap ?_ step172146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172147⟩, True.intro⟩, True.intro⟩, step172148⟩, True.intro⟩, step172149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129116 : Forces 17 181 17 [1,3,8,0,15,9,0,10,0,6,14,0,13,16,5,2] [] Required := by
  refine splitGap ?_ step155950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155951⟩, True.intro⟩, True.intro⟩, step155952⟩, True.intro⟩, step155953⟩, True.intro⟩, True.intro⟩, step155954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102223 : Forces 17 181 16 [1,3,8,0,15,9,0,10,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129112⟩, True.intro⟩, True.intro⟩, step129113⟩, True.intro⟩, step129114⟩, True.intro⟩, True.intro⟩, step129115⟩, True.intro⟩, step129116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129117 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,14,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129118 : Forces 17 181 17 [1,3,8,16,0,9,15,10,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129119 : Forces 17 181 17 [1,3,8,0,16,9,15,10,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step129120 : Forces 17 181 17 [1,3,8,0,0,9,15,10,16,6,14,0,13,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x85073509ac58d628631231882278c41862083102),(4,p 0x2141cd366316318a1e58841842082102)] ?_
  decide +kernel

theorem step155955 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,14,16,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155956 : Forces 17 181 18 [1,3,8,17,0,9,15,10,0,6,14,16,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step172150 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,14,16,13,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172151 : Forces 17 181 19 [1,3,8,18,17,9,15,10,0,6,14,16,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step172152 : Forces 17 181 19 [1,3,8,0,17,9,15,10,18,6,14,16,13,0,5,2] [] Required := by
  refine collision 6 9 10 13 43 ?_
  decide +kernel

theorem step172153 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,14,16,13,18,5,2] [] Required := by
  refine collision 6 8 13 16 25 ?_
  decide +kernel

theorem step155957 : Forces 17 181 18 [1,3,8,0,17,9,15,10,0,6,14,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step172150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155958 : Forces 17 181 18 [1,3,8,0,0,9,15,10,17,6,14,16,13,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10a0e690730839641ca2a88e41872083902),(741,p 0x2141cd1e58841842082102)] ?_
  decide +kernel

theorem step155959 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,14,16,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129121 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,14,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step155955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155956⟩, step155957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129122 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,14,0,13,16,5,2] [] Required := by
  refine collision 5 8 12 15 34 ?_
  decide +kernel

theorem step102224 : Forces 17 181 16 [1,3,8,0,0,9,15,10,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129118⟩, step129119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129120⟩, True.intro⟩, True.intro⟩, step129121⟩, True.intro⟩, step129122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102225 : Forces 17 181 16 [1,3,8,0,0,9,0,10,15,6,14,0,13,0,5,2] [] Required := by
  refine priced 25 [(2,p 0x2141cd426b16358a18c49528e62268c41852082902),(1,p 0x10a0e69b318b18c51120e61a58841842082102),(1,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step129123 : Forces 17 181 17 [1,3,8,0,0,9,0,10,0,6,14,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step129124 : Forces 17 181 17 [1,3,8,16,0,9,0,10,0,6,14,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step129125 : Forces 17 181 17 [1,3,8,0,16,9,0,10,0,6,14,15,13,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x2141cd20e61072c73946cc4a0b94730839478c41862083102),(263,p 0x10a0e690730739664b4a0a92730839468c41862083102),(527,p 0xe73839ce)] ?_
  decide +kernel

theorem step129126 : Forces 17 181 17 [1,3,8,0,0,9,16,10,0,6,14,15,13,0,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step129127 : Forces 17 181 17 [1,3,8,0,0,9,0,10,16,6,14,15,13,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a41cc20e59728e62278c41862083102),(222,p 0x10a0e69320e61e58841842082102),(222,p 0x20e7111ce61a2108)] ?_
  decide +kernel

theorem step129128 : Forces 17 181 17 [1,3,8,0,0,9,0,10,0,6,14,15,13,16,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step102226 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step129123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129124⟩, step129125⟩, True.intro⟩, step129126⟩, True.intro⟩, step129127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102227 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,14,0,13,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step81870 : Forces 17 181 15 [1,3,8,0,0,9,0,10,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102222⟩, step102223⟩, True.intro⟩, step102224⟩, True.intro⟩, step102225⟩, True.intro⟩, True.intro⟩, step102226⟩, True.intro⟩, step102227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102228 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,0,14,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step102229 : Forces 17 181 16 [1,3,8,15,0,9,0,10,0,6,0,14,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step102230 : Forces 17 181 16 [1,3,8,0,15,9,0,10,0,6,0,14,13,0,5,2] [] Required := by
  refine priced 9999 [(65,p 0x42839a41cc4272d46cc4a0b94730939478c41862083102),(327,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(196,p 0x42839a41cc366ad464b4a0a94730839468c41852082902),(327,p 0x42839a41cc366ad464b4a0a92730839468c41852082902),(980,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step129129 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,0,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129130 : Forces 17 181 17 [1,3,8,16,0,9,15,10,0,6,0,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step129131 : Forces 17 181 17 [1,3,8,0,16,9,15,10,0,6,0,14,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step129132 : Forces 17 181 17 [1,3,8,0,0,9,15,10,16,6,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x2141cd20e621416a1ab48c5a062ce2d662a88e41872083902),(588,p 0x85073483986cd5a862d22d682268c41852082902),(490,p 0x2141cd3262d42d691e58841842082102),(295,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step155960 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,16,14,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step155961 : Forces 17 181 18 [1,3,8,17,0,9,15,10,0,6,16,14,13,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step172154 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,16,14,13,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172155 : Forces 17 181 19 [1,3,8,18,17,9,15,10,0,6,16,14,13,0,5,2] [] Required := by
  refine collision 2 5 10 13 43 ?_
  decide +kernel

theorem step172156 : Forces 17 181 19 [1,3,8,0,17,9,15,10,18,6,16,14,13,0,5,2] [] Required := by
  refine collision 6 9 10 13 43 ?_
  decide +kernel

theorem step172157 : Forces 17 181 19 [1,3,8,0,17,9,15,10,0,6,16,14,13,18,5,2] [] Required := by
  refine collision 6 8 13 16 25 ?_
  decide +kernel

theorem step155962 : Forces 17 181 18 [1,3,8,0,17,9,15,10,0,6,16,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step172154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155963 : Forces 17 181 18 [1,3,8,0,0,9,15,10,17,6,16,14,13,0,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step155964 : Forces 17 181 18 [1,3,8,0,0,9,15,10,0,6,16,14,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129133 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,16,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step155960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155961⟩, step155962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129134 : Forces 17 181 17 [1,3,8,0,0,9,15,10,0,6,0,14,13,16,5,2] [] Required := by
  refine collision 5 8 12 15 34 ?_
  decide +kernel

theorem step102231 : Forces 17 181 16 [1,3,8,0,0,9,15,10,0,6,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step129129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129130⟩, step129131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129132⟩, True.intro⟩, step129133⟩, True.intro⟩, True.intro⟩, step129134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102232 : Forces 17 181 16 [1,3,8,0,0,9,0,10,15,6,0,14,13,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x42839a41cc366ad4316916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step129135 : Forces 17 181 17 [1,3,8,0,0,9,0,10,0,6,15,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step129136 : Forces 17 181 17 [1,3,8,16,0,9,0,10,0,6,15,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step129137 : Forces 17 181 17 [1,3,8,0,16,9,0,10,0,6,15,14,13,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x2141cd20e61072c73946cc4a0b94730839478c41862083102),(263,p 0x10a0e690730739664b4a0a92730839468c41862083102),(527,p 0xe73839ce)] ?_
  decide +kernel

theorem step129138 : Forces 17 181 17 [1,3,8,0,0,9,16,10,0,6,15,14,13,0,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step129139 : Forces 17 181 17 [1,3,8,0,0,9,0,10,16,6,15,14,13,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a41cc20e59728e62278c41862083102),(222,p 0x10a0e69320e61e58841842082102),(222,p 0x20e7111ce61a2108)] ?_
  decide +kernel

theorem step129140 : Forces 17 181 17 [1,3,8,0,0,9,0,10,0,6,15,14,13,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102233 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,15,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step129135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129136⟩, step129137⟩, True.intro⟩, step129138⟩, True.intro⟩, step129139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102234 : Forces 17 181 16 [1,3,8,0,0,9,0,10,0,6,0,14,13,15,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a8c96941524e62268c41852082902),(417,p 0x64c5a8a94941120e61a48841842082102),(833,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step81871 : Forces 17 181 15 [1,3,8,0,0,9,0,10,0,6,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step102228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102229⟩, step102230⟩, True.intro⟩, step102231⟩, True.intro⟩, step102232⟩, True.intro⟩, step102233⟩, True.intro⟩, True.intro⟩, step102234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81872 : Forces 17 181 15 [1,3,8,0,0,9,0,10,0,6,0,0,13,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b64c5a8a94941120e61a58841842082102),(1,p 0x192d6b12948739c294a)] ?_
  decide +kernel

theorem step65567 : Forces 17 181 14 [1,3,8,0,0,9,0,10,0,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step81865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81866⟩, step81867⟩, True.intro⟩, step81868⟩, True.intro⟩, step81869⟩, True.intro⟩, step81870⟩, step81871⟩, True.intro⟩, step81872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65568 : Forces 17 181 14 [1,3,8,0,0,9,0,10,0,6,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step9828 : Forces 17 181 11 [1,3,8,0,0,9,0,0,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(153,p 0x2186174d5a86ad265728e62678c41862083102),(357,p 0x2186174d5a86ad25d528e62278c41862083102),(102,p 0x218616cd5a862d25d524e61e68a41852082902),(153,p 0x2185b64c5a85ad255320e61e58841842082102),(306,p 0x2175b64b5a85ad24d11ce61a48841842082102),(205,p 0x42db25ad644f1ce6162108),(51,p 0x3edb25ad644f1ce6162108),(204,p 0xfb6c96b5911ce7162108),(714,p 0x3adb25ad644739c294a)] ?_
  decide +kernel

theorem step9829 : Forces 17 181 11 [1,3,8,0,0,9,0,0,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xeb663184d11ce7162108)] ?_
  decide +kernel

end Pure17L181
