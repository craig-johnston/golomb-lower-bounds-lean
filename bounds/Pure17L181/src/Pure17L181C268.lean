import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77184 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step77185 : Forces 17 181 15 [1,3,8,14,0,6,0,9,0,10,0,0,13,0,5,2] [] Required := by
  refine priced 10002 [(575,p 0x8507350b66ad464b4a0a9473111ca40c51862883142),(689,p 0x10a0e69b64b5a8a94941120e61a2948),(230,p 0x839c6d92d6a2a5250448398314a)] ?_
  decide +kernel

theorem step77186 : Forces 17 181 15 [1,3,8,0,14,6,0,9,0,10,0,0,13,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x8507350c26ad464c4a0b94730939478c41862083102),(577,p 0x8507350ba6ad464b4a0a94730839478c41862083102),(962,p 0xf738c96b5894a439ce)] ?_
  decide +kernel

theorem step96242 : Forces 17 181 16 [1,3,8,0,0,6,14,9,0,10,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step96243 : Forces 17 181 16 [1,3,8,15,0,6,14,9,0,10,0,0,13,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step96244 : Forces 17 181 16 [1,3,8,0,15,6,14,9,0,10,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x42839a85d356a325a50292714930949478c41862083102),(715,p 0x10738c96b5894a42108),(714,p 0x739c64b5ac4a52)] ?_
  decide +kernel

theorem step96245 : Forces 17 181 16 [1,3,8,0,0,6,14,9,15,10,0,0,13,0,5,2] [] Required := by
  refine priced 10002 [(392,p 0x10a0e6a16cd5a862d22d682678c41862083102),(981,p 0x850734db262d42d691e58841842082102),(588,p 0x739c64b5ac294a)] ?_
  decide +kernel

theorem step121401 : Forces 17 181 17 [1,3,8,0,0,6,14,9,0,10,15,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step121402 : Forces 17 181 17 [1,3,8,16,0,6,14,9,0,10,15,0,13,0,5,2] [] Required := by
  refine priced 10002 [(476,p 0x2141cd426b16358a2e5a5029271293111ca40c51862883142),(953,p 0x2141cd366316318a2e525025271e2948)] ?_
  decide +kernel

theorem step121403 : Forces 17 181 17 [1,3,8,0,16,6,14,9,0,10,15,0,13,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0e6a1398b1ac5192d2814938a49878c41862083102),(370,p 0x41ce18c6094a42108),(1482,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step121404 : Forces 17 181 17 [1,3,8,0,0,6,14,9,16,10,15,0,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step121405 : Forces 17 181 17 [1,3,8,0,0,6,14,9,0,10,15,16,13,0,5,2] [] Required := by
  refine collision 5 8 11 13 29 ?_
  decide +kernel

theorem step121406 : Forces 17 181 17 [1,3,8,0,0,6,14,9,0,10,15,0,13,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step96246 : Forces 17 181 16 [1,3,8,0,0,6,14,9,0,10,15,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step121401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121402⟩, step121403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121404⟩, True.intro⟩, True.intro⟩, step121405⟩, True.intro⟩, step121406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96247 : Forces 17 181 16 [1,3,8,0,0,6,14,9,0,10,0,15,13,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x42839a41cc3a6ad464b4a0524e29262278c41862083102),(322,p 0x42839a41cc366ad464b4a0524e29262268c41862083102),(968,p 0x2139cd325ad45494a06922106)] ?_
  decide +kernel

theorem step96248 : Forces 17 181 16 [1,3,8,0,0,6,14,9,0,10,0,0,13,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step77187 : Forces 17 181 15 [1,3,8,0,0,6,14,9,0,10,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step96242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96243⟩, step96244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96245⟩, True.intro⟩, step96246⟩, step96247⟩, True.intro⟩, step96248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77188 : Forces 17 181 15 [1,3,8,0,0,6,0,9,14,10,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x8507350ba6ad4316916b41528e62268c41862083102),(555,p 0x8507350b66ad4316916b41528e62268c41852082902),(278,p 0x2141cd36c96b51120e61a48841842082102),(556,p 0xe738c96b58739c294a)] ?_
  decide +kernel

theorem step96249 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,14,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step96250 : Forces 17 181 16 [1,3,8,15,0,6,0,9,0,10,14,0,13,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42839a84d62c6b1464b4a0a92731118a40c51862883142),(666,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step96251 : Forces 17 181 16 [1,3,8,0,15,6,0,9,0,10,14,0,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42839a84e62c6b1464b4a0a94730839478c41862083102),(1539,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step96252 : Forces 17 181 16 [1,3,8,0,0,6,15,9,0,10,14,0,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step96253 : Forces 17 181 16 [1,3,8,0,0,6,0,9,15,10,14,0,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step121407 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,14,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step121408 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,14,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step121409 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,14,15,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step151064 : Forces 17 181 18 [1,3,8,0,0,6,16,9,0,10,14,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151065 : Forces 17 181 18 [1,3,8,17,0,6,16,9,0,10,14,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step151066 : Forces 17 181 18 [1,3,8,0,17,6,16,9,0,10,14,15,13,0,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step151067 : Forces 17 181 18 [1,3,8,0,0,6,16,9,17,10,14,15,13,0,5,2] [] Required := by
  refine collision 6 9 10 13 42 ?_
  decide +kernel

theorem step151068 : Forces 17 181 18 [1,3,8,0,0,6,16,9,0,10,14,15,13,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step121410 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step151064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151065⟩, step151066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151069 : Forces 17 181 18 [1,3,8,0,0,6,0,9,16,10,14,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59728e62678c41862083102),(4,p 0x42839a41cc20e59728e62278c41862083102),(12,p 0x42839a41cc1ce59524e62278c41852082902),(8,p 0x10a0e69320e61e58841842082102),(4,p 0x20e7111ce61a2108),(2,p 0x839c1ce7162108)] ?_
  decide +kernel

theorem step151070 : Forces 17 181 18 [1,3,8,17,0,6,0,9,16,10,14,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step151071 : Forces 17 181 18 [1,3,8,0,17,6,0,9,16,10,14,15,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072cb94730939478c41862083102)] ?_
  decide +kernel

theorem step151072 : Forces 17 181 18 [1,3,8,0,0,6,17,9,16,10,14,15,13,0,5,2] [] Required := by
  refine collision 6 9 10 13 42 ?_
  decide +kernel

theorem step151073 : Forces 17 181 18 [1,3,8,0,0,6,0,9,16,10,14,15,13,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step121411 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step151069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151070⟩, step151071⟩, True.intro⟩, step151072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121412 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,14,15,13,16,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step96254 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step121407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121408⟩, step121409⟩, True.intro⟩, step121410⟩, True.intro⟩, step121411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96255 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,14,0,13,15,5,2] [] Required := by
  refine priced 10005 [(541,p 0x109cc58d628c96941524e62268c41862083102),(540,p 0x6cc62ca94941120e61a48841842082102),(270,p 0x6cc62ca92941120e61a48841842082102),(271,p 0x318c12948f1ce61a2108),(1351,p 0x318c12948739c294a)] ?_
  decide +kernel

theorem step77189 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step96249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96250⟩, step96251⟩, True.intro⟩, step96252⟩, True.intro⟩, step96253⟩, True.intro⟩, True.intro⟩, step96254⟩, True.intro⟩, step96255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96256 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,0,14,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step96257 : Forces 17 181 16 [1,3,8,15,0,6,0,9,0,10,0,14,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step96258 : Forces 17 181 16 [1,3,8,0,15,6,0,9,0,10,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(834,p 0x39ce16b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step121413 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,0,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step121414 : Forces 17 181 17 [1,3,8,16,0,6,15,9,0,10,0,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step121415 : Forces 17 181 17 [1,3,8,0,16,6,15,9,0,10,0,14,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938949878c41862083102),(2308,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step121416 : Forces 17 181 17 [1,3,8,0,0,6,15,9,16,10,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839874d5a862d22d682268c41862083102),(1667,p 0xe7385ad6)] ?_
  decide +kernel

theorem step121417 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,16,14,13,0,5,2] [] Required := by
  refine collision 5 8 10 12 30 ?_
  decide +kernel

theorem step121418 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,0,14,13,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step96259 : Forces 17 181 16 [1,3,8,0,0,6,15,9,0,10,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step121413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121414⟩, step121415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121416⟩, True.intro⟩, step121417⟩, True.intro⟩, True.intro⟩, step121418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96260 : Forces 17 181 16 [1,3,8,0,0,6,0,9,15,10,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad4316916b41528e62268c41862083102),(1667,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step121419 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,15,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step121420 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,15,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step121421 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,15,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step121422 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,15,14,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step121423 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,15,14,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step121424 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,15,14,13,16,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step96261 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,15,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step121419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121420⟩, step121421⟩, True.intro⟩, step121422⟩, True.intro⟩, step121423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96262 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,0,14,13,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x74d5a8c96941528e62268c41862083102),(1,p 0x64b5a8a92941120e61a48841842082102),(2,p 0x2d6b12948739c294a)] ?_
  decide +kernel

theorem step77190 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step96256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96257⟩, step96258⟩, True.intro⟩, step96259⟩, True.intro⟩, step96260⟩, True.intro⟩, step96261⟩, True.intro⟩, True.intro⟩, step96262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77191 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,0,0,13,14,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2174d5a8c96941524e62268c41862083102),(555,p 0x1b64b5a8a94941120e61a48841842082102),(556,p 0x6d92d6a2a4a504483986922106),(555,p 0x192d6b12948739c314a)] ?_
  decide +kernel

theorem step60580 : Forces 17 181 14 [1,3,8,0,0,6,0,9,0,10,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step77184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77185⟩, step77186⟩, True.intro⟩, step77187⟩, True.intro⟩, step77188⟩, True.intro⟩, step77189⟩, step77190⟩, True.intro⟩, step77191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60581 : Forces 17 181 14 [1,3,8,0,0,6,0,9,0,10,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step60582 : Forces 17 181 14 [1,3,8,0,0,6,0,9,0,0,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b36c98941728e62678c41862083102),(4,p 0x21861418b36c96941728e62278c41862083102),(12,p 0x21861398b36c96941524e62278c41852082902),(8,p 0x2185b318b32b94941320e61e58841842082102),(4,p 0x85b64c62cb9494911ce61a2108),(2,p 0x85b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step60583 : Forces 17 181 14 [1,3,8,13,0,6,0,9,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 10001 [(227,p 0x10c30a0c59b64c4a0b9473131ca40c51862883142),(455,p 0x10c30a0c59b64b4a0b9473111ca40c51862883142),(454,p 0x85d64c62cbaa4a50447398314a)] ?_
  decide +kernel

theorem step60584 : Forces 17 181 14 [1,3,8,0,13,6,0,9,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(256,p 0x10c30a0c59b64c4a0b94730939478c41862083102),(129,p 0x10c30a0c59b64b4a0a94730939478c41862083102),(128,p 0x10c309cc59b64b4a0a94730939478c41862083102),(128,p 0x10c309cc59b5cb4a0a94730939478c41862083102),(128,p 0x10c309cc59b5cb4a0a92730839478c41862083102),(769,p 0xfb663185494a439ce)] ?_
  decide +kernel

theorem step60585 : Forces 17 181 14 [1,3,8,0,0,6,13,9,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(441,p 0x10c30a0c59d6cc4a05a4e2d262688e41872083902),(294,p 0x42fb663165d525281a48841842082102),(589,p 0x10bad98c5975494a06922106),(147,p 0x42db263165d325281a2108)] ?_
  decide +kernel

theorem step77192 : Forces 17 181 15 [1,3,8,0,0,6,0,9,13,0,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b314918a41728e62678c41862083102),(4,p 0x10c30a0c59b314916a41728e62278c41862083102),(12,p 0x10c309cc59b314916a41524e62278c41852082902),(8,p 0x10c2d98c5992d4914a41320e61e58841842082102),(4,p 0x85b64c62cb94a4911ce61a2108),(2,p 0x216cc63052941ce7162108)] ?_
  decide +kernel

theorem step77193 : Forces 17 181 15 [1,3,8,14,0,6,0,9,13,0,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step77194 : Forces 17 181 15 [1,3,8,0,14,6,0,9,13,0,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(606,p 0x86185062cd98a48c520b94730939478c41862083102),(121,p 0x8616cd62cc96a48b520992730839468c41862083102),(243,p 0x216d9318b2e52924473982108),(424,p 0x85b318c14a50739c2108)] ?_
  decide +kernel

theorem step77195 : Forces 17 181 15 [1,3,8,0,0,6,14,9,13,0,10,0,0,0,5,2] [] Required := by
  refine priced 10001 [(36,p 0x86185062cd98a48c5205a8e29462688e41872083902),(548,p 0x86185062cd98a48c5205a8e29462678c41862083102),(292,p 0x2185b318b325a9229481e58841842082102),(146,p 0x10bad98c59729491a48841842082102),(219,p 0x10b66318294a162108)] ?_
  decide +kernel

theorem step96263 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,14,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b14318918c41728e62678c41862083102),(4,p 0x430c28316358a18c49728e62278c41862083102),(12,p 0x430c27316358a18c49524e62278c41852082902),(8,p 0x2185b318b18c51320e61e58841842082102),(4,p 0x10b6c98c5911ce61a2108),(2,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step96264 : Forces 17 181 16 [1,3,8,15,0,6,0,9,13,14,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 8 10 27 ?_
  decide +kernel

theorem step96265 : Forces 17 181 16 [1,3,8,0,15,6,0,9,13,14,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(633,p 0x430c28316358a18c48c620b94730939478c41862083102),(126,p 0x10c2d9ac58c628992730839468c41862083102),(254,p 0x42db263164473982108)] ?_
  decide +kernel

theorem step96266 : Forces 17 181 16 [1,3,8,0,0,6,15,9,13,14,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step96267 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,14,10,15,0,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x10c2835841ab1ad51728e62678c41862083102),(1,p 0x86135ac1ad59320e61a58841842082102),(1,p 0x42e9ad61120e61a48841842082102)] ?_
  decide +kernel

theorem step121425 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,14,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step121426 : Forces 17 181 17 [1,3,8,16,0,6,0,9,13,14,10,0,15,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step121427 : Forces 17 181 17 [1,3,8,0,16,6,0,9,13,14,10,0,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step121428 : Forces 17 181 17 [1,3,8,0,0,6,16,9,13,14,10,0,15,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step121429 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,14,10,16,15,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x42839a41cc20e59728e62678c41862083102),(322,p 0x42839a41cc20e59728e62278c41862083102),(323,p 0x10a0e69320e61e58841842082102)] ?_
  decide +kernel

theorem step121430 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,14,10,0,15,16,5,2] [] Required := by
  refine collision 7 10 12 15 36 ?_
  decide +kernel

theorem step96268 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,14,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step121425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121426⟩, step121427⟩, True.intro⟩, step121428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121429⟩, True.intro⟩, step121430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96269 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,14,10,0,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step77196 : Forces 17 181 15 [1,3,8,0,0,6,0,9,13,14,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96264⟩, step96265⟩, True.intro⟩, step96266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96267⟩, step96268⟩, step96269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77197 : Forces 17 181 15 [1,3,8,0,0,6,0,9,13,0,10,14,0,0,5,2] [] Required := by
  refine priced 10003 [(658,p 0x86141ac20d59b314918a41728e62678c41862083102),(88,p 0x86135ac1ad5992d4914a41320e61a48841842082102),(87,p 0x217cd6b0b94a49120e61a48841842082102),(176,p 0x2174d6b0b94a4911ce61a48841842082102),(44,p 0x84d6b4b94a4911ce61a2108)] ?_
  decide +kernel

theorem step96270 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,0,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b314918a41728e62678c41862083102),(4,p 0x8507350a0c59b314916a41728e62278c41862083102),(12,p 0x85073509cc59b314916a41524e62278c41852082902),(8,p 0x850734d98c5992d4914a41320e61e58841842082102),(4,p 0x839c64c62cb94a4911ce61a2108),(2,p 0x20e70c63052941ce7162108)] ?_
  decide +kernel

theorem step96271 : Forces 17 181 16 [1,3,8,15,0,6,0,9,13,0,10,0,14,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a85062cd98a48b520b9473111ca40c51862883142),(666,p 0x20e719318b2e5292447398314a)] ?_
  decide +kernel

theorem step96272 : Forces 17 181 16 [1,3,8,0,15,6,0,9,13,0,10,0,14,0,5,2] [] Required := by
  refine priced 9996 [(645,p 0x42839a85062cd98a48c520b94730939478c41862083102),(161,p 0x42839a74d62cc96a48b520992730839468c41852082902),(323,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step96273 : Forces 17 181 16 [1,3,8,0,0,6,15,9,13,0,10,0,14,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42839a85062cd98a48c5205a8e29462678c41862083102),(555,p 0x10a0e69b358b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step121431 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,15,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step121432 : Forces 17 181 17 [1,3,8,16,0,6,0,9,13,15,10,0,14,0,5,2] [] Required := by
  refine collision 0 4 8 10 28 ?_
  decide +kernel

theorem step121433 : Forces 17 181 17 [1,3,8,0,16,6,0,9,13,15,10,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step121434 : Forces 17 181 17 [1,3,8,0,0,6,16,9,13,15,10,0,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step121435 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,15,10,16,14,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x42839a41cc20e59728e62678c41862083102),(322,p 0x42839a41cc20e59728e62278c41862083102),(323,p 0x10a0e69320e61e58841842082102)] ?_
  decide +kernel

theorem step121436 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,15,10,0,14,16,5,2] [] Required := by
  refine collision 7 10 12 16 37 ?_
  decide +kernel

theorem step96274 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,15,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step121431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121432⟩, step121433⟩, True.intro⟩, step121434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121435⟩, True.intro⟩, step121436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96275 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,0,10,15,14,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x42839a41cc20e59b314918a41728e62678c41862083102),(79,p 0x42839a41cc20e59b314918a41524e62268c41862083102),(238,p 0x10a0e6992d4914a41320e61e58841842082102),(159,p 0x850734b94a49120e61a48841842082102)] ?_
  decide +kernel

theorem step96276 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,0,10,0,14,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step77198 : Forces 17 181 15 [1,3,8,0,0,6,0,9,13,0,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step96270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96271⟩, step96272⟩, True.intro⟩, step96273⟩, True.intro⟩, True.intro⟩, step96274⟩, True.intro⟩, step96275⟩, True.intro⟩, step96276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96277 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,0,10,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e62678c41862083102),(4,p 0x430a0c59b314916a41728e62278c41862083102),(12,p 0x4309cc59b314916a41524e62278c41852082902),(8,p 0x42d98c5992d4914a41320e61e58841842082102),(4,p 0x1b64c62cb94a4911ce61a2108),(2,p 0x6cc63052941ce7162108)] ?_
  decide +kernel

theorem step96278 : Forces 17 181 16 [1,3,8,15,0,6,0,9,13,0,10,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step96279 : Forces 17 181 16 [1,3,8,0,15,6,0,9,13,0,10,0,0,14,5,2] [] Required := by
  refine collision 4 6 13 16 21 ?_
  decide +kernel

theorem step96280 : Forces 17 181 16 [1,3,8,0,0,6,15,9,13,0,10,0,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step121437 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,15,10,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c41728e62678c41862083102),(4,p 0x10c28316358a18c49728e62278c41862083102),(12,p 0x10c27316358a18c49524e62278c41852082902),(8,p 0x85b318b18c51320e61e58841842082102),(4,p 0x36c98c5911ce61a2108),(2,p 0x3663181ce7162108)] ?_
  decide +kernel

theorem step121438 : Forces 17 181 17 [1,3,8,16,0,6,0,9,13,15,10,0,0,14,5,2] [] Required := by
  refine collision 0 4 8 10 28 ?_
  decide +kernel

theorem step121439 : Forces 17 181 17 [1,3,8,0,16,6,0,9,13,15,10,0,0,14,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step121440 : Forces 17 181 17 [1,3,8,0,0,6,16,9,13,15,10,0,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step151074 : Forces 17 181 18 [1,3,8,0,0,6,0,9,13,15,10,16,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e62678c41862083102),(4,p 0x42835841ab1ad51728e62278c41862083102),(12,p 0x42835839ab1ad51524e62278c41852082902),(8,p 0x109ad61320e61e58841842082102),(4,p 0x1ad6911ce61a2108),(2,p 0x6b5a1ce7162108)] ?_
  decide +kernel

theorem step151075 : Forces 17 181 18 [1,3,8,17,0,6,0,9,13,15,10,16,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step151076 : Forces 17 181 18 [1,3,8,0,17,6,0,9,13,15,10,16,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68739c2108)] ?_
  decide +kernel

theorem step151077 : Forces 17 181 18 [1,3,8,0,0,6,17,9,13,15,10,16,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step151078 : Forces 17 181 18 [1,3,8,0,0,6,0,9,13,15,10,16,17,14,5,2] [] Required := by
  refine collision 8 11 12 16 38 ?_
  decide +kernel

theorem step121441 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,15,10,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step151074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151075⟩, step151076⟩, True.intro⟩, step151077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121442 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,15,10,0,16,14,5,2] [] Required := by
  refine collision 7 10 12 16 37 ?_
  decide +kernel

theorem step96281 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,15,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step121437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121438⟩, step121439⟩, True.intro⟩, step121440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121441⟩, step121442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96282 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,0,10,15,0,14,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d59b314918a41728e62678c41862083102),(166,p 0x109ad6172d4914a41120e61a48841842082102),(167,p 0x74d6b0b94a49120e61a48841842082102)] ?_
  decide +kernel

theorem step121443 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,0,10,0,15,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c59b314918a41728e62678c41862083102),(4,p 0x10a0c59b314916a41728e62278c41862083102),(12,p 0x109cc59b314916a41524e62278c41852082902),(8,p 0xd98c5992d4914a41320e61e58841842082102),(4,p 0x64c62cb94a4911ce61a2108),(2,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step121444 : Forces 17 181 17 [1,3,8,16,0,6,0,9,13,0,10,0,15,14,5,2] [] Required := by
  refine priced 3 [(1,p 0x19318b2e5292447398314a)] ?_
  decide +kernel

theorem step121445 : Forces 17 181 17 [1,3,8,0,16,6,0,9,13,0,10,0,15,14,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step121446 : Forces 17 181 17 [1,3,8,0,0,6,16,9,13,0,10,0,15,14,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step121447 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,16,10,0,15,14,5,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step121448 : Forces 17 181 17 [1,3,8,0,0,6,0,9,13,0,10,16,15,14,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1b314918a41728e62678c41862083102),(333,p 0xb94a49120e61a48841842082102)] ?_
  decide +kernel

theorem step96283 : Forces 17 181 16 [1,3,8,0,0,6,0,9,13,0,10,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step121443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121444⟩, step121445⟩, True.intro⟩, step121446⟩, True.intro⟩, True.intro⟩, step121447⟩, True.intro⟩, step121448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77199 : Forces 17 181 15 [1,3,8,0,0,6,0,9,13,0,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step96277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96278⟩, step96279⟩, True.intro⟩, step96280⟩, True.intro⟩, True.intro⟩, step96281⟩, True.intro⟩, step96282⟩, step96283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60586 : Forces 17 181 14 [1,3,8,0,0,6,0,9,13,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step77192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77193⟩, step77194⟩, True.intro⟩, step77195⟩, True.intro⟩, True.intro⟩, step77196⟩, True.intro⟩, step77197⟩, step77198⟩, step77199⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
