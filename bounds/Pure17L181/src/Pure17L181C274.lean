import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77320 : Forces 17 181 15 [1,3,8,0,0,6,0,10,0,9,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step77321 : Forces 17 181 15 [1,3,8,14,0,6,0,10,0,9,0,0,13,0,5,2] [] Required := by
  refine priced 10002 [(575,p 0x8507350b66ad464b4a0a9473111ca40c51862883142),(689,p 0x10a0e69b64b5a8a94941120e61a2948),(230,p 0x839c6d92d6a2a5250448398314a)] ?_
  decide +kernel

theorem step77322 : Forces 17 181 15 [1,3,8,0,14,6,0,10,0,9,0,0,13,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x8507350c26ad464c4a0b94730939478c41862083102),(577,p 0x8507350ba6ad464b4a0a94730839478c41862083102),(962,p 0xf738c96b5894a439ce)] ?_
  decide +kernel

theorem step96501 : Forces 17 181 16 [1,3,8,0,0,6,14,10,0,9,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step96502 : Forces 17 181 16 [1,3,8,15,0,6,14,10,0,9,0,0,13,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x42839a85b356a325a5029271493111ca40c51862883142),(1177,p 0x84e734db25ad45494a0314a),(588,p 0x325ad6)] ?_
  decide +kernel

theorem step96503 : Forces 17 181 16 [1,3,8,0,15,6,14,10,0,9,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x42839a85d356a325a50292714930949478c41862083102),(715,p 0x10738c96b5894a42108),(714,p 0x739c64b5ac4a52)] ?_
  decide +kernel

theorem step96504 : Forces 17 181 16 [1,3,8,0,0,6,14,10,15,9,0,0,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step96505 : Forces 17 181 16 [1,3,8,0,0,6,14,10,0,9,15,0,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step121713 : Forces 17 181 17 [1,3,8,0,0,6,14,10,0,9,0,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step121714 : Forces 17 181 17 [1,3,8,16,0,6,14,10,0,9,0,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step121715 : Forces 17 181 17 [1,3,8,0,16,6,14,10,0,9,0,15,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938949878c41862083102),(2308,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step121716 : Forces 17 181 17 [1,3,8,0,0,6,14,10,16,9,0,15,13,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x85073483986cd5a862d22d682268c41862083102),(1000,p 0x42739a64b5a86922106)] ?_
  decide +kernel

theorem step151199 : Forces 17 181 18 [1,3,8,0,0,6,14,10,0,9,16,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151200 : Forces 17 181 18 [1,3,8,17,0,6,14,10,0,9,16,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step151201 : Forces 17 181 18 [1,3,8,0,17,6,14,10,0,9,16,15,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc1ce5992d2814938a49868c41862083102),(834,p 0xe7384a52)] ?_
  decide +kernel

theorem step170740 : Forces 17 181 19 [1,3,8,0,0,6,14,10,17,9,16,15,13,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step170741 : Forces 17 181 19 [1,3,8,18,0,6,14,10,17,9,16,15,13,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step170742 : Forces 17 181 19 [1,3,8,0,18,6,14,10,17,9,16,15,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step170743 : Forces 17 181 19 [1,3,8,0,0,6,14,10,17,9,16,15,13,18,5,2] [] Required := by
  refine collision 9 11 13 16 25 ?_
  decide +kernel

theorem step151202 : Forces 17 181 18 [1,3,8,0,0,6,14,10,17,9,16,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step170740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170741⟩, step170742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151203 : Forces 17 181 18 [1,3,8,0,0,6,14,10,0,9,16,15,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step121717 : Forces 17 181 17 [1,3,8,0,0,6,14,10,0,9,16,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step151199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151200⟩, step151201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121718 : Forces 17 181 17 [1,3,8,0,0,6,14,10,0,9,0,15,13,16,5,2] [] Required := by
  refine priced 9999 [(588,p 0x3a6ad464b4a0524e29262278c41862083102),(1177,p 0x325ad45494a06922106)] ?_
  decide +kernel

theorem step96506 : Forces 17 181 16 [1,3,8,0,0,6,14,10,0,9,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step121713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121714⟩, step121715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121716⟩, True.intro⟩, step121717⟩, True.intro⟩, True.intro⟩, step121718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96507 : Forces 17 181 16 [1,3,8,0,0,6,14,10,0,9,0,0,13,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step77323 : Forces 17 181 15 [1,3,8,0,0,6,14,10,0,9,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step96501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96502⟩, step96503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96504⟩, True.intro⟩, step96505⟩, step96506⟩, True.intro⟩, step96507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77324 : Forces 17 181 15 [1,3,8,0,0,6,0,10,14,9,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x8507350ba6ad4316916b41528e62268c41862083102),(555,p 0x8507350b66ad4316916b41528e62268c41852082902),(278,p 0x2141cd36c96b51120e61a48841842082102),(556,p 0xe738c96b58739c294a)] ?_
  decide +kernel

theorem step96508 : Forces 17 181 16 [1,3,8,0,0,6,0,10,0,9,14,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step96509 : Forces 17 181 16 [1,3,8,15,0,6,0,10,0,9,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step96510 : Forces 17 181 16 [1,3,8,0,15,6,0,10,0,9,14,0,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42839a84e62c6b1464b4a0a94730839478c41862083102),(1539,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step121719 : Forces 17 181 17 [1,3,8,0,0,6,15,10,0,9,14,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step121720 : Forces 17 181 17 [1,3,8,16,0,6,15,10,0,9,14,0,13,0,5,2] [] Required := by
  refine priced 10001 [(116,p 0x2141cd428316358a3662502d2716931320a41051872883942),(175,p 0x2141cd428316358a3662502d2716931320a40e51872883942),(116,p 0x2141cd428316358a325a502d2714931320a40e51872883942),(1279,p 0x2139cd3663165494a0314a)] ?_
  decide +kernel

theorem step121721 : Forces 17 181 17 [1,3,8,0,16,6,15,10,0,9,14,0,13,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0e6a1398b1ac5192d2814938a49878c41862083102),(370,p 0x41ce18c6094a42108),(1482,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step121722 : Forces 17 181 17 [1,3,8,0,0,6,15,10,16,9,14,0,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step151204 : Forces 17 181 18 [1,3,8,0,0,6,15,10,0,9,14,16,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151205 : Forces 17 181 18 [1,3,8,17,0,6,15,10,0,9,14,16,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step151206 : Forces 17 181 18 [1,3,8,0,17,6,15,10,0,9,14,16,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step170744 : Forces 17 181 19 [1,3,8,0,0,6,15,10,17,9,14,16,13,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step170745 : Forces 17 181 19 [1,3,8,18,0,6,15,10,17,9,14,16,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step170746 : Forces 17 181 19 [1,3,8,0,18,6,15,10,17,9,14,16,13,0,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step170747 : Forces 17 181 19 [1,3,8,0,0,6,15,10,17,9,14,16,13,18,5,2] [] Required := by
  refine collision 6 8 13 16 25 ?_
  decide +kernel

theorem step151207 : Forces 17 181 18 [1,3,8,0,0,6,15,10,17,9,14,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step170744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170745⟩, step170746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151208 : Forces 17 181 18 [1,3,8,0,0,6,15,10,0,9,14,16,13,17,5,2] [] Required := by
  refine collision 10 12 12 14 30 ?_
  decide +kernel

theorem step121723 : Forces 17 181 17 [1,3,8,0,0,6,15,10,0,9,14,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step151204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151205⟩, step151206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121724 : Forces 17 181 17 [1,3,8,0,0,6,15,10,0,9,14,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96511 : Forces 17 181 16 [1,3,8,0,0,6,15,10,0,9,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step121719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121720⟩, step121721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121722⟩, True.intro⟩, True.intro⟩, step121723⟩, True.intro⟩, step121724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121725 : Forces 17 181 17 [1,3,8,0,0,6,0,10,15,9,14,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step121726 : Forces 17 181 17 [1,3,8,16,0,6,0,10,15,9,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step121727 : Forces 17 181 17 [1,3,8,0,16,6,0,10,15,9,14,0,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(834,p 0x1ce70c63039ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step121728 : Forces 17 181 17 [1,3,8,0,0,6,16,10,15,9,14,0,13,0,5,2] [] Required := by
  refine priced 10001 [(513,p 0x42839a84d62c6b1431892268c41862083102),(769,p 0x2141cd366316318a1e58841842082102),(769,p 0x1ce70c630294a)] ?_
  decide +kernel

theorem step151209 : Forces 17 181 18 [1,3,8,0,0,6,0,10,15,9,14,16,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59728e62678c41862083102),(4,p 0x42839a41cc20e59728e62278c41862083102),(12,p 0x42839a41cc1ce59524e62278c41852082902),(8,p 0x10a0e69320e61e58841842082102),(4,p 0x20e7111ce61a2108),(2,p 0x839c1ce7162108)] ?_
  decide +kernel

theorem step151210 : Forces 17 181 18 [1,3,8,17,0,6,0,10,15,9,14,16,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step151211 : Forces 17 181 18 [1,3,8,0,17,6,0,10,15,9,14,16,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151212 : Forces 17 181 18 [1,3,8,0,0,6,17,10,15,9,14,16,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step151213 : Forces 17 181 18 [1,3,8,0,0,6,0,10,15,9,14,16,13,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step121729 : Forces 17 181 17 [1,3,8,0,0,6,0,10,15,9,14,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step151209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151210⟩, step151211⟩, True.intro⟩, step151212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121730 : Forces 17 181 17 [1,3,8,0,0,6,0,10,15,9,14,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96512 : Forces 17 181 16 [1,3,8,0,0,6,0,10,15,9,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step121725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121726⟩, step121727⟩, True.intro⟩, step121728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121729⟩, True.intro⟩, step121730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121731 : Forces 17 181 17 [1,3,8,0,0,6,0,10,0,9,14,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step121732 : Forces 17 181 17 [1,3,8,16,0,6,0,10,0,9,14,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step121733 : Forces 17 181 17 [1,3,8,0,16,6,0,10,0,9,14,15,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step151214 : Forces 17 181 18 [1,3,8,0,0,6,16,10,0,9,14,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151215 : Forces 17 181 18 [1,3,8,17,0,6,16,10,0,9,14,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step151216 : Forces 17 181 18 [1,3,8,0,17,6,16,10,0,9,14,15,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151217 : Forces 17 181 18 [1,3,8,0,0,6,16,10,17,9,14,15,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step151218 : Forces 17 181 18 [1,3,8,0,0,6,16,10,0,9,14,15,13,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step121734 : Forces 17 181 17 [1,3,8,0,0,6,16,10,0,9,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step151214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151215⟩, step151216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151219 : Forces 17 181 18 [1,3,8,0,0,6,0,10,16,9,14,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59728e62678c41862083102),(4,p 0x42839a41cc20e59728e62278c41862083102),(12,p 0x42839a41cc1ce59524e62278c41852082902),(8,p 0x10a0e69320e61e58841842082102),(4,p 0x20e7111ce61a2108),(2,p 0x839c1ce7162108)] ?_
  decide +kernel

theorem step151220 : Forces 17 181 18 [1,3,8,17,0,6,0,10,16,9,14,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step151221 : Forces 17 181 18 [1,3,8,0,17,6,0,10,16,9,14,15,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151222 : Forces 17 181 18 [1,3,8,0,0,6,17,10,16,9,14,15,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step151223 : Forces 17 181 18 [1,3,8,0,0,6,0,10,16,9,14,15,13,17,5,2] [] Required := by
  refine collision 7 10 12 15 35 ?_
  decide +kernel

theorem step121735 : Forces 17 181 17 [1,3,8,0,0,6,0,10,16,9,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step151219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151220⟩, step151221⟩, True.intro⟩, step151222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121736 : Forces 17 181 17 [1,3,8,0,0,6,0,10,0,9,14,15,13,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96513 : Forces 17 181 16 [1,3,8,0,0,6,0,10,0,9,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step121731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121732⟩, step121733⟩, True.intro⟩, step121734⟩, True.intro⟩, step121735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121737 : Forces 17 181 17 [1,3,8,0,0,6,0,10,0,9,14,0,13,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step121738 : Forces 17 181 17 [1,3,8,16,0,6,0,10,0,9,14,0,13,15,5,2] [] Required := by
  refine collision 0 4 12 14 28 ?_
  decide +kernel

theorem step121739 : Forces 17 181 17 [1,3,8,0,16,6,0,10,0,9,14,0,13,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step121740 : Forces 17 181 17 [1,3,8,0,0,6,16,10,0,9,14,0,13,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step121741 : Forces 17 181 17 [1,3,8,0,0,6,0,10,16,9,14,0,13,15,5,2] [] Required := by
  refine collision 7 10 12 16 35 ?_
  decide +kernel

theorem step151224 : Forces 17 181 18 [1,3,8,0,0,6,0,10,0,9,14,16,13,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step151225 : Forces 17 181 18 [1,3,8,17,0,6,0,10,0,9,14,16,13,15,5,2] [] Required := by
  refine collision 1 4 12 14 28 ?_
  decide +kernel

theorem step151226 : Forces 17 181 18 [1,3,8,0,17,6,0,10,0,9,14,16,13,15,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151227 : Forces 17 181 18 [1,3,8,0,0,6,17,10,0,9,14,16,13,15,5,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step151228 : Forces 17 181 18 [1,3,8,0,0,6,0,10,17,9,14,16,13,15,5,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a48841842082102)] ?_
  decide +kernel

theorem step121742 : Forces 17 181 17 [1,3,8,0,0,6,0,10,0,9,14,16,13,15,5,2] [] Required := by
  refine splitGap ?_ step151224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151225⟩, step151226⟩, True.intro⟩, step151227⟩, True.intro⟩, step151228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96514 : Forces 17 181 16 [1,3,8,0,0,6,0,10,0,9,14,0,13,15,5,2] [] Required := by
  refine splitGap ?_ step121737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121738⟩, step121739⟩, True.intro⟩, step121740⟩, True.intro⟩, step121741⟩, True.intro⟩, True.intro⟩, step121742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77325 : Forces 17 181 15 [1,3,8,0,0,6,0,10,0,9,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step96508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96509⟩, step96510⟩, True.intro⟩, step96511⟩, True.intro⟩, step96512⟩, True.intro⟩, True.intro⟩, step96513⟩, True.intro⟩, step96514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96515 : Forces 17 181 16 [1,3,8,0,0,6,0,10,0,9,0,14,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step96516 : Forces 17 181 16 [1,3,8,15,0,6,0,10,0,9,0,14,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step96517 : Forces 17 181 16 [1,3,8,0,15,6,0,10,0,9,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(834,p 0x39ce16b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step121743 : Forces 17 181 17 [1,3,8,0,0,6,15,10,0,9,0,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step121744 : Forces 17 181 17 [1,3,8,16,0,6,15,10,0,9,0,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step121745 : Forces 17 181 17 [1,3,8,0,16,6,15,10,0,9,0,14,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938949878c41862083102),(2308,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step121746 : Forces 17 181 17 [1,3,8,0,0,6,15,10,16,9,0,14,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step121747 : Forces 17 181 17 [1,3,8,0,0,6,15,10,0,9,16,14,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step121748 : Forces 17 181 17 [1,3,8,0,0,6,15,10,0,9,0,14,13,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step96518 : Forces 17 181 16 [1,3,8,0,0,6,15,10,0,9,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step121743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121744⟩, step121745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121746⟩, True.intro⟩, step121747⟩, True.intro⟩, True.intro⟩, step121748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96519 : Forces 17 181 16 [1,3,8,0,0,6,0,10,15,9,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad4316916b41528e62268c41862083102),(1667,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step121749 : Forces 17 181 17 [1,3,8,0,0,6,0,10,0,9,15,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step121750 : Forces 17 181 17 [1,3,8,16,0,6,0,10,0,9,15,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step121751 : Forces 17 181 17 [1,3,8,0,16,6,0,10,0,9,15,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step151229 : Forces 17 181 18 [1,3,8,0,0,6,16,10,0,9,15,14,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151230 : Forces 17 181 18 [1,3,8,17,0,6,16,10,0,9,15,14,13,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step151231 : Forces 17 181 18 [1,3,8,0,17,6,16,10,0,9,15,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc1ce5992d2814938a49868c41862083102),(834,p 0xe7384a52)] ?_
  decide +kernel

theorem step151232 : Forces 17 181 18 [1,3,8,0,0,6,16,10,17,9,15,14,13,0,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step151233 : Forces 17 181 18 [1,3,8,0,0,6,16,10,0,9,15,14,13,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step121752 : Forces 17 181 17 [1,3,8,0,0,6,16,10,0,9,15,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step151229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151230⟩, step151231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121753 : Forces 17 181 17 [1,3,8,0,0,6,0,10,16,9,15,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc1ce59528e62268c41862083102),(1667,p 0xe73839ce)] ?_
  decide +kernel

theorem step121754 : Forces 17 181 17 [1,3,8,0,0,6,0,10,0,9,15,14,13,16,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step96520 : Forces 17 181 16 [1,3,8,0,0,6,0,10,0,9,15,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step121749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121750⟩, step121751⟩, True.intro⟩, step121752⟩, True.intro⟩, step121753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96521 : Forces 17 181 16 [1,3,8,0,0,6,0,10,0,9,0,14,13,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x74d5a8c96941528e62268c41862083102),(1,p 0x64c5a8a94941120e61a48841842082102),(1,p 0x2d6b12948739c294a),(1,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step77326 : Forces 17 181 15 [1,3,8,0,0,6,0,10,0,9,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step96515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96516⟩, step96517⟩, True.intro⟩, step96518⟩, True.intro⟩, step96519⟩, True.intro⟩, step96520⟩, True.intro⟩, True.intro⟩, step96521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77327 : Forces 17 181 15 [1,3,8,0,0,6,0,10,0,9,0,0,13,14,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2174d5a8c96941524e62268c41862083102),(555,p 0x1b64b5a8a94941120e61a48841842082102),(556,p 0x6d92d6a2a4a504483986922106),(555,p 0x192d6b12948739c314a)] ?_
  decide +kernel

theorem step60634 : Forces 17 181 14 [1,3,8,0,0,6,0,10,0,9,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step77320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77321⟩, step77322⟩, True.intro⟩, step77323⟩, True.intro⟩, step77324⟩, True.intro⟩, step77325⟩, step77326⟩, True.intro⟩, step77327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60635 : Forces 17 181 14 [1,3,8,0,0,6,0,10,0,9,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step60636 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,9,0,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2186184d5a862d265728e62678c41862083102),(4,p 0x2186184d5a862d25d728e62278c41862083102),(12,p 0x2186174d5a862d25d524e62278c41852082902),(8,p 0x2185b64c5a85ad255320e61e58841842082102),(4,p 0x10b6cb25ad44511ce61a2108),(2,p 0x10b6c96b5911ce7162108)] ?_
  decide +kernel

theorem step60637 : Forces 17 181 14 [1,3,8,13,0,6,0,0,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10c30b66ad431692ea9473111ca40c51862883142),(1905,p 0x42db6b96b5133c7398314a),(952,p 0x6cc6304210)] ?_
  decide +kernel

theorem step60638 : Forces 17 181 14 [1,3,8,0,13,6,0,0,10,9,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step60639 : Forces 17 181 14 [1,3,8,0,0,6,13,0,10,9,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step60640 : Forces 17 181 14 [1,3,8,0,0,6,0,13,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10c30ba6ad4316918b41528e62268c41862083102),(588,p 0x8616d9316a16b49320e61e58841842082102),(589,p 0xeb6c96b58739c294a)] ?_
  decide +kernel

theorem step60641 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,9,13,0,0,0,5,2] [] Required := by
  refine priced 10004 [(377,p 0x10c309ec58d6286b1265728e62278c41862083102),(290,p 0x10c309cc58d6286b125d728e62278c41862083102),(58,p 0x8616cd62c631455320e61e58841842082102),(87,p 0x430b663165511ce61a48841842082102),(231,p 0x10b663184cf1ce61a2108),(464,p 0x10b6631844f1ce6162108)] ?_
  decide +kernel

theorem step77328 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,9,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step77329 : Forces 17 181 15 [1,3,8,14,0,6,0,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step77330 : Forces 17 181 15 [1,3,8,0,14,6,0,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 10004 [(88,p 0x86141ac426ad4356932b94730939478e41872083902),(438,p 0x86141ac426ad4316932b94730939478c41862083102),(88,p 0x86141ac426ad4316932a94730939478c41862083102),(88,p 0x86141ac366ad431692ea92730839478c41862083102),(351,p 0x2135ad16b5913c73982108),(263,p 0x84d6b45ad644739c2108)] ?_
  decide +kernel

theorem step96522 : Forces 17 181 16 [1,3,8,0,0,6,14,0,10,9,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step96523 : Forces 17 181 16 [1,3,8,15,0,6,14,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1111,p 0x85b35ac325ad44c841c314a),(555,p 0x2135ad16b588420294a)] ?_
  decide +kernel

theorem step96524 : Forces 17 181 16 [1,3,8,0,15,6,14,0,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x430a0d621356a18b4992d0714830941478e41862083102),(232,p 0x430a0d621356a18b4992d0714830941478c41862083102),(233,p 0x430a0d61d356a18b497290714830941478c41862083102),(697,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step96525 : Forces 17 181 16 [1,3,8,0,0,6,14,15,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x218506b0e9ab50d5a462d02d672678c41862083102),(527,p 0x86135ac3262d42d691e58841842082102),(526,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step96526 : Forces 17 181 16 [1,3,8,0,0,6,14,0,10,9,15,13,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d60e6ac6b5435a9325a0e29062278c41862083102),(3,p 0x3e6b5a2108162108)] ?_
  decide +kernel

theorem step121755 : Forces 17 181 17 [1,3,8,0,0,6,14,0,10,9,0,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step121756 : Forces 17 181 17 [1,3,8,16,0,6,14,0,10,9,0,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step121757 : Forces 17 181 17 [1,3,8,0,16,6,14,0,10,9,0,13,15,0,5,2] [] Required := by
  refine priced 9998 [(588,p 0x2141cd20e61b356a18b497290714830841478c41862083102),(2353,p 0x3dce16b5884202108)] ?_
  decide +kernel

theorem step121758 : Forces 17 181 17 [1,3,8,0,0,6,14,16,10,9,0,13,15,0,5,2] [] Required := by
  refine priced 10001 [(513,p 0x85073483986cd5a862d22d682268c41862083102),(769,p 0x2141cd3262d42d691e58841842082102),(769,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step151234 : Forces 17 181 18 [1,3,8,0,0,6,14,0,10,9,16,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step151235 : Forces 17 181 18 [1,3,8,17,0,6,14,0,10,9,16,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step151236 : Forces 17 181 18 [1,3,8,0,17,6,14,0,10,9,16,13,15,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42839a41cc20e5992d0714830941478c41862083102),(371,p 0x42839a41cc20e5972d0714830841478c41862083102),(370,p 0x20e7084202108)] ?_
  decide +kernel

theorem step170748 : Forces 17 181 19 [1,3,8,0,0,6,14,17,10,9,16,13,15,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step170749 : Forces 17 181 19 [1,3,8,18,0,6,14,17,10,9,16,13,15,0,5,2] [] Required := by
  refine collision 1 4 10 12 29 ?_
  decide +kernel

theorem step170750 : Forces 17 181 19 [1,3,8,0,18,6,14,17,10,9,16,13,15,0,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step170751 : Forces 17 181 19 [1,3,8,0,0,6,14,17,10,9,16,13,15,18,5,2] [] Required := by
  refine collision 9 11 13 16 25 ?_
  decide +kernel

theorem step151237 : Forces 17 181 18 [1,3,8,0,0,6,14,17,10,9,16,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step170748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170749⟩, step170750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151238 : Forces 17 181 18 [1,3,8,0,0,6,14,0,10,9,16,13,15,17,5,2] [] Required := by
  refine priced 1 [(1,p 0x2108162108)] ?_
  decide +kernel

theorem step121759 : Forces 17 181 17 [1,3,8,0,0,6,14,0,10,9,16,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step151234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151235⟩, step151236⟩, True.intro⟩, True.intro⟩, step151237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121760 : Forces 17 181 17 [1,3,8,0,0,6,14,0,10,9,0,13,15,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step96527 : Forces 17 181 16 [1,3,8,0,0,6,14,0,10,9,0,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step121755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121756⟩, step121757⟩, True.intro⟩, True.intro⟩, step121758⟩, True.intro⟩, True.intro⟩, step121759⟩, True.intro⟩, True.intro⟩, step121760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96528 : Forces 17 181 16 [1,3,8,0,0,6,14,0,10,9,0,13,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step77331 : Forces 17 181 15 [1,3,8,0,0,6,14,0,10,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step96522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96523⟩, step96524⟩, True.intro⟩, True.intro⟩, step96525⟩, True.intro⟩, True.intro⟩, step96526⟩, True.intro⟩, step96527⟩, step96528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77332 : Forces 17 181 15 [1,3,8,0,0,6,0,14,10,9,0,13,0,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x86141ac426ad4356918b41728e62678c41862083102),(385,p 0x86141ac3a6ad4316916b41528e62268c41862083102),(458,p 0x4309ad619316a16b49320e61e58841842082102),(73,p 0x216cd6b0c96b5111ce61a2108),(96,p 0x216cd6b0b96b50f1ce61a2108),(72,p 0x84d6b4b96b50f1ce61a2108),(24,p 0x2135ad2e5ad41ce7162108)] ?_
  decide +kernel

theorem step77333 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,9,14,13,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x86141ac20d58d6a86b5265728e62278c41862083102),(666,p 0x109ad6933c73986922106)] ?_
  decide +kernel

theorem step96529 : Forces 17 181 16 [1,3,8,0,0,6,0,0,10,9,0,13,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a862d265728e62678c41862083102),(4,p 0x850734839884d5a862d25d728e62278c41862083102),(12,p 0x850734839874d5a862d25d524e62278c41852082902),(8,p 0x42839a64c5a85ad255320e61e58841842082102),(4,p 0x41ce325ad44511ce61a2108),(2,p 0x41ce16b5911ce7162108)] ?_
  decide +kernel

theorem step96530 : Forces 17 181 16 [1,3,8,15,0,6,0,0,10,9,0,13,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step96531 : Forces 17 181 16 [1,3,8,0,15,6,0,0,10,9,0,13,14,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42839a41cc3a6ad435692ea94730839478c41862083102),(370,p 0x107385ad644739c2108),(1482,p 0x739c2d6b2239ce)] ?_
  decide +kernel

theorem step121761 : Forces 17 181 17 [1,3,8,0,0,6,15,0,10,9,0,13,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step121762 : Forces 17 181 17 [1,3,8,16,0,6,15,0,10,9,0,13,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step121763 : Forces 17 181 17 [1,3,8,0,16,6,15,0,10,9,0,13,14,0,5,2] [] Required := by
  refine priced 9998 [(588,p 0x2141cd20e61b356a18b497290714830841478c41862083102),(2353,p 0x3dce16b5884202108)] ?_
  decide +kernel

theorem step121764 : Forces 17 181 17 [1,3,8,0,0,6,15,16,10,9,0,13,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839874d5a862d22d682268c41862083102),(1667,p 0xe7385ad6)] ?_
  decide +kernel

theorem step151239 : Forces 17 181 18 [1,3,8,0,0,6,15,0,10,9,16,13,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step151240 : Forces 17 181 18 [1,3,8,17,0,6,15,0,10,9,16,13,14,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step151241 : Forces 17 181 18 [1,3,8,0,17,6,15,0,10,9,16,13,14,0,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step151242 : Forces 17 181 18 [1,3,8,0,0,6,15,17,10,9,16,13,14,0,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step151243 : Forces 17 181 18 [1,3,8,0,0,6,15,0,10,9,16,13,14,17,5,2] [] Required := by
  refine collision 9 12 12 16 38 ?_
  decide +kernel

theorem step121765 : Forces 17 181 17 [1,3,8,0,0,6,15,0,10,9,16,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step151239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151240⟩, step151241⟩, True.intro⟩, True.intro⟩, step151242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121766 : Forces 17 181 17 [1,3,8,0,0,6,15,0,10,9,0,13,14,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step96532 : Forces 17 181 16 [1,3,8,0,0,6,15,0,10,9,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step121761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121762⟩, step121763⟩, True.intro⟩, True.intro⟩, step121764⟩, True.intro⟩, True.intro⟩, step121765⟩, True.intro⟩, True.intro⟩, step121766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96533 : Forces 17 181 16 [1,3,8,0,0,6,0,15,10,9,0,13,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad4316916b41528e62268c41862083102),(1667,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step96534 : Forces 17 181 16 [1,3,8,0,0,6,0,0,10,9,15,13,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c739465728e62278c41862083102)] ?_
  decide +kernel

theorem step96535 : Forces 17 181 16 [1,3,8,0,0,6,0,0,10,9,0,13,14,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step77334 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,9,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step96529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96530⟩, step96531⟩, True.intro⟩, step96532⟩, step96533⟩, True.intro⟩, True.intro⟩, step96534⟩, True.intro⟩, True.intro⟩, step96535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77335 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,9,0,13,0,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step60642 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,9,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step77328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77329⟩, step77330⟩, True.intro⟩, step77331⟩, step77332⟩, True.intro⟩, True.intro⟩, step77333⟩, True.intro⟩, step77334⟩, step77335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77336 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,9,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a862d265728e62678c41862083102),(4,p 0x10a0e6a184d5a862d25d728e62278c41862083102),(12,p 0x10a0e6a174d5a862d25d524e62278c41852082902),(8,p 0x10a0e69b64c5a85ad255320e61e58841842082102),(4,p 0x10738cb25ad44511ce61a2108),(2,p 0x10738c96b5911ce7162108)] ?_
  decide +kernel

theorem step77337 : Forces 17 181 15 [1,3,8,14,0,6,0,0,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x8507350b66ad431692ea92730f18a40c51862883142),(1,p 0x2139cd36c96b5133c7398314a)] ?_
  decide +kernel

theorem step77338 : Forces 17 181 15 [1,3,8,0,14,6,0,0,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x8507350be6ad435692ea94730939478c41862083102),(715,p 0x10738c96b5933c73982108)] ?_
  decide +kernel

theorem step77339 : Forces 17 181 15 [1,3,8,0,0,6,14,0,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x8507350ba6ad435692e520e29062278c41862083102),(527,p 0x850734db262d42d692a4a0e21061e58841842082102),(526,p 0x3dce325ad62108162108),(526,p 0xe738c96b588420294a),(527,p 0x325ad6)] ?_
  decide +kernel

theorem step77340 : Forces 17 181 15 [1,3,8,0,0,6,0,14,10,9,0,0,13,0,5,2] [] Required := by
  refine priced 10001 [(176,p 0x8507350c26ad4356918b41728e62678c41862083102),(471,p 0x8507350ba6ad4316916b41528e62268c41862083102),(177,p 0x42839a6d9316a16b49320e61e58841842082102),(235,p 0x42839a6d9316a16b49320e61e48841842082102),(59,p 0x42839a6d92d6a16b4911ce61a48841842082102),(353,p 0xe738c96b58739c294a)] ?_
  decide +kernel

theorem step77341 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,9,14,0,13,0,5,2] [] Required := by
  refine priced 10000 [(210,p 0x8507350a0c58d6286b1265728e62678c41862083102),(349,p 0x85073509cc58d6286b125d528e62278c41862083102),(420,p 0x42839a6cd62c631455320e61e58841842082102),(70,p 0x2141cd3663165511ce61a48841842082102),(70,p 0x1073863184cf1ce61a2108),(280,p 0x10738631844f1ce61a2108)] ?_
  decide +kernel

theorem step96536 : Forces 17 181 16 [1,3,8,0,0,6,0,0,10,9,0,14,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a862d265728e62678c41862083102),(4,p 0x850734839884d5a862d25d728e62278c41862083102),(12,p 0x850734839874d5a862d25d524e62278c41852082902),(8,p 0x42839a64c5a85ad255320e61e58841842082102),(4,p 0x41ce325ad44511ce61a2108),(2,p 0x41ce16b5911ce7162108)] ?_
  decide +kernel

theorem step96537 : Forces 17 181 16 [1,3,8,15,0,6,0,0,10,9,0,14,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step96538 : Forces 17 181 16 [1,3,8,0,15,6,0,0,10,9,0,14,13,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42839a41cc3a6ad435692ea94730839478c41862083102),(370,p 0x107385ad644739c2108),(1482,p 0x739c2d6b2239ce)] ?_
  decide +kernel

theorem step121767 : Forces 17 181 17 [1,3,8,0,0,6,15,0,10,9,0,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step121768 : Forces 17 181 17 [1,3,8,16,0,6,15,0,10,9,0,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step121769 : Forces 17 181 17 [1,3,8,0,16,6,15,0,10,9,0,14,13,0,5,2] [] Required := by
  refine priced 9998 [(588,p 0x2141cd20e61b356a18b497290714830841478c41862083102),(2353,p 0x3dce16b5884202108)] ?_
  decide +kernel

theorem step121770 : Forces 17 181 17 [1,3,8,0,0,6,15,16,10,9,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839874d5a862d22d682268c41862083102),(1667,p 0xe7385ad6)] ?_
  decide +kernel

theorem step151244 : Forces 17 181 18 [1,3,8,0,0,6,15,0,10,9,16,14,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step151245 : Forces 17 181 18 [1,3,8,17,0,6,15,0,10,9,16,14,13,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step151246 : Forces 17 181 18 [1,3,8,0,17,6,15,0,10,9,16,14,13,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42839a41cc20e5992d0714830941478c41862083102),(371,p 0x42839a41cc20e5972d0714830841478c41862083102),(370,p 0x20e7084202108)] ?_
  decide +kernel

theorem step151247 : Forces 17 181 18 [1,3,8,0,0,6,15,17,10,9,16,14,13,0,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step151248 : Forces 17 181 18 [1,3,8,0,0,6,15,0,10,9,16,14,13,17,5,2] [] Required := by
  refine collision 8 11 12 15 35 ?_
  decide +kernel

theorem step121771 : Forces 17 181 17 [1,3,8,0,0,6,15,0,10,9,16,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step151244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151245⟩, step151246⟩, True.intro⟩, True.intro⟩, step151247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121772 : Forces 17 181 17 [1,3,8,0,0,6,15,0,10,9,0,14,13,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step96539 : Forces 17 181 16 [1,3,8,0,0,6,15,0,10,9,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step121767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121768⟩, step121769⟩, True.intro⟩, True.intro⟩, step121770⟩, True.intro⟩, True.intro⟩, step121771⟩, True.intro⟩, True.intro⟩, step121772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96540 : Forces 17 181 16 [1,3,8,0,0,6,0,15,10,9,0,14,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad4316916b41528e62268c41862083102),(1667,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step96541 : Forces 17 181 16 [1,3,8,0,0,6,0,0,10,9,15,14,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c739465728e62278c41862083102)] ?_
  decide +kernel

theorem step96542 : Forces 17 181 16 [1,3,8,0,0,6,0,0,10,9,0,14,13,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step77342 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,9,0,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step96536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96537⟩, step96538⟩, True.intro⟩, step96539⟩, step96540⟩, True.intro⟩, True.intro⟩, step96541⟩, True.intro⟩, True.intro⟩, step96542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77343 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,9,0,0,13,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step60643 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,9,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step77336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77337⟩, step77338⟩, True.intro⟩, step77339⟩, step77340⟩, True.intro⟩, True.intro⟩, step77341⟩, step77342⟩, True.intro⟩, step77343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60644 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,9,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5911ce7162108)] ?_
  decide +kernel

theorem step37674 : Forces 17 181 13 [1,3,8,0,0,6,0,0,10,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60637⟩, step60638⟩, True.intro⟩, step60639⟩, step60640⟩, True.intro⟩, True.intro⟩, step60641⟩, step60642⟩, step60643⟩, step60644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18812 : Forces 17 181 12 [1,3,8,0,0,6,0,0,10,9,0,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37674
  decide +kernel

theorem step7858 : Forces 17 181 11 [1,3,8,0,0,6,0,0,10,9,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18812
  decide +kernel

end Pure17L181
