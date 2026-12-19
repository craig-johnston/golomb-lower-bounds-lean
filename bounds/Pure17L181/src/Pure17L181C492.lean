import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80556 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,0,10,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b36c98941728e62678c41862083102),(4,p 0x10a0e6a1418b36c96941728e62278c41862083102),(12,p 0x10a0e6a1398b36c96941524e62278c41852082902),(8,p 0x10a0e69b318b32b94941320e61e58841842082102),(4,p 0x839c64c62cb9494911ce61a2108),(2,p 0x839c318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step80557 : Forces 17 181 15 [1,3,8,14,0,9,0,6,0,0,10,0,13,0,5,2] [] Required := by
  refine priced 10001 [(138,p 0x8507350a0c59b64c4a0a9273111ca40c51862883142),(158,p 0x85073509ac59b64b4a0a9273111ca40c51862883142),(139,p 0x85073509ac59b64b4a0a92731118a40c51862883142),(336,p 0x850734e9ac5995cb4a0990730d18a40a51852882942),(79,p 0x10a0e69b318b2ea94941120e61a2948),(948,p 0x839c6cc62cbaa4a50448398314a)] ?_
  decide +kernel

theorem step100582 : Forces 17 181 16 [1,3,8,0,14,9,0,6,0,0,10,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a0b94730939478c41862083102),(4,p 0x8507350a0c59b64b4a0b94730839478c41862083102),(12,p 0x85073509cc59b64b4a0a92730839478c41852082902),(8,p 0x850734d98c5995ca4a0990730739458841842082102),(4,p 0x20e719318b2e52524473982108),(2,p 0x20e70c630a92948739c2108)] ?_
  decide +kernel

theorem step100583 : Forces 17 181 16 [1,3,8,15,14,9,0,6,0,0,10,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step100584 : Forces 17 181 16 [1,3,8,0,14,9,15,6,0,0,10,0,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a85062cdb25a502d2714930949478c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step100585 : Forces 17 181 16 [1,3,8,0,14,9,0,6,15,0,10,0,13,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x42839a85062cd98a48c520b94730939478c41862083102),(208,p 0x42839a74d62cc96a48b520992730839468a41852082902),(209,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step126936 : Forces 17 181 17 [1,3,8,0,14,9,0,6,0,15,10,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step126937 : Forces 17 181 17 [1,3,8,16,14,9,0,6,0,15,10,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step126938 : Forces 17 181 17 [1,3,8,0,14,9,16,6,0,15,10,0,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step126939 : Forces 17 181 17 [1,3,8,0,14,9,0,6,16,15,10,0,13,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(208,p 0x850734e9ac58c628a92730839468a41852082902)] ?_
  decide +kernel

theorem step126940 : Forces 17 181 17 [1,3,8,0,14,9,0,6,0,15,10,16,13,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0e690730839664c4a0b94730939478c41862083102),(263,p 0x10a0e6907307b9664b4a0a92730839468c41862083102),(790,p 0xe73839ce)] ?_
  decide +kernel

theorem step126941 : Forces 17 181 17 [1,3,8,0,14,9,0,6,0,15,10,0,13,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step100586 : Forces 17 181 16 [1,3,8,0,14,9,0,6,0,15,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step126936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126937⟩, True.intro⟩, True.intro⟩, step126938⟩, True.intro⟩, step126939⟩, True.intro⟩, True.intro⟩, step126940⟩, True.intro⟩, step126941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100587 : Forces 17 181 16 [1,3,8,0,14,9,0,6,0,0,10,15,13,0,5,2] [] Required := by
  refine priced 9998 [(577,p 0x42839a41cc20e59b64c4a0b94730939478c41862083102),(192,p 0x42839a41cc20e59b64b4a0a92730839478c41862083102),(577,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step100588 : Forces 17 181 16 [1,3,8,0,14,9,0,6,0,0,10,0,13,15,5,2] [] Required := by
  refine priced 9997 [(833,p 0x109cc59b5cb4a0a92730839468c41862083102),(1667,p 0x63185494a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step80558 : Forces 17 181 15 [1,3,8,0,14,9,0,6,0,0,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step100582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100583⟩, True.intro⟩, True.intro⟩, step100584⟩, True.intro⟩, step100585⟩, step100586⟩, True.intro⟩, step100587⟩, True.intro⟩, step100588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100589 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,0,10,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a05a4e29262678c41862083102),(4,p 0x8507350a0c59b64b4a05a4e29262278c41862083102),(12,p 0x85073509cc59b64b4a0524e25262278c41852082902),(8,p 0x42839a6cc62ccae525025271e58841842082102),(4,p 0x10738c98c59729291a2108),(2,p 0x41ce18c6152529162108)] ?_
  decide +kernel

theorem step100590 : Forces 17 181 16 [1,3,8,15,0,9,14,6,0,0,10,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step126942 : Forces 17 181 17 [1,3,8,0,15,9,14,6,0,0,10,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cdb262502d2714930949478c41862083102),(4,p 0x2141cd4283166d92d2816938a49878c41862083102),(12,p 0x2141cd4273166d92d2814938949878c41852082902),(8,p 0x10a0e69b318b32b94940949c58841842082102),(4,p 0x41ce3263165ca4a42108),(2,p 0x1073863185494a42108)] ?_
  decide +kernel

theorem step126943 : Forces 17 181 17 [1,3,8,16,15,9,14,6,0,0,10,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step126944 : Forces 17 181 17 [1,3,8,0,15,9,14,6,16,0,10,0,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0e6a1418b3662922d4816a38a51878c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step154198 : Forces 17 181 18 [1,3,8,0,15,9,14,6,0,16,10,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154199 : Forces 17 181 18 [1,3,8,17,15,9,14,6,0,16,10,0,13,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step154200 : Forces 17 181 18 [1,3,8,0,15,9,14,6,17,16,10,0,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step154201 : Forces 17 181 18 [1,3,8,0,15,9,14,6,0,16,10,17,13,0,5,2] [] Required := by
  refine priced 41 [(1,p 0x850734839841cb3262502d2714930949488e41862083102),(1,p 0x850734839841cb3262502d2714930949478c41862083102),(1,p 0x850734839841cb325a502d2714930949478c41862083102)] ?_
  decide +kernel

theorem step154202 : Forces 17 181 18 [1,3,8,0,15,9,14,6,0,16,10,0,13,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step126945 : Forces 17 181 17 [1,3,8,0,15,9,14,6,0,16,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step154198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154200⟩, True.intro⟩, True.intro⟩, step154201⟩, True.intro⟩, step154202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126946 : Forces 17 181 17 [1,3,8,0,15,9,14,6,0,0,10,16,13,0,5,2] [] Required := by
  refine collision 5 8 11 13 29 ?_
  decide +kernel

theorem step126947 : Forces 17 181 17 [1,3,8,0,15,9,14,6,0,0,10,0,13,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100591 : Forces 17 181 16 [1,3,8,0,15,9,14,6,0,0,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step126942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126944⟩, step126945⟩, True.intro⟩, step126946⟩, True.intro⟩, step126947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100592 : Forces 17 181 16 [1,3,8,0,0,9,14,6,15,0,10,0,13,0,5,2] [] Required := by
  refine priced 10004 [(593,p 0x42839a85062cd98a48c5205a8e29462678c41862083102),(296,p 0x10a0e69b318b325a9229481e58841842082102),(148,p 0x850734d98c59729491a58841842082102),(74,p 0x107386318294a162108)] ?_
  decide +kernel

theorem step126948 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,15,10,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step126949 : Forces 17 181 17 [1,3,8,16,0,9,14,6,0,15,10,0,13,0,5,2] [] Required := by
  refine priced 9996 [(93,p 0x2141cd428316358a3662502d2716931320a41051882884142),(185,p 0x2141cd428316358a3662502d2716931320a41051872883942),(92,p 0x2141cd428316358a3262502d2716931320a41051872883942),(1389,p 0x2139cd3663165494a0314a)] ?_
  decide +kernel

theorem step126950 : Forces 17 181 17 [1,3,8,0,16,9,14,6,0,15,10,0,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step126951 : Forces 17 181 17 [1,3,8,0,0,9,14,6,16,15,10,0,13,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8507350a0c58d628631231882678c41862083102),(104,p 0x2141cd366b16318a2268a41852082902),(729,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step126952 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,15,10,16,13,0,5,2] [] Required := by
  refine collision 5 8 11 13 29 ?_
  decide +kernel

theorem step126953 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,15,10,0,13,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100593 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,15,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step126948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126949⟩, step126950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126951⟩, True.intro⟩, True.intro⟩, step126952⟩, True.intro⟩, step126953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126954 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,0,10,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59b64c4a05a4e29262678c41862083102),(4,p 0x42839a41cc20e59b64b4a05a4e29262278c41862083102),(12,p 0x42839a41cc1ce59b64b4a0524e25262278c41852082902),(8,p 0x850734cae525025271e58841842082102),(4,p 0x20e71729291a2108),(2,p 0x20e7152529162108)] ?_
  decide +kernel

theorem step126955 : Forces 17 181 17 [1,3,8,16,0,9,14,6,0,0,10,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step126956 : Forces 17 181 17 [1,3,8,0,16,9,14,6,0,0,10,15,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step126957 : Forces 17 181 17 [1,3,8,0,0,9,14,6,16,0,10,15,13,0,5,2] [] Required := by
  refine priced 10004 [(593,p 0x2141cd20e61072cd98a48c5205a8e29462678c41862083102),(296,p 0x2141cd325a9229481e58841842082102),(148,p 0x10a0e69729491a58841842082102),(74,p 0x839c294a162108)] ?_
  decide +kernel

theorem step154203 : Forces 17 181 18 [1,3,8,0,0,9,14,6,0,16,10,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154204 : Forces 17 181 18 [1,3,8,17,0,9,14,6,0,16,10,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step154205 : Forces 17 181 18 [1,3,8,0,17,9,14,6,0,16,10,15,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step154206 : Forces 17 181 18 [1,3,8,0,0,9,14,6,17,16,10,15,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step154207 : Forces 17 181 18 [1,3,8,0,0,9,14,6,0,16,10,15,13,17,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x1525281a48841842082102),(1666,p 0x5494a06922106)] ?_
  decide +kernel

theorem step126958 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,16,10,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step154203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154204⟩, step154205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126959 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,0,10,15,13,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100594 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,0,10,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step126954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126955⟩, step126956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126957⟩, step126958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100595 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,0,10,0,13,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step80559 : Forces 17 181 15 [1,3,8,0,0,9,14,6,0,0,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step100589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100590⟩, step100591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100592⟩, step100593⟩, True.intro⟩, step100594⟩, True.intro⟩, step100595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80560 : Forces 17 181 15 [1,3,8,0,0,9,0,6,14,0,10,0,13,0,5,2] [] Required := by
  refine priced 10000 [(645,p 0x8507350a0c59b314918a41728e62678c41862083102),(323,p 0x850734d98c5972d4914a41320e61a58841842082102)] ?_
  decide +kernel

theorem step100596 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,14,10,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100597 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,14,10,0,13,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step100598 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,14,10,0,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step100599 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,14,10,0,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step100600 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,14,10,0,13,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step126960 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,14,10,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step126961 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,14,10,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step126962 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,14,10,15,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step126963 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,14,10,15,13,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step126964 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,14,10,15,13,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x42839a41cc20e59728e62678c41862083102),(322,p 0x42839a41cc20e59728e62278c41862083102),(323,p 0x10a0e69320e61e58841842082102)] ?_
  decide +kernel

theorem step126965 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,14,10,15,13,16,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(277,p 0xa94941120e61a48841842082102),(556,p 0xa92941120e61a48841842082102),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step100601 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,14,10,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step126960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126961⟩, step126962⟩, True.intro⟩, step126963⟩, True.intro⟩, step126964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126966 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,14,10,0,13,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step126967 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,14,10,0,13,15,5,2] [] Required := by
  refine collision 0 4 12 14 28 ?_
  decide +kernel

theorem step154208 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,14,10,0,13,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154209 : Forces 17 181 18 [1,3,8,17,16,9,0,6,0,14,10,0,13,15,5,2] [] Required := by
  refine collision 3 5 12 15 33 ?_
  decide +kernel

theorem step154210 : Forces 17 181 18 [1,3,8,0,16,9,17,6,0,14,10,0,13,15,5,2] [] Required := by
  refine priced 4 [(1,p 0x3663165494a048841842082102),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step171627 : Forces 17 181 19 [1,3,8,0,16,9,0,6,17,14,10,0,13,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a18c48c620b94730939478c41862083102),(4,p 0x21418b1ac50c624b94730839478c41862083102),(12,p 0x21398b1ac50c624a92730839478c41852082902),(8,p 0xd98c58c628990730739458841842082102),(4,p 0x3263164473982108),(2,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step171628 : Forces 17 181 19 [1,3,8,18,16,9,0,6,17,14,10,0,13,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x428316358a18c48c620b94730939439c8),(4,p 0x21418b1ac50c624b94730839439c8),(12,p 0x21398b1ac50c624a92730839439c8),(8,p 0x6cc62c63144c839839ca),(4,p 0x19318b2239cc),(2,p 0xc63039ce)] ?_
  decide +kernel

theorem step171629 : Forces 17 181 19 [1,3,8,0,16,9,18,6,17,14,10,0,13,15,5,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step171630 : Forces 17 181 19 [1,3,8,0,16,9,0,6,17,14,10,18,13,15,5,2] [] Required := by
  refine collision 10 12 12 14 28 ?_
  decide +kernel

theorem step154211 : Forces 17 181 18 [1,3,8,0,16,9,0,6,17,14,10,0,13,15,5,2] [] Required := by
  refine splitGap ?_ step171627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171628⟩, True.intro⟩, True.intro⟩, step171629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154212 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,14,10,17,13,15,5,2] [] Required := by
  refine priced 9997 [(833,p 0x64b4a0a92730839468c41862083102),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step126968 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,14,10,0,13,15,5,2] [] Required := by
  refine splitGap ?_ step154208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154209⟩, True.intro⟩, True.intro⟩, step154210⟩, True.intro⟩, step154211⟩, True.intro⟩, True.intro⟩, step154212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126969 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,14,10,0,13,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step126970 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,14,10,0,13,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step126971 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,14,10,16,13,15,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(277,p 0xa94941120e61a48841842082102),(556,p 0xa92941120e61a48841842082102),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step100602 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,14,10,0,13,15,5,2] [] Required := by
  refine splitGap ?_ step126966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126967⟩, step126968⟩, True.intro⟩, step126969⟩, True.intro⟩, step126970⟩, True.intro⟩, True.intro⟩, step126971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80561 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,14,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step100596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100597⟩, step100598⟩, True.intro⟩, step100599⟩, True.intro⟩, step100600⟩, True.intro⟩, True.intro⟩, step100601⟩, True.intro⟩, step100602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100603 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,0,10,14,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839841cb36c98941728e62678c41862083102),(4,p 0x850734839841cb36c96941728e62278c41862083102),(12,p 0x850734839839cb36c96941524e62278c41852082902),(8,p 0x2141cd32b94941320e61e58841842082102),(4,p 0x10738b9494911ce61a2108),(2,p 0x41ce2a4a521ce7162108)] ?_
  decide +kernel

theorem step100604 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,0,10,14,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step100605 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,0,10,14,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step100606 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,0,10,14,13,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step100607 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,0,10,14,13,0,5,2] [] Required := by
  refine priced 10002 [(465,p 0x42839a41cc20e59b314918a41728e62678c41862083102),(233,p 0x42839a41cc20e59b314918a41524e62268c41862083102),(232,p 0x2141cd1ce6192d4914a41320e61a58841842082102)] ?_
  decide +kernel

theorem step126972 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,15,10,14,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step126973 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,15,10,14,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step126974 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,15,10,14,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step126975 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,15,10,14,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step126976 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,15,10,14,13,0,5,2] [] Required := by
  refine collision 7 10 10 13 37 ?_
  decide +kernel

theorem step126977 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,15,10,14,13,16,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(277,p 0xa94941120e61a48841842082102),(556,p 0xa92941120e61a48841842082102),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step100608 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,15,10,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step126972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126973⟩, step126974⟩, True.intro⟩, step126975⟩, True.intro⟩, step126976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100609 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,0,10,14,13,15,5,2] [] Required := by
  refine priced 9998 [(27,p 0x42d9a94192ce62689041872083902),(154,p 0x36c98941728e62678c41862083102),(401,p 0x36c96941524e62268c41852082902),(222,p 0x32b96941524e62268c41852082902),(120,p 0x32b94941320e61e58841842082102),(51,p 0x32a94941120e61a58841842082102),(212,p 0xba64a504483986922106),(34,p 0x14a50839c294a),(7,p 0x14a50739c294a),(229,p 0x5294)] ?_
  decide +kernel

theorem step80562 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,0,10,14,13,0,5,2] [] Required := by
  refine splitGap ?_ step100603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100604⟩, step100605⟩, True.intro⟩, step100606⟩, True.intro⟩, step100607⟩, step100608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80563 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,0,10,0,13,14,5,2] [] Required := by
  refine priced 10004 [(455,p 0x213d8b36c96941524e62268c41862083102),(1136,p 0x1b318b2ea92941120e61a48841842082102),(227,p 0x318c2a992940839c294a),(682,p 0x318c2a992940739c294a),(227,p 0xc630a92948739c294a)] ?_
  decide +kernel

theorem step63967 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,0,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step80556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80557⟩, step80558⟩, True.intro⟩, step80559⟩, True.intro⟩, step80560⟩, step80561⟩, True.intro⟩, step80562⟩, True.intro⟩, step80563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63968 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,0,10,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step63969 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,0,0,10,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b10b6c98941728e62678c41862083102),(4,p 0x218506b10b6c96941728e62278c41862083102),(12,p 0x218506b0eb6c96941524e62278c41852082902),(8,p 0x2184d6b0cb2b94941320e61e58841842082102),(4,p 0x2135ad32b9494911ce61a2108),(2,p 0x84d6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step63970 : Forces 17 181 14 [1,3,8,13,0,9,0,6,0,0,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b64b4a0a9273111ca40c51852882942),(769,p 0x85b35ac32baa4a50447398314a)] ?_
  decide +kernel

theorem step63971 : Forces 17 181 14 [1,3,8,0,13,9,0,6,0,0,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(435,p 0x10c2835885b64c4a0b94730939478c41862083102),(132,p 0x10c2835885b64b4a0a92730839478c41862083102),(13,p 0x10c2835885b64b4a0a92730839468c41862083102),(132,p 0x10c2835875b64b4a0a92730839468c41862083102),(53,p 0x10c283586d95ca4a0a92730839468c41852082902),(356,p 0x2135ad2eaa64a504473982108),(172,p 0x3a6b5a5ca52839ce)] ?_
  decide +kernel

theorem step63972 : Forces 17 181 14 [1,3,8,0,0,9,13,6,0,0,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(299,p 0x10c2835885b64c4a05a4e29262688c41862083102),(447,p 0x10c283586db5cb4a0524e25262268a41852082902),(150,p 0x42e9ad6195d525281a48841842082102),(149,p 0x10b66b586575494a06922106),(448,p 0x10b66b586574c94a06922106)] ?_
  decide +kernel

theorem step63973 : Forces 17 181 14 [1,3,8,0,0,9,0,6,13,0,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(635,p 0x10c2835885b314918a41728e62678c41862083102),(317,p 0x10c26b58657294914a41320e61a58841842082102),(159,p 0x2135ad2e52941ce7162108)] ?_
  decide +kernel

theorem step80564 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,13,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step80565 : Forces 17 181 15 [1,3,8,14,0,9,0,6,0,13,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step80566 : Forces 17 181 15 [1,3,8,0,14,9,0,6,0,13,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x86141ac3a6ad464b4a0a94730839468c41862083102),(834,p 0x1d35ad16b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step100610 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,13,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step100611 : Forces 17 181 16 [1,3,8,15,0,9,14,6,0,13,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step100612 : Forces 17 181 16 [1,3,8,0,15,9,14,6,0,13,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x430a0d61d356a325a50292714930949478c41862083102),(715,p 0x85b35ac325ad44c94a02108),(714,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step100613 : Forces 17 181 16 [1,3,8,0,0,9,14,6,15,13,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(446,p 0x218506b0d9ab50c5a462d02d672678c41862083102),(358,p 0x42e9ad6192d6a1a48841842082102),(1250,p 0x10b66b5864b5a86922106),(267,p 0x426b5a2d6b1a2108)] ?_
  decide +kernel

theorem step126978 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,13,15,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step126979 : Forces 17 181 17 [1,3,8,16,0,9,14,6,0,13,15,10,0,0,5,2] [] Required := by
  refine collision 0 4 9 11 28 ?_
  decide +kernel

theorem step126980 : Forces 17 181 17 [1,3,8,0,16,9,14,6,0,13,15,10,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step126981 : Forces 17 181 17 [1,3,8,0,0,9,14,6,16,13,15,10,0,0,5,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step154213 : Forces 17 181 18 [1,3,8,0,0,9,14,6,0,13,15,10,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154214 : Forces 17 181 18 [1,3,8,17,0,9,14,6,0,13,15,10,16,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154215 : Forces 17 181 18 [1,3,8,0,17,9,14,6,0,13,15,10,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step154216 : Forces 17 181 18 [1,3,8,0,0,9,14,6,17,13,15,10,16,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step154217 : Forces 17 181 18 [1,3,8,0,0,9,14,6,0,13,15,10,16,17,5,2] [] Required := by
  refine collision 9 12 12 15 38 ?_
  decide +kernel

theorem step126982 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,13,15,10,16,0,5,2] [] Required := by
  refine splitGap ?_ step154213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154214⟩, step154215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126983 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,13,15,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100614 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,13,15,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step126978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126979⟩, step126980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126982⟩, step126983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126984 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,13,0,10,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step126985 : Forces 17 181 17 [1,3,8,16,0,9,14,6,0,13,0,10,15,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141cd20e61d356a325a5029271293111ca40c51852882942),(769,p 0x41ce325ad45494a0314a)] ?_
  decide +kernel

theorem step126986 : Forces 17 181 17 [1,3,8,0,16,9,14,6,0,13,0,10,15,0,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step126987 : Forces 17 181 17 [1,3,8,0,0,9,14,6,16,13,0,10,15,0,5,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step126988 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,13,16,10,15,0,5,2] [] Required := by
  refine collision 5 8 9 11 29 ?_
  decide +kernel

theorem step126989 : Forces 17 181 17 [1,3,8,0,0,9,14,6,0,13,0,10,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100615 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,13,0,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step126984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126985⟩, step126986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126987⟩, True.intro⟩, step126988⟩, True.intro⟩, True.intro⟩, step126989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100616 : Forces 17 181 16 [1,3,8,0,0,9,14,6,0,13,0,10,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step80567 : Forces 17 181 15 [1,3,8,0,0,9,14,6,0,13,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100611⟩, step100612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100613⟩, True.intro⟩, step100614⟩, True.intro⟩, step100615⟩, step100616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80568 : Forces 17 181 15 [1,3,8,0,0,9,0,6,14,13,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(134,p 0x86141ac3a6ad4316918b41528e62268c41852082902),(357,p 0x86141ac366ad4316916b41528e62268c41852082902),(90,p 0x4309ad619316a16b49320e61a48841842082102),(133,p 0x85d35ac325ad44483986922106),(179,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step100617 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,14,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100618 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,13,14,10,0,0,5,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step100619 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,13,14,10,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step100620 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,13,14,10,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step100621 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,13,14,10,0,0,5,2] [] Required := by
  refine priced 5000 [(373,p 0x10c283583dab1ad51728e62268c41862083102),(75,p 0x4309ad61320e61a58841842082102),(149,p 0x109ad6911ce61a2108)] ?_
  decide +kernel

theorem step100622 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,14,10,15,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141cd20e61072cc98941528e62268c41862083102)] ?_
  decide +kernel

theorem step126990 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,14,10,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step126991 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,13,14,10,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step126992 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,13,14,10,0,15,5,2] [] Required := by
  refine priced 9998 [(385,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(384,p 0x10a0d6106ac6b5464c4a0a94730839478c41862083102)] ?_
  decide +kernel

theorem step126993 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,13,14,10,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step126994 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,13,14,10,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step126995 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,14,10,16,15,5,2] [] Required := by
  refine priced 9999 [(526,p 0xc98941524e62268c41862083102),(527,p 0xa94941120e61a58841842082102),(1052,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step100623 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,14,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step126990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126991⟩, step126992⟩, True.intro⟩, step126993⟩, True.intro⟩, step126994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80569 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,13,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100618⟩, step100619⟩, True.intro⟩, step100620⟩, True.intro⟩, step100621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100622⟩, step100623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80570 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,13,0,10,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x850734839874d5a8c96941524e62268c41852082902),(527,p 0x85073483986cd5a8b96941524e62268a41852082902),(526,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step100624 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,0,10,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step100625 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,13,0,10,0,14,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2141ac366ad464b4a0a92731118a40c51862883142),(1111,p 0x3a6b5864b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step100626 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,13,0,10,0,14,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141ac3a6ad464b4a0a92730839468c41862083102),(769,p 0x6b5a2d6b264a504473982108),(770,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step100627 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,13,0,10,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step100628 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,13,0,10,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step126996 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,15,10,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step126997 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,13,15,10,0,14,5,2] [] Required := by
  refine collision 0 4 9 11 28 ?_
  decide +kernel

theorem step126998 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,13,15,10,0,14,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step126999 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,13,15,10,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step127000 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,13,15,10,0,14,5,2] [] Required := by
  refine priced 9998 [(714,p 0x4283583dab1ad51528e62268c41862083102),(1429,p 0x6b5a20e7162108)] ?_
  decide +kernel

theorem step127001 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,15,10,16,14,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(277,p 0xa94941120e61a48841842082102),(556,p 0xa92941120e61a48841842082102),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step100629 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,15,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step126996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126997⟩, step126998⟩, True.intro⟩, step126999⟩, True.intro⟩, step127000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100630 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,0,10,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x74d5a8b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step80571 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,13,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step100624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100625⟩, step100626⟩, True.intro⟩, step100627⟩, True.intro⟩, step100628⟩, True.intro⟩, step100629⟩, True.intro⟩, step100630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63974 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,13,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80565⟩, step80566⟩, True.intro⟩, step80567⟩, True.intro⟩, step80568⟩, True.intro⟩, step80569⟩, True.intro⟩, step80570⟩, step80571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63975 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,0,13,10,0,0,5,2] [] Required := by
  refine priced 9999 [(323,p 0x10c2835841ab36c98941728e62678c41862083102),(322,p 0x10c2835841ab36c98941528e62278c41862083102),(323,p 0x85d35ac2ea92941120e61a48841842082102),(322,p 0x85b35ac2e99294111ce61a2108)] ?_
  decide +kernel

theorem step63976 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,0,0,10,13,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x10a0e6907310b6c98941728e62678c41862083102),(116,p 0x10a0e690730eb6c96941524e62268c41862083102),(232,p 0x10a0e690730eb6c96941524e62268c41852082902),(233,p 0x10a0e690730db6b96941524e62268a41852082902),(233,p 0x10a0e68e730db2a94941320e61e58841842082102),(232,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step63977 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,0,0,10,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step42315 : Forces 17 181 13 [1,3,8,0,0,9,0,6,0,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step63969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63970⟩, step63971⟩, True.intro⟩, step63972⟩, True.intro⟩, step63973⟩, step63974⟩, step63975⟩, True.intro⟩, step63976⟩, step63977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21987 : Forces 17 181 12 [1,3,8,0,0,9,0,6,0,0,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step42315
  decide +kernel

theorem step9030 : Forces 17 181 11 [1,3,8,0,0,9,0,6,0,0,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step21987
  decide +kernel

theorem step9031 : Forces 17 181 11 [1,3,8,0,0,9,0,6,0,0,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd42db6b96941524e62268a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step9032 : Forces 17 181 11 [1,3,8,0,0,9,0,6,0,0,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb2baa4a521ce7162108)] ?_
  decide +kernel

theorem step3402 : Forces 17 181 10 [1,3,8,0,0,0,9,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x75b6575494a46962108)] ?_
  decide +kernel

theorem step3403 : Forces 17 181 10 [1,3,8,0,0,0,0,6,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 42 [(2,p 0x430c30b6629231482eaa678c41862083102),(1,p 0x430c2db662922d482aaa268a41852082902),(1,p 0x430b6cae529229482689a58a41842082102),(1,p 0x85b657294a1e6962108)] ?_
  decide +kernel

theorem step9033 : Forces 17 181 11 [1,3,8,0,0,0,0,6,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c309ab51931282eaa678c41862083102),(4,p 0x430c309ab5192d282eaa278c41862083102),(12,p 0x430c2e9ab5192d282a9a278c41852082902),(8,p 0x430b6c98b51729282689e58841842082102),(4,p 0x10b6cb25ad429292279a2108),(2,p 0x42db25ad625291e6962108)] ?_
  decide +kernel

theorem step9034 : Forces 17 181 11 [1,3,8,10,0,0,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(18,p 0x2186184e5a8d98941755320a41051872883942),(114,p 0x2186184d5a8d9894175531ca40e51872883942),(18,p 0x2186184d5a8c9894175531ca40e51872883942),(246,p 0x2186174d5a8c96941555118a40c51862883142),(13,p 0x2186174d5a8c9694154d118a40c51852882942),(42,p 0x2185d6cc5a8b96941344f18a40a51852882942),(464,p 0x86175b316a2e52504d13c52902946),(41,p 0x8616db316a2e52504d13c52902946),(5,p 0x85d6d9316a2a4a5044f3452902946),(36,p 0x85b6d9316a2a4a5044f3452902946),(5,p 0x85b6d92d6a2a4a5044f3452902946),(39,p 0x85b6592d6a2a4a5044f3452902946),(4,p 0x10b6cb25ad45494a089e314a),(41,p 0x10b6cb25ad45494a089e294a),(91,p 0x42db2c96b5094a489a294a),(5,p 0x10b6c98b5894a489a294a),(986,p 0xeb6c96b5894a479a294a),(135,p 0x39ce325ad625291e318c)] ?_
  decide +kernel

theorem step9035 : Forces 17 181 11 [1,3,8,0,10,0,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x218616cd5a8c9694154c831468c41852082902),(527,p 0x2185d6cc5a8b96941544831468a41852082902),(526,p 0x3adb25ad625291e318c),(526,p 0x1d6d92d6b1e318c),(527,p 0x739c64b5ac318c)] ?_
  decide +kernel

theorem step63978 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,9,0,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98941728e62678c41862083102),(4,p 0x2186184d5a8c96941728e62278c41862083102),(12,p 0x2186174d5a8c96941524e62278c41852082902),(8,p 0x2185b64c5a8b94941320e61e58841842082102),(4,p 0x85b6592d6a1494911ce61a2108),(2,p 0x85b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step63979 : Forces 17 181 14 [1,3,8,13,0,10,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(606,p 0x10c30b66ad464b4a0a92731118a40c51862883142),(455,p 0x2185b64c5a8b94941320e61e2948),(303,p 0x2185b64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step63980 : Forces 17 181 14 [1,3,8,0,13,10,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10c30b66ad464b4a0a94730839468c41862083102),(1,p 0x10c30b66ad464b4a0a92730839468c41862083102),(1,p 0x216d95cb5a8992940839c2108),(2,p 0xeb6c96b5894a439ce),(2,p 0x75b64b5ac39ce)] ?_
  decide +kernel

theorem step80572 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,9,0,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a05a4e29262678c41862083102),(4,p 0x10c30c26ad464b4a05a4e29262278c41862083102),(12,p 0x10c30ba6ad464b4a0524e25262278c41852082902),(8,p 0x8616d9316a2e525025271e58841842082102),(4,p 0x10b6cb25ad429291a2108),(2,p 0x42db25ad62529162108)] ?_
  decide +kernel

theorem step80573 : Forces 17 181 15 [1,3,8,14,0,10,13,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x42db6c96b51525281a2948)] ?_
  decide +kernel

theorem step80574 : Forces 17 181 15 [1,3,8,0,14,10,13,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(294,p 0x861861396a3262502d2716930a49489041882084102),(294,p 0x430c2d9ab5172d2814938a49878c41862083102),(294,p 0x10b6c96b5894a42108),(2059,p 0x75b64b5ac4a52),(588,p 0x3adb25ad6)] ?_
  decide +kernel

theorem step80575 : Forces 17 181 15 [1,3,8,0,0,10,13,6,14,9,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step80576 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,9,14,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step100631 : Forces 17 181 16 [1,3,8,0,0,10,13,6,0,9,0,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step100632 : Forces 17 181 16 [1,3,8,15,0,10,13,6,0,9,0,14,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step100633 : Forces 17 181 16 [1,3,8,0,15,10,13,6,0,9,0,14,0,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x430a0d61d356a3262502d2714930949478c41862083102),(384,p 0x430a0d61b356a325a50292714930949478c41862083102),(1923,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step100634 : Forces 17 181 16 [1,3,8,0,0,10,13,6,15,9,0,14,0,0,5,2] [] Required := by
  refine priced 9997 [(446,p 0x218506b0d9ab50c5a462d02d672678c41862083102),(358,p 0x42e9ad6192d6a1a48841842082102),(1250,p 0x10b66b5864b5a86922106),(267,p 0x426b5a2d6b1a2108)] ?_
  decide +kernel

theorem step100635 : Forces 17 181 16 [1,3,8,0,0,10,13,6,0,9,15,14,0,0,5,2] [] Required := by
  refine collision 5 8 10 12 29 ?_
  decide +kernel

theorem step100636 : Forces 17 181 16 [1,3,8,0,0,10,13,6,0,9,0,14,15,0,5,2] [] Required := by
  refine collision 5 8 11 13 29 ?_
  decide +kernel

theorem step100637 : Forces 17 181 16 [1,3,8,0,0,10,13,6,0,9,0,14,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step80577 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,9,0,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step100631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100632⟩, step100633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100634⟩, True.intro⟩, step100635⟩, True.intro⟩, step100636⟩, step100637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80578 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,9,0,0,14,0,5,2] [] Required := by
  refine priced 25 [(2,p 0x8507350b66ad45cb4a0524e29262268c41852082902),(1,p 0x42839a6d9316a2a525025271e58841842082102),(1,p 0x739c64b5ac294a),(2,p 0x325ad6)] ?_
  decide +kernel

theorem step80579 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,9,0,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step63981 : Forces 17 181 14 [1,3,8,0,0,10,13,6,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80573⟩, step80574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80575⟩, True.intro⟩, step80576⟩, step80577⟩, step80578⟩, step80579⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
