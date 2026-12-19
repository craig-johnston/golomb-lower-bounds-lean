import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80612 : Forces 17 181 15 [1,3,8,0,13,10,0,6,0,0,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a0b94730939478c41862083102),(4,p 0x10c30a0c59b64b4a0b94730839478c41862083102),(12,p 0x10c309cc59b64b4a0a92730839478c41852082902),(8,p 0x10c2d98c5995ca4a0990730739458841842082102),(4,p 0x216d9318b2e52524473982108),(2,p 0x216cc630a92948739c2108)] ?_
  decide +kernel

theorem step80613 : Forces 17 181 15 [1,3,8,14,13,10,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a0b94730939439c8),(4,p 0x10c30a0c59b64b4a0b94730839439c8),(12,p 0x10c309cc59b64b4a0a92730839439c8),(8,p 0x8616cc62ccae52504c839839ca),(4,p 0x10b6c98c59729292239cc),(2,p 0x10b663185494a439ce)] ?_
  decide +kernel

theorem step80614 : Forces 17 181 15 [1,3,8,0,13,10,14,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x86185062cdb262502d2714930949488e41862083102),(1,p 0x42d98c6174c94a02108),(1,p 0x1d6cc6305294)] ?_
  decide +kernel

theorem step80615 : Forces 17 181 15 [1,3,8,0,13,10,0,6,14,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x86185062cd98a48c520b94730939478c41862083102),(156,p 0x8616cd62cc96a48b520992730839468a41852082902),(156,p 0x85b318c16a50839c2108),(313,p 0x85b318c14a50739c2108),(156,p 0x74d6b45294)] ?_
  decide +kernel

theorem step80616 : Forces 17 181 15 [1,3,8,0,13,10,0,6,0,14,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step80617 : Forces 17 181 15 [1,3,8,0,13,10,0,6,0,0,9,14,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step100736 : Forces 17 181 16 [1,3,8,0,13,10,0,6,0,0,9,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a0b94730939478c41862083102),(4,p 0x8507350a0c59b64b4a0b94730839478c41862083102),(12,p 0x85073509cc59b64b4a0a92730839478c41852082902),(8,p 0x850734d98c5995ca4a0990730739458841842082102),(4,p 0x20e719318b2e52524473982108),(2,p 0x20e70c630a92948739c2108)] ?_
  decide +kernel

theorem step100737 : Forces 17 181 16 [1,3,8,15,13,10,0,6,0,0,9,0,14,0,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step100738 : Forces 17 181 16 [1,3,8,0,13,10,15,6,0,0,9,0,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a85062cdb25a502d2714930949478c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step100739 : Forces 17 181 16 [1,3,8,0,13,10,0,6,15,0,9,0,14,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x42839a85062cd98a48c520b94730939478c41862083102),(208,p 0x42839a74d62cc96a48b520992730839468a41852082902),(209,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step127194 : Forces 17 181 17 [1,3,8,0,13,10,0,6,0,15,9,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127195 : Forces 17 181 17 [1,3,8,16,13,10,0,6,0,15,9,0,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step127196 : Forces 17 181 17 [1,3,8,0,13,10,16,6,0,15,9,0,14,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x2141cd428316358a3262502d2714930949488e41862083102),(1,p 0x2141cd428316358a3262502d2714930949478c41862083102)] ?_
  decide +kernel

theorem step127197 : Forces 17 181 17 [1,3,8,0,13,10,0,6,16,15,9,0,14,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(208,p 0x850734e9ac58c628a92730839468a41852082902)] ?_
  decide +kernel

theorem step127198 : Forces 17 181 17 [1,3,8,0,13,10,0,6,0,15,9,16,14,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0e690730839664c4a0b94730939478c41862083102),(263,p 0x10a0e6907307b9664b4a0a92730839468c41862083102),(790,p 0xe73839ce)] ?_
  decide +kernel

theorem step127199 : Forces 17 181 17 [1,3,8,0,13,10,0,6,0,15,9,0,14,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step100740 : Forces 17 181 16 [1,3,8,0,13,10,0,6,0,15,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step127194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127195⟩, True.intro⟩, True.intro⟩, step127196⟩, True.intro⟩, step127197⟩, True.intro⟩, True.intro⟩, step127198⟩, True.intro⟩, step127199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100741 : Forces 17 181 16 [1,3,8,0,13,10,0,6,0,0,9,15,14,0,5,2] [] Required := by
  refine priced 9998 [(577,p 0x42839a41cc20e59b64c4a0b94730939478c41862083102),(192,p 0x42839a41cc20e59b64b4a0a92730839478c41862083102),(577,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step127200 : Forces 17 181 17 [1,3,8,0,13,10,0,6,0,0,9,0,14,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c59b64c4a0b94730939478c41862083102),(4,p 0x10a0c59b64b4a0b94730839478c41862083102),(12,p 0x109cc59b64b4a0a92730839478c41852082902),(8,p 0xd98c5995ca4a0990730739458841842082102),(4,p 0x19318b2e52524473982108),(2,p 0xc630a92948739c2108)] ?_
  decide +kernel

theorem step127201 : Forces 17 181 17 [1,3,8,16,13,10,0,6,0,0,9,0,14,15,5,2] [] Required := by
  refine collision 3 5 12 14 29 ?_
  decide +kernel

theorem step127202 : Forces 17 181 17 [1,3,8,0,13,10,16,6,0,0,9,0,14,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127203 : Forces 17 181 17 [1,3,8,0,13,10,0,6,16,0,9,0,14,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step154443 : Forces 17 181 18 [1,3,8,0,13,10,0,6,0,16,9,0,14,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154444 : Forces 17 181 18 [1,3,8,17,13,10,0,6,0,16,9,0,14,15,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step154445 : Forces 17 181 18 [1,3,8,0,13,10,17,6,0,16,9,0,14,15,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step154446 : Forces 17 181 18 [1,3,8,0,13,10,0,6,17,16,9,0,14,15,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step154447 : Forces 17 181 18 [1,3,8,0,13,10,0,6,0,16,9,17,14,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c4a0a92730839468c41862083102),(1,p 0x264a504473982108)] ?_
  decide +kernel

theorem step127204 : Forces 17 181 17 [1,3,8,0,13,10,0,6,0,16,9,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step154443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154444⟩, True.intro⟩, True.intro⟩, step154445⟩, True.intro⟩, step154446⟩, True.intro⟩, True.intro⟩, step154447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127205 : Forces 17 181 17 [1,3,8,0,13,10,0,6,0,0,9,16,14,15,5,2] [] Required := by
  refine priced 9998 [(577,p 0x1b64c4a0b94730939478c41862083102),(192,p 0x1b64b4a0a92730839478c41862083102),(577,p 0xa52839ce)] ?_
  decide +kernel

theorem step100742 : Forces 17 181 16 [1,3,8,0,13,10,0,6,0,0,9,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step127200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127201⟩, True.intro⟩, True.intro⟩, step127202⟩, True.intro⟩, step127203⟩, step127204⟩, True.intro⟩, step127205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80618 : Forces 17 181 15 [1,3,8,0,13,10,0,6,0,0,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step100736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100737⟩, True.intro⟩, True.intro⟩, step100738⟩, True.intro⟩, step100739⟩, step100740⟩, True.intro⟩, step100741⟩, True.intro⟩, step100742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80619 : Forces 17 181 15 [1,3,8,0,13,10,0,6,0,0,9,0,0,14,5,2] [] Required := by
  refine priced 10004 [(345,p 0x4309ec59b64b4a0a92730839468c41862083102),(345,p 0x4309cc59b5cb4a0992730839468c41862083102),(344,p 0x1b64c62cba64a504473982108),(1380,p 0x1b318c2e992940839c2108),(345,p 0x3663185494a439ce)] ?_
  decide +kernel

theorem step63998 : Forces 17 181 14 [1,3,8,0,13,10,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80613⟩, True.intro⟩, True.intro⟩, step80614⟩, True.intro⟩, step80615⟩, step80616⟩, True.intro⟩, step80617⟩, step80618⟩, step80619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80620 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,0,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a05a4e29262678c41862083102),(4,p 0x10c30a0c59b64b4a05a4e29262278c41862083102),(12,p 0x10c309cc59b64b4a0524e25262278c41852082902),(8,p 0x8616cc62ccae525025271e58841842082102),(4,p 0x10b6c98c59729291a2108),(2,p 0x42d98c6152529162108)] ?_
  decide +kernel

theorem step80621 : Forces 17 181 15 [1,3,8,14,0,10,13,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(385,p 0x86185062cdb262502d271493131ca40c51862883142),(769,p 0x85d64c62cbaa4a5025271a2948),(769,p 0x42db263165d325281a2948)] ?_
  decide +kernel

theorem step80622 : Forces 17 181 15 [1,3,8,0,14,10,13,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x86185062cdb262502d2714930949488e41862083102),(1,p 0x42d98c6174c94a02108),(1,p 0x1d6cc6305294)] ?_
  decide +kernel

theorem step80623 : Forces 17 181 15 [1,3,8,0,0,10,13,6,14,0,9,0,0,0,5,2] [] Required := by
  refine priced 137 [(8,p 0x86185062cd98a48c5205a8e29462678c41862083102),(4,p 0x2185b318b325a9229481e58841842082102),(2,p 0x10bac98c59729491a58841842082102),(3,p 0x10b66318294a162108)] ?_
  decide +kernel

theorem step80624 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,14,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step80625 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,0,9,14,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step100743 : Forces 17 181 16 [1,3,8,0,0,10,13,6,0,0,9,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a05a4e29262678c41862083102),(4,p 0x8507350a0c59b64b4a05a4e29262278c41862083102),(12,p 0x85073509cc59b64b4a0524e25262278c41852082902),(8,p 0x42839a6cc62ccae525025271e58841842082102),(4,p 0x10738c98c59729291a2108),(2,p 0x41ce18c6152529162108)] ?_
  decide +kernel

theorem step100744 : Forces 17 181 16 [1,3,8,15,0,10,13,6,0,0,9,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step100745 : Forces 17 181 16 [1,3,8,0,15,10,13,6,0,0,9,0,14,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a85062cdb262502d2714930949488e41862083102),(1,p 0x10738c98c5974c94a02108),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step100746 : Forces 17 181 16 [1,3,8,0,0,10,13,6,15,0,9,0,14,0,5,2] [] Required := by
  refine priced 10004 [(593,p 0x42839a85062cd98a48c5205a8e29462678c41862083102),(296,p 0x10a0e69b318b325a9229481e58841842082102),(148,p 0x850734d98c59729491a58841842082102),(74,p 0x107386318294a162108)] ?_
  decide +kernel

theorem step127206 : Forces 17 181 17 [1,3,8,0,0,10,13,6,0,15,9,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127207 : Forces 17 181 17 [1,3,8,16,0,10,13,6,0,15,9,0,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step154448 : Forces 17 181 18 [1,3,8,0,16,10,13,6,0,15,9,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154449 : Forces 17 181 18 [1,3,8,17,16,10,13,6,0,15,9,0,14,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step154450 : Forces 17 181 18 [1,3,8,0,16,10,13,6,17,15,9,0,14,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step154451 : Forces 17 181 18 [1,3,8,0,16,10,13,6,0,15,9,17,14,0,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step154452 : Forces 17 181 18 [1,3,8,0,16,10,13,6,0,15,9,0,14,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step127208 : Forces 17 181 17 [1,3,8,0,16,10,13,6,0,15,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step154448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154450⟩, True.intro⟩, True.intro⟩, step154451⟩, True.intro⟩, step154452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127209 : Forces 17 181 17 [1,3,8,0,0,10,13,6,16,15,9,0,14,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8507350a0c58d628631231882678c41862083102),(104,p 0x2141cd366b16318a2268a41852082902),(729,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step154453 : Forces 17 181 18 [1,3,8,0,0,10,13,6,0,15,9,16,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154454 : Forces 17 181 18 [1,3,8,17,0,10,13,6,0,15,9,16,14,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154455 : Forces 17 181 18 [1,3,8,0,17,10,13,6,0,15,9,16,14,0,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step154456 : Forces 17 181 18 [1,3,8,0,0,10,13,6,17,15,9,16,14,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step154457 : Forces 17 181 18 [1,3,8,0,0,10,13,6,0,15,9,16,14,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step127210 : Forces 17 181 17 [1,3,8,0,0,10,13,6,0,15,9,16,14,0,5,2] [] Required := by
  refine splitGap ?_ step154453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154454⟩, step154455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127211 : Forces 17 181 17 [1,3,8,0,0,10,13,6,0,15,9,0,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100747 : Forces 17 181 16 [1,3,8,0,0,10,13,6,0,15,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step127206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127207⟩, step127208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127209⟩, True.intro⟩, True.intro⟩, step127210⟩, True.intro⟩, step127211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100748 : Forces 17 181 16 [1,3,8,0,0,10,13,6,0,0,9,15,14,0,5,2] [] Required := by
  refine collision 5 8 11 13 29 ?_
  decide +kernel

theorem step100749 : Forces 17 181 16 [1,3,8,0,0,10,13,6,0,0,9,0,14,15,5,2] [] Required := by
  refine collision 5 8 12 14 29 ?_
  decide +kernel

theorem step80626 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,0,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step100743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100744⟩, step100745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100746⟩, step100747⟩, True.intro⟩, step100748⟩, True.intro⟩, step100749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80627 : Forces 17 181 15 [1,3,8,0,0,10,13,6,0,0,9,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step63999 : Forces 17 181 14 [1,3,8,0,0,10,13,6,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80621⟩, step80622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80623⟩, step80624⟩, True.intro⟩, step80625⟩, step80626⟩, step80627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64000 : Forces 17 181 14 [1,3,8,0,0,10,0,6,13,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(613,p 0x10c30a0c59b314918a41728e62678c41862083102),(153,p 0x10c2d98c5992d4914a41320e61e58841842082102),(77,p 0x10c2d98c5972d4914a41320e61a58841842082102),(77,p 0x10c2d98c5972d4914a41120e61a58841842082102),(76,p 0x8616cc62cb94a49120e61a58841842082102),(115,p 0x216cc63052941ce7162108)] ?_
  decide +kernel

theorem step80628 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,13,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step80629 : Forces 17 181 15 [1,3,8,14,0,10,0,6,0,13,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step100750 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,13,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step100751 : Forces 17 181 16 [1,3,8,15,14,10,0,6,0,13,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step100752 : Forces 17 181 16 [1,3,8,0,14,10,15,6,0,13,9,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430c28316358a3262502d2714930949488e41862083102),(1,p 0x42db263164c94a02108),(1,p 0x3a6b5a)] ?_
  decide +kernel

theorem step100753 : Forces 17 181 16 [1,3,8,0,14,10,0,6,15,13,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(586,p 0x430c28316358a18c48c620b94730939478c41862083102),(73,p 0x10c2d9ac58c628990730739468a41852082902),(220,p 0x10c2d98c58c628990730739458841842082102),(73,p 0x8616cc62c63144c839858841842082102),(257,p 0x42d98c60739c2108)] ?_
  decide +kernel

theorem step100754 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,13,9,15,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step127212 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,13,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127213 : Forces 17 181 17 [1,3,8,16,14,10,0,6,0,13,9,0,15,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step127214 : Forces 17 181 17 [1,3,8,0,14,10,16,6,0,13,9,0,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step127215 : Forces 17 181 17 [1,3,8,0,14,10,0,6,16,13,9,0,15,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step127216 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,13,9,16,15,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0e690730839664c4a0b94730939478c41862083102),(263,p 0x10a0e6907307b9664b4a0a92730839468c41862083102),(790,p 0xe73839ce)] ?_
  decide +kernel

theorem step154458 : Forces 17 181 18 [1,3,8,0,14,10,0,6,0,13,9,0,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154459 : Forces 17 181 18 [1,3,8,17,14,10,0,6,0,13,9,0,15,16,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step154460 : Forces 17 181 18 [1,3,8,0,14,10,17,6,0,13,9,0,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154461 : Forces 17 181 18 [1,3,8,0,14,10,0,6,17,13,9,0,15,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step171715 : Forces 17 181 19 [1,3,8,0,14,10,0,6,0,13,9,17,15,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171716 : Forces 17 181 19 [1,3,8,18,14,10,0,6,0,13,9,17,15,16,5,2] [] Required := by
  refine collision 1 6 11 15 53 ?_
  decide +kernel

theorem step171717 : Forces 17 181 19 [1,3,8,0,14,10,18,6,0,13,9,17,15,16,5,2] [] Required := by
  refine collision 4 8 11 14 48 ?_
  decide +kernel

theorem step171718 : Forces 17 181 19 [1,3,8,0,14,10,0,6,18,13,9,17,15,16,5,2] [] Required := by
  refine collision 8 10 12 14 31 ?_
  decide +kernel

theorem step154462 : Forces 17 181 18 [1,3,8,0,14,10,0,6,0,13,9,17,15,16,5,2] [] Required := by
  refine splitGap ?_ step171715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171716⟩, True.intro⟩, True.intro⟩, step171717⟩, True.intro⟩, step171718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127217 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,13,9,0,15,16,5,2] [] Required := by
  refine splitGap ?_ step154458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154459⟩, True.intro⟩, True.intro⟩, step154460⟩, True.intro⟩, step154461⟩, True.intro⟩, True.intro⟩, step154462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100755 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,13,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127213⟩, True.intro⟩, True.intro⟩, step127214⟩, True.intro⟩, step127215⟩, True.intro⟩, True.intro⟩, step127216⟩, True.intro⟩, step127217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100756 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,13,9,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step80630 : Forces 17 181 15 [1,3,8,0,14,10,0,6,0,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100751⟩, True.intro⟩, True.intro⟩, step100752⟩, True.intro⟩, step100753⟩, True.intro⟩, True.intro⟩, step100754⟩, step100755⟩, step100756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100757 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,13,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step100758 : Forces 17 181 16 [1,3,8,15,0,10,14,6,0,13,9,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x10b6c98c59525281a2948)] ?_
  decide +kernel

theorem step100759 : Forces 17 181 16 [1,3,8,0,15,10,14,6,0,13,9,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430c28316358a3262502d2714930949488e41862083102),(1,p 0x42db263164c94a02108),(1,p 0x3a6b5a)] ?_
  decide +kernel

theorem step100760 : Forces 17 181 16 [1,3,8,0,0,10,14,6,15,13,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x10c30a0c58d628631231882678c41862083102),(555,p 0x430b66316318a1e58841842082102)] ?_
  decide +kernel

theorem step100761 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,13,9,15,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step127218 : Forces 17 181 17 [1,3,8,0,0,10,14,6,0,13,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127219 : Forces 17 181 17 [1,3,8,16,0,10,14,6,0,13,9,0,15,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step154463 : Forces 17 181 18 [1,3,8,0,16,10,14,6,0,13,9,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154464 : Forces 17 181 18 [1,3,8,17,16,10,14,6,0,13,9,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step154465 : Forces 17 181 18 [1,3,8,0,16,10,14,6,17,13,9,0,15,0,5,2] [] Required := by
  refine collision 5 8 8 10 30 ?_
  decide +kernel

theorem step154466 : Forces 17 181 18 [1,3,8,0,16,10,14,6,0,13,9,17,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step154467 : Forces 17 181 18 [1,3,8,0,16,10,14,6,0,13,9,0,15,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127220 : Forces 17 181 17 [1,3,8,0,16,10,14,6,0,13,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step154463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154465⟩, True.intro⟩, True.intro⟩, step154466⟩, True.intro⟩, step154467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127221 : Forces 17 181 17 [1,3,8,0,0,10,14,6,16,13,9,0,15,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step154468 : Forces 17 181 18 [1,3,8,0,0,10,14,6,0,13,9,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154469 : Forces 17 181 18 [1,3,8,17,0,10,14,6,0,13,9,16,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step171719 : Forces 17 181 19 [1,3,8,0,17,10,14,6,0,13,9,16,15,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step171720 : Forces 17 181 19 [1,3,8,18,17,10,14,6,0,13,9,16,15,0,5,2] [] Required := by
  refine collision 2 6 9 13 53 ?_
  decide +kernel

theorem step171721 : Forces 17 181 19 [1,3,8,0,17,10,14,6,18,13,9,16,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 31 ?_
  decide +kernel

theorem step171722 : Forces 17 181 19 [1,3,8,0,17,10,14,6,0,13,9,16,15,18,5,2] [] Required := by
  refine collision 10 12 13 16 25 ?_
  decide +kernel

theorem step154470 : Forces 17 181 18 [1,3,8,0,17,10,14,6,0,13,9,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step171719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154471 : Forces 17 181 18 [1,3,8,0,0,10,14,6,17,13,9,16,15,0,5,2] [] Required := by
  refine collision 5 8 8 10 30 ?_
  decide +kernel

theorem step154472 : Forces 17 181 18 [1,3,8,0,0,10,14,6,0,13,9,16,15,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127222 : Forces 17 181 17 [1,3,8,0,0,10,14,6,0,13,9,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step154468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154469⟩, step154470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127223 : Forces 17 181 17 [1,3,8,0,0,10,14,6,0,13,9,0,15,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step100762 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,13,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127219⟩, step127220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127221⟩, True.intro⟩, True.intro⟩, step127222⟩, True.intro⟩, step127223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100763 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,13,9,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step80631 : Forces 17 181 15 [1,3,8,0,0,10,14,6,0,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100758⟩, step100759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100760⟩, True.intro⟩, True.intro⟩, step100761⟩, step100762⟩, step100763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80632 : Forces 17 181 15 [1,3,8,0,0,10,0,6,14,13,9,0,0,0,5,2] [] Required := by
  refine priced 99 [(6,p 0x86185062c6b14318918c41728e62678c41862083102),(2,p 0x2185b318b18c51320e61e58841842082102),(2,p 0x10c2d98c59120e61a58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step100764 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100765 : Forces 17 181 16 [1,3,8,15,0,10,0,6,0,13,9,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step100766 : Forces 17 181 16 [1,3,8,0,15,10,0,6,0,13,9,14,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(247,p 0x430a0d6106ac6b5464c4a0a92730839478c41862083102),(370,p 0x84d6b44a524473982108)] ?_
  decide +kernel

theorem step127224 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,13,9,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127225 : Forces 17 181 17 [1,3,8,16,0,10,15,6,0,13,9,14,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x10b66b585494a0314a)] ?_
  decide +kernel

theorem step127226 : Forces 17 181 17 [1,3,8,0,16,10,15,6,0,13,9,14,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10c2835841ab1ad519312816938a49878c41862083102),(370,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step127227 : Forces 17 181 17 [1,3,8,0,0,10,15,6,16,13,9,14,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step154473 : Forces 17 181 18 [1,3,8,0,0,10,15,6,0,13,9,14,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154474 : Forces 17 181 18 [1,3,8,17,0,10,15,6,0,13,9,14,16,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step154475 : Forces 17 181 18 [1,3,8,0,17,10,15,6,0,13,9,14,16,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e599312816938a49878c41862083102)] ?_
  decide +kernel

theorem step154476 : Forces 17 181 18 [1,3,8,0,0,10,15,6,17,13,9,14,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 30 ?_
  decide +kernel

theorem step154477 : Forces 17 181 18 [1,3,8,0,0,10,15,6,0,13,9,14,16,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step127228 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,13,9,14,16,0,5,2] [] Required := by
  refine splitGap ?_ step154473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154474⟩, step154475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127229 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,13,9,14,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step100767 : Forces 17 181 16 [1,3,8,0,0,10,15,6,0,13,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step127224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127225⟩, step127226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127228⟩, step127229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100768 : Forces 17 181 16 [1,3,8,0,0,10,0,6,15,13,9,14,0,0,5,2] [] Required := by
  refine priced 5000 [(373,p 0x10c283583dab1ad51728e62268c41862083102),(75,p 0x4309ad61320e61a58841842082102),(149,p 0x109ad6911ce61a2108)] ?_
  decide +kernel

theorem step100769 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,14,15,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072cc98941728e62278c41862083102),(1,p 0xe73839ce)] ?_
  decide +kernel

theorem step100770 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,14,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step80633 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,13,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step100764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100765⟩, step100766⟩, True.intro⟩, step100767⟩, True.intro⟩, step100768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100769⟩, step100770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100771 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100772 : Forces 17 181 16 [1,3,8,15,0,10,0,6,0,13,9,0,14,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step127230 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,13,9,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127231 : Forces 17 181 17 [1,3,8,16,15,10,0,6,0,13,9,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step127232 : Forces 17 181 17 [1,3,8,0,15,10,16,6,0,13,9,0,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step127233 : Forces 17 181 17 [1,3,8,0,15,10,0,6,16,13,9,0,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step127234 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,13,9,16,14,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step154478 : Forces 17 181 18 [1,3,8,0,15,10,0,6,0,13,9,0,14,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154479 : Forces 17 181 18 [1,3,8,17,15,10,0,6,0,13,9,0,14,16,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step154480 : Forces 17 181 18 [1,3,8,0,15,10,17,6,0,13,9,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154481 : Forces 17 181 18 [1,3,8,0,15,10,0,6,17,13,9,0,14,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step171723 : Forces 17 181 19 [1,3,8,0,15,10,0,6,0,13,9,17,14,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171724 : Forces 17 181 19 [1,3,8,18,15,10,0,6,0,13,9,17,14,16,5,2] [] Required := by
  refine collision 0 4 12 14 30 ?_
  decide +kernel

theorem step176871 : Forces 17 181 20 [1,3,8,0,15,10,18,6,0,13,9,17,14,16,5,2] [19] Required := by
  refine priced 282 [(4,p 0x3262502d2714930949478c41862083102),(4,p 0x192d2816938a49878c41862083102),(12,p 0x192d2814938949878c41852082902),(8,p 0xb94940949c58841842082102),(4,p 0xa4a42108),(2,p 0x94a42108)] ?_
  decide +kernel

theorem step176872 : Forces 17 181 20 [1,3,8,19,15,10,18,6,0,13,9,17,14,16,5,2] [] Required := by
  refine collision 1 4 12 14 30 ?_
  decide +kernel

theorem step176873 : Forces 17 181 20 [1,3,8,0,15,10,18,6,19,13,9,17,14,16,5,2] [] Required := by
  refine collision 7 11 11 14 47 ?_
  decide +kernel

theorem step171725 : Forces 17 181 19 [1,3,8,0,15,10,18,6,0,13,9,17,14,16,5,2] [] Required := by
  refine splitGap ?_ step176871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171726 : Forces 17 181 19 [1,3,8,0,15,10,0,6,18,13,9,17,14,16,5,2] [] Required := by
  refine collision 7 10 12 16 37 ?_
  decide +kernel

theorem step154482 : Forces 17 181 18 [1,3,8,0,15,10,0,6,0,13,9,17,14,16,5,2] [] Required := by
  refine splitGap ?_ step171723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171724⟩, True.intro⟩, True.intro⟩, step171725⟩, True.intro⟩, step171726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127235 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,13,9,0,14,16,5,2] [] Required := by
  refine splitGap ?_ step154478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154479⟩, True.intro⟩, True.intro⟩, step154480⟩, True.intro⟩, step154481⟩, True.intro⟩, True.intro⟩, step154482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100773 : Forces 17 181 16 [1,3,8,0,15,10,0,6,0,13,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step127230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127231⟩, True.intro⟩, True.intro⟩, step127232⟩, True.intro⟩, step127233⟩, True.intro⟩, True.intro⟩, step127234⟩, True.intro⟩, step127235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127236 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,13,9,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127237 : Forces 17 181 17 [1,3,8,16,0,10,15,6,0,13,9,0,14,0,5,2] [] Required := by
  refine priced 9996 [(93,p 0x2141cd428316358a3662502d2716931320a41051882884142),(185,p 0x2141cd428316358a3662502d2716931320a41051872883942),(92,p 0x2141cd428316358a3262502d2716931320a41051872883942),(1389,p 0x2139cd3663165494a0314a)] ?_
  decide +kernel

theorem step154483 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,13,9,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154484 : Forces 17 181 18 [1,3,8,17,16,10,15,6,0,13,9,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step154485 : Forces 17 181 18 [1,3,8,0,16,10,15,6,17,13,9,0,14,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x2141cd428316358a18c48c62078c41862083102),(1,p 0x850734e9ac58c62868a41852082902),(5,p 0x850734d9ac58c62858841842082102)] ?_
  decide +kernel

theorem step154486 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,13,9,17,14,0,5,2] [] Required := by
  refine collision 5 8 11 13 31 ?_
  decide +kernel

theorem step154487 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,13,9,0,14,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step127238 : Forces 17 181 17 [1,3,8,0,16,10,15,6,0,13,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step154483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154485⟩, True.intro⟩, True.intro⟩, step154486⟩, True.intro⟩, step154487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127239 : Forces 17 181 17 [1,3,8,0,0,10,15,6,16,13,9,0,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step127240 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,13,9,16,14,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step127241 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,13,9,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step100774 : Forces 17 181 16 [1,3,8,0,0,10,15,6,0,13,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step127236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127237⟩, step127238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127239⟩, True.intro⟩, True.intro⟩, step127240⟩, True.intro⟩, step127241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100775 : Forces 17 181 16 [1,3,8,0,0,10,0,6,15,13,9,0,14,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step127242 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,13,9,15,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step127243 : Forces 17 181 17 [1,3,8,16,0,10,0,6,0,13,9,15,14,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step127244 : Forces 17 181 17 [1,3,8,0,16,10,0,6,0,13,9,15,14,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0e690730839664c4a0b94730939478c41862083102),(263,p 0x10a0e6907307b9664b4a0a92730839468c41862083102),(790,p 0xe73839ce)] ?_
  decide +kernel

theorem step127245 : Forces 17 181 17 [1,3,8,0,0,10,16,6,0,13,9,15,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step127246 : Forces 17 181 17 [1,3,8,0,0,10,0,6,16,13,9,15,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step127247 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,13,9,15,14,16,5,2] [] Required := by
  refine collision 9 12 12 16 37 ?_
  decide +kernel

theorem step100776 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step127242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127243⟩, step127244⟩, True.intro⟩, step127245⟩, True.intro⟩, step127246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100777 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,0,14,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step80634 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,13,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step100771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100772⟩, step100773⟩, True.intro⟩, step100774⟩, True.intro⟩, step100775⟩, True.intro⟩, True.intro⟩, step100776⟩, True.intro⟩, step100777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100778 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e62678c41862083102),(4,p 0x430a0c58d628c96941728e62278c41862083102),(12,p 0x4309cc58d628c96941524e62278c41852082902),(8,p 0x42d98c58c628b94941320e61e58841842082102),(4,p 0x6d9318b1494911ce61a2108),(2,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step100779 : Forces 17 181 16 [1,3,8,15,0,10,0,6,0,13,9,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c294a)] ?_
  decide +kernel

theorem step127248 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,13,9,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939478c41862083102),(4,p 0x2185062c6b1464b4a0b94730839478c41862083102),(12,p 0x2184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x216cc62c63145ca4a0990730739458841842082102),(4,p 0x1b64c62c52524473982108),(2,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step127249 : Forces 17 181 17 [1,3,8,16,15,10,0,6,0,13,9,0,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c8),(4,p 0x2185062c6b1464b4a0b94730839439c8),(12,p 0x2184e62c6b1464b4a0a92730839439c8),(8,p 0x10b66316318a2e52504c839839ca),(4,p 0xdb2631629292239cc),(2,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step127250 : Forces 17 181 17 [1,3,8,0,15,10,16,6,0,13,9,0,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step127251 : Forces 17 181 17 [1,3,8,0,15,10,0,6,16,13,9,0,0,14,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step127252 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,13,9,16,0,14,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step154488 : Forces 17 181 18 [1,3,8,0,15,10,0,6,0,13,9,0,16,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154489 : Forces 17 181 18 [1,3,8,17,15,10,0,6,0,13,9,0,16,14,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step154490 : Forces 17 181 18 [1,3,8,0,15,10,17,6,0,13,9,0,16,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step154491 : Forces 17 181 18 [1,3,8,0,15,10,0,6,17,13,9,0,16,14,5,2] [] Required := by
  refine collision 8 10 12 14 30 ?_
  decide +kernel

theorem step154492 : Forces 17 181 18 [1,3,8,0,15,10,0,6,0,13,9,17,16,14,5,2] [] Required := by
  refine priced 9999 [(714,p 0x64b4a0a92730839468c41862083102),(715,p 0x264a504473982108),(714,p 0x992940839c2108)] ?_
  decide +kernel

theorem step127253 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,13,9,0,16,14,5,2] [] Required := by
  refine splitGap ?_ step154488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154489⟩, True.intro⟩, True.intro⟩, step154490⟩, True.intro⟩, step154491⟩, True.intro⟩, True.intro⟩, step154492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100780 : Forces 17 181 16 [1,3,8,0,15,10,0,6,0,13,9,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step127248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127249⟩, True.intro⟩, True.intro⟩, step127250⟩, True.intro⟩, step127251⟩, True.intro⟩, True.intro⟩, step127252⟩, step127253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100781 : Forces 17 181 16 [1,3,8,0,0,10,15,6,0,13,9,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step100782 : Forces 17 181 16 [1,3,8,0,0,10,0,6,15,13,9,0,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step100783 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,15,0,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d58d6a8c98941524e62268c41862083102),(1,p 0x35ad264a504473986922106),(1,p 0x35ad264a5020e7162108),(1,p 0xd6b44a5220e7162108)] ?_
  decide +kernel

theorem step127254 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,13,9,0,15,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step127255 : Forces 17 181 17 [1,3,8,16,0,10,0,6,0,13,9,0,15,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step154493 : Forces 17 181 18 [1,3,8,0,16,10,0,6,0,13,9,0,15,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154494 : Forces 17 181 18 [1,3,8,17,16,10,0,6,0,13,9,0,15,14,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step154495 : Forces 17 181 18 [1,3,8,0,16,10,17,6,0,13,9,0,15,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step154496 : Forces 17 181 18 [1,3,8,0,16,10,0,6,17,13,9,0,15,14,5,2] [] Required := by
  refine collision 7 10 12 16 36 ?_
  decide +kernel

theorem step154497 : Forces 17 181 18 [1,3,8,0,16,10,0,6,0,13,9,17,15,14,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step127256 : Forces 17 181 17 [1,3,8,0,16,10,0,6,0,13,9,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step154493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154494⟩, True.intro⟩, True.intro⟩, step154495⟩, True.intro⟩, step154496⟩, True.intro⟩, True.intro⟩, step154497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127257 : Forces 17 181 17 [1,3,8,0,0,10,16,6,0,13,9,0,15,14,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step127258 : Forces 17 181 17 [1,3,8,0,0,10,0,6,16,13,9,0,15,14,5,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step127259 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,13,9,16,15,14,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(277,p 0xa94941120e61a48841842082102),(556,p 0xa92941120e61a48841842082102),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step100784 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,13,9,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step127254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127255⟩, step127256⟩, True.intro⟩, step127257⟩, True.intro⟩, step127258⟩, True.intro⟩, True.intro⟩, step127259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80635 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,13,9,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step100778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100779⟩, step100780⟩, True.intro⟩, step100781⟩, True.intro⟩, step100782⟩, True.intro⟩, True.intro⟩, step100783⟩, step100784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64001 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80629⟩, step80630⟩, True.intro⟩, step80631⟩, True.intro⟩, step80632⟩, True.intro⟩, True.intro⟩, step80633⟩, step80634⟩, step80635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64002 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,0,9,13,0,0,5,2] [] Required := by
  refine priced 84 [(5,p 0x10c2835841ab36c98941728e62278c41862083102),(1,p 0x10c2835841ab36c98941524e62278c41862083102),(2,p 0x216cd6b0ba64a504483986922106),(2,p 0x2135ad2e99294111ce6162108)] ?_
  decide +kernel

end Pure17L181
