import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80636 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,0,9,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b36c98941728e62678c41862083102),(4,p 0x10a0e6a1418b36c96941728e62278c41862083102),(12,p 0x10a0e6a1398b36c96941524e62278c41852082902),(8,p 0x10a0e69b318b32b94941320e61e58841842082102),(4,p 0x839c64c62cb9494911ce61a2108),(2,p 0x839c318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step80637 : Forces 17 181 15 [1,3,8,14,0,10,0,6,0,0,9,0,13,0,5,2] [] Required := by
  refine priced 10001 [(138,p 0x8507350a0c59b64c4a0a9273111ca40c51862883142),(158,p 0x85073509ac59b64b4a0a9273111ca40c51862883142),(139,p 0x85073509ac59b64b4a0a92731118a40c51862883142),(336,p 0x850734e9ac5995cb4a0990730d18a40a51852882942),(79,p 0x10a0e69b318b2ea94941120e61a2948),(948,p 0x839c6cc62cbaa4a50448398314a)] ?_
  decide +kernel

theorem step100785 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,0,9,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a0b94730939478c41862083102),(4,p 0x8507350a0c59b64b4a0b94730839478c41862083102),(12,p 0x85073509cc59b64b4a0a92730839478c41852082902),(8,p 0x850734d98c5995ca4a0990730739458841842082102),(4,p 0x20e719318b2e52524473982108),(2,p 0x20e70c630a92948739c2108)] ?_
  decide +kernel

theorem step100786 : Forces 17 181 16 [1,3,8,15,14,10,0,6,0,0,9,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a0b94730939439c8),(4,p 0x8507350a0c59b64b4a0b94730839439c8),(12,p 0x85073509cc59b64b4a0a92730839439c8),(8,p 0x42839a6cc62ccae52504c839839ca),(4,p 0x10738c98c59729292239cc),(2,p 0x1073863185494a439ce)] ?_
  decide +kernel

theorem step127260 : Forces 17 181 17 [1,3,8,0,14,10,15,6,0,0,9,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cdb262502d2714930949478c41862083102),(4,p 0x2141cd4283166d92d2816938a49878c41862083102),(12,p 0x2141cd4273166d92d2814938949878c41852082902),(8,p 0x10a0e69b318b32b94940949c58841842082102),(4,p 0x41ce3263165ca4a42108),(2,p 0x1073863185494a42108)] ?_
  decide +kernel

theorem step127261 : Forces 17 181 17 [1,3,8,16,14,10,15,6,0,0,9,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step127262 : Forces 17 181 17 [1,3,8,0,14,10,15,6,16,0,9,0,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0e6a1418b3662922d4816a38a51878c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step127263 : Forces 17 181 17 [1,3,8,0,14,10,15,6,0,16,9,0,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step127264 : Forces 17 181 17 [1,3,8,0,14,10,15,6,0,0,9,16,13,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step127265 : Forces 17 181 17 [1,3,8,0,14,10,15,6,0,0,9,0,13,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step100787 : Forces 17 181 16 [1,3,8,0,14,10,15,6,0,0,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step127260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127262⟩, step127263⟩, True.intro⟩, step127264⟩, True.intro⟩, step127265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100788 : Forces 17 181 16 [1,3,8,0,14,10,0,6,15,0,9,0,13,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x42839a85062cd98a48c520b94730939478c41862083102),(208,p 0x42839a74d62cc96a48b520992730839468a41852082902),(209,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step100789 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,15,9,0,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step100790 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,0,9,15,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step127266 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,0,9,0,13,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c59b64c4a0b94730939478c41862083102),(4,p 0x10a0c59b64b4a0b94730839478c41862083102),(12,p 0x109cc59b64b4a0a92730839478c41852082902),(8,p 0xd98c5995ca4a0990730739458841842082102),(4,p 0x19318b2e52524473982108),(2,p 0xc630a92948739c2108)] ?_
  decide +kernel

theorem step127267 : Forces 17 181 17 [1,3,8,16,14,10,0,6,0,0,9,0,13,15,5,2] [] Required := by
  refine collision 0 4 12 14 28 ?_
  decide +kernel

theorem step127268 : Forces 17 181 17 [1,3,8,0,14,10,16,6,0,0,9,0,13,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127269 : Forces 17 181 17 [1,3,8,0,14,10,0,6,16,0,9,0,13,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step154498 : Forces 17 181 18 [1,3,8,0,14,10,0,6,0,16,9,0,13,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154499 : Forces 17 181 18 [1,3,8,17,14,10,0,6,0,16,9,0,13,15,5,2] [] Required := by
  refine collision 1 4 12 14 28 ?_
  decide +kernel

theorem step154500 : Forces 17 181 18 [1,3,8,0,14,10,17,6,0,16,9,0,13,15,5,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step154501 : Forces 17 181 18 [1,3,8,0,14,10,0,6,17,16,9,0,13,15,5,2] [] Required := by
  refine collision 8 10 12 15 33 ?_
  decide +kernel

theorem step154502 : Forces 17 181 18 [1,3,8,0,14,10,0,6,0,16,9,17,13,15,5,2] [] Required := by
  refine priced 9999 [(714,p 0x64b4a0a92730839468c41862083102),(715,p 0x264a504473982108),(714,p 0x992940839c2108)] ?_
  decide +kernel

theorem step127270 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,16,9,0,13,15,5,2] [] Required := by
  refine splitGap ?_ step154498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154499⟩, True.intro⟩, True.intro⟩, step154500⟩, True.intro⟩, step154501⟩, True.intro⟩, True.intro⟩, step154502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127271 : Forces 17 181 17 [1,3,8,0,14,10,0,6,0,0,9,16,13,15,5,2] [] Required := by
  refine priced 9998 [(577,p 0x1b64c4a0b94730939478c41862083102),(192,p 0x1b64b4a0a92730839478c41862083102),(577,p 0xa52839ce)] ?_
  decide +kernel

theorem step100791 : Forces 17 181 16 [1,3,8,0,14,10,0,6,0,0,9,0,13,15,5,2] [] Required := by
  refine splitGap ?_ step127266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127267⟩, True.intro⟩, True.intro⟩, step127268⟩, True.intro⟩, step127269⟩, step127270⟩, True.intro⟩, step127271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80638 : Forces 17 181 15 [1,3,8,0,14,10,0,6,0,0,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step100785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100786⟩, True.intro⟩, True.intro⟩, step100787⟩, True.intro⟩, step100788⟩, step100789⟩, True.intro⟩, step100790⟩, True.intro⟩, step100791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100792 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,0,9,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a05a4e29262678c41862083102),(4,p 0x8507350a0c59b64b4a05a4e29262278c41862083102),(12,p 0x85073509cc59b64b4a0524e25262278c41852082902),(8,p 0x42839a6cc62ccae525025271e58841842082102),(4,p 0x10738c98c59729291a2108),(2,p 0x41ce18c6152529162108)] ?_
  decide +kernel

theorem step100793 : Forces 17 181 16 [1,3,8,15,0,10,14,6,0,0,9,0,13,0,5,2] [] Required := by
  refine priced 9998 [(227,p 0x42839a85062cdb262502d2716931324a41051882884142),(455,p 0x2139cd3663165d525281a2948),(1363,p 0x10738d98c5975494a0314a),(455,p 0x10738c98c5974c94a0314a)] ?_
  decide +kernel

theorem step127272 : Forces 17 181 17 [1,3,8,0,15,10,14,6,0,0,9,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cdb262502d2714930949478c41862083102),(4,p 0x2141cd4283166d92d2816938a49878c41862083102),(12,p 0x2141cd4273166d92d2814938949878c41852082902),(8,p 0x10a0e69b318b32b94940949c58841842082102),(4,p 0x41ce3263165ca4a42108),(2,p 0x1073863185494a42108)] ?_
  decide +kernel

theorem step127273 : Forces 17 181 17 [1,3,8,16,15,10,14,6,0,0,9,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step127274 : Forces 17 181 17 [1,3,8,0,15,10,14,6,16,0,9,0,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0e6a1418b3662922d4816a38a51878c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step127275 : Forces 17 181 17 [1,3,8,0,15,10,14,6,0,16,9,0,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step127276 : Forces 17 181 17 [1,3,8,0,15,10,14,6,0,0,9,16,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step127277 : Forces 17 181 17 [1,3,8,0,15,10,14,6,0,0,9,0,13,16,5,2] [] Required := by
  refine priced 8 [(1,p 0x1b358b2ea92940949c58841842082102),(1,p 0x3663165d32528122106),(1,p 0x18c6174c94a02108)] ?_
  decide +kernel

theorem step100794 : Forces 17 181 16 [1,3,8,0,15,10,14,6,0,0,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step127272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127274⟩, step127275⟩, True.intro⟩, step127276⟩, True.intro⟩, step127277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100795 : Forces 17 181 16 [1,3,8,0,0,10,14,6,15,0,9,0,13,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42839a85062cd98a48c5205a8e29462678c41862083102),(555,p 0x10a0e69b358b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step100796 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,15,9,0,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step100797 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,0,9,15,13,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step100798 : Forces 17 181 16 [1,3,8,0,0,10,14,6,0,0,9,0,13,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step80639 : Forces 17 181 15 [1,3,8,0,0,10,14,6,0,0,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step100792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100793⟩, step100794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100795⟩, step100796⟩, True.intro⟩, step100797⟩, True.intro⟩, step100798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80640 : Forces 17 181 15 [1,3,8,0,0,10,0,6,14,0,9,0,13,0,5,2] [] Required := by
  refine priced 10000 [(645,p 0x8507350a0c59b314918a41728e62678c41862083102),(323,p 0x850734d98c5972d4914a41320e61a58841842082102)] ?_
  decide +kernel

theorem step100799 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,14,9,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100800 : Forces 17 181 16 [1,3,8,15,0,10,0,6,0,14,9,0,13,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step127278 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,14,9,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127279 : Forces 17 181 17 [1,3,8,16,15,10,0,6,0,14,9,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step154503 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,14,9,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154504 : Forces 17 181 18 [1,3,8,17,15,10,16,6,0,14,9,0,13,0,5,2] [] Required := by
  refine collision 3 5 5 8 32 ?_
  decide +kernel

theorem step154505 : Forces 17 181 18 [1,3,8,0,15,10,16,6,17,14,9,0,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step154506 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,14,9,17,13,0,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step154507 : Forces 17 181 18 [1,3,8,0,15,10,16,6,0,14,9,0,13,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step127280 : Forces 17 181 17 [1,3,8,0,15,10,16,6,0,14,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step154503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154505⟩, True.intro⟩, True.intro⟩, step154506⟩, True.intro⟩, step154507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154508 : Forces 17 181 18 [1,3,8,0,15,10,0,6,16,14,9,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(4,p 0x10a0e6a1418b1ac50c624b94730839478c41862083102),(12,p 0x10a0e6a1398b1ac50c624a92730839478c41852082902),(8,p 0x850734d98c58c628990730739458841842082102),(4,p 0x41ce3263164473982108),(2,p 0x41ce18c60739c2108)] ?_
  decide +kernel

theorem step154509 : Forces 17 181 18 [1,3,8,17,15,10,0,6,16,14,9,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step154510 : Forces 17 181 18 [1,3,8,0,15,10,17,6,16,14,9,0,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step154511 : Forces 17 181 18 [1,3,8,0,15,10,0,6,16,14,9,17,13,0,5,2] [] Required := by
  refine collision 8 10 11 13 30 ?_
  decide +kernel

theorem step154512 : Forces 17 181 18 [1,3,8,0,15,10,0,6,16,14,9,0,13,17,5,2] [] Required := by
  refine collision 7 9 13 15 22 ?_
  decide +kernel

theorem step127281 : Forces 17 181 17 [1,3,8,0,15,10,0,6,16,14,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step154508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154509⟩, True.intro⟩, True.intro⟩, step154510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154511⟩, True.intro⟩, step154512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127282 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,14,9,16,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step127283 : Forces 17 181 17 [1,3,8,0,15,10,0,6,0,14,9,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100801 : Forces 17 181 16 [1,3,8,0,15,10,0,6,0,14,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step127278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127279⟩, True.intro⟩, True.intro⟩, step127280⟩, True.intro⟩, step127281⟩, True.intro⟩, True.intro⟩, step127282⟩, True.intro⟩, step127283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127284 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,14,9,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127285 : Forces 17 181 17 [1,3,8,16,0,10,15,6,0,14,9,0,13,0,5,2] [] Required := by
  refine priced 9996 [(93,p 0x2141cd428316358a3662502d2716931320a41051882884142),(185,p 0x2141cd428316358a3662502d2716931320a41051872883942),(92,p 0x2141cd428316358a3262502d2716931320a41051872883942),(1389,p 0x2139cd3663165494a0314a)] ?_
  decide +kernel

theorem step154513 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,14,9,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154514 : Forces 17 181 18 [1,3,8,17,16,10,15,6,0,14,9,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step154515 : Forces 17 181 18 [1,3,8,0,16,10,15,6,17,14,9,0,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step154516 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,14,9,17,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step171727 : Forces 17 181 19 [1,3,8,0,16,10,15,6,0,14,9,0,13,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a3262502d2714930949478c41862083102),(4,p 0x21418b1ac5192d2816938a49878c41862083102),(12,p 0x21398b1ac5192d2814938949878c41852082902),(8,p 0xd98c58c628b94940949c58841842082102),(4,p 0xc98c58a4a42108),(2,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step171728 : Forces 17 181 19 [1,3,8,18,16,10,15,6,0,14,9,0,13,17,5,2] [] Required := by
  refine collision 0 4 12 14 30 ?_
  decide +kernel

theorem step171729 : Forces 17 181 19 [1,3,8,0,16,10,15,6,18,14,9,0,13,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step171730 : Forces 17 181 19 [1,3,8,0,16,10,15,6,0,14,9,18,13,17,5,2] [] Required := by
  refine collision 5 8 11 13 31 ?_
  decide +kernel

theorem step154517 : Forces 17 181 18 [1,3,8,0,16,10,15,6,0,14,9,0,13,17,5,2] [] Required := by
  refine splitGap ?_ step171727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171729⟩, True.intro⟩, True.intro⟩, step171730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127286 : Forces 17 181 17 [1,3,8,0,16,10,15,6,0,14,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step154513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154515⟩, True.intro⟩, True.intro⟩, step154516⟩, True.intro⟩, step154517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127287 : Forces 17 181 17 [1,3,8,0,0,10,15,6,16,14,9,0,13,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8507350a0c58d628631231882678c41862083102),(104,p 0x2141cd366b16318a2268a41852082902),(729,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step127288 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,14,9,16,13,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step127289 : Forces 17 181 17 [1,3,8,0,0,10,15,6,0,14,9,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100802 : Forces 17 181 16 [1,3,8,0,0,10,15,6,0,14,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step127284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127285⟩, step127286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127287⟩, True.intro⟩, True.intro⟩, step127288⟩, True.intro⟩, step127289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100803 : Forces 17 181 16 [1,3,8,0,0,10,0,6,15,14,9,0,13,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step127290 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,14,9,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step127291 : Forces 17 181 17 [1,3,8,16,0,10,0,6,0,14,9,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step127292 : Forces 17 181 17 [1,3,8,0,16,10,0,6,0,14,9,15,13,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0e690730839664c4a0b94730939478c41862083102),(263,p 0x10a0e6907307b9664b4a0a92730839468c41862083102),(790,p 0xe73839ce)] ?_
  decide +kernel

theorem step154518 : Forces 17 181 18 [1,3,8,0,0,10,16,6,0,14,9,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154519 : Forces 17 181 18 [1,3,8,17,0,10,16,6,0,14,9,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step154520 : Forces 17 181 18 [1,3,8,0,17,10,16,6,0,14,9,15,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e599312816938a49878c41862083102)] ?_
  decide +kernel

theorem step154521 : Forces 17 181 18 [1,3,8,0,0,10,16,6,17,14,9,15,13,0,5,2] [] Required := by
  refine collision 7 10 10 13 37 ?_
  decide +kernel

theorem step154522 : Forces 17 181 18 [1,3,8,0,0,10,16,6,0,14,9,15,13,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step127293 : Forces 17 181 17 [1,3,8,0,0,10,16,6,0,14,9,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step154518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154519⟩, step154520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127294 : Forces 17 181 17 [1,3,8,0,0,10,0,6,16,14,9,15,13,0,5,2] [] Required := by
  refine priced 9996 [(102,p 0x850734839841cb1ee51728e62688e41862083102),(204,p 0x42839a41cc20e59728e62678c41862083102),(170,p 0x42839a41cc20e59728e62278c41862083102),(102,p 0x2141cd20e61524e62268c41852082902),(136,p 0x2141cd20e61524e62268a41852082902),(170,p 0x10a0e69320e61e58841842082102),(68,p 0x10a0e69120e61a58841842082102),(170,p 0x839c20e7162108)] ?_
  decide +kernel

theorem step127295 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,14,9,15,13,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100804 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,14,9,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step127290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127291⟩, step127292⟩, True.intro⟩, step127293⟩, True.intro⟩, step127294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127296 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,14,9,0,13,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step127297 : Forces 17 181 17 [1,3,8,16,0,10,0,6,0,14,9,0,13,15,5,2] [] Required := by
  refine collision 0 4 12 14 28 ?_
  decide +kernel

theorem step154523 : Forces 17 181 18 [1,3,8,0,16,10,0,6,0,14,9,0,13,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154524 : Forces 17 181 18 [1,3,8,17,16,10,0,6,0,14,9,0,13,15,5,2] [] Required := by
  refine collision 3 5 12 15 33 ?_
  decide +kernel

theorem step154525 : Forces 17 181 18 [1,3,8,0,16,10,17,6,0,14,9,0,13,15,5,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step154526 : Forces 17 181 18 [1,3,8,0,16,10,0,6,17,14,9,0,13,15,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step154527 : Forces 17 181 18 [1,3,8,0,16,10,0,6,0,14,9,17,13,15,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step127298 : Forces 17 181 17 [1,3,8,0,16,10,0,6,0,14,9,0,13,15,5,2] [] Required := by
  refine splitGap ?_ step154523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154524⟩, True.intro⟩, True.intro⟩, step154525⟩, True.intro⟩, step154526⟩, True.intro⟩, True.intro⟩, step154527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127299 : Forces 17 181 17 [1,3,8,0,0,10,16,6,0,14,9,0,13,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127300 : Forces 17 181 17 [1,3,8,0,0,10,0,6,16,14,9,0,13,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127301 : Forces 17 181 17 [1,3,8,0,0,10,0,6,0,14,9,16,13,15,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(277,p 0xa94941120e61a48841842082102),(556,p 0xa92941120e61a48841842082102),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step100805 : Forces 17 181 16 [1,3,8,0,0,10,0,6,0,14,9,0,13,15,5,2] [] Required := by
  refine splitGap ?_ step127296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127297⟩, step127298⟩, True.intro⟩, step127299⟩, True.intro⟩, step127300⟩, True.intro⟩, True.intro⟩, step127301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80641 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,14,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step100799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100800⟩, step100801⟩, True.intro⟩, step100802⟩, True.intro⟩, step100803⟩, True.intro⟩, True.intro⟩, step100804⟩, True.intro⟩, step100805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80642 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,0,9,14,13,0,5,2] [] Required := by
  refine priced 28 [(2,p 0x850734839841cb36c98941728e62278c41862083102),(1,p 0x84e734ba64a504483986922106)] ?_
  decide +kernel

theorem step80643 : Forces 17 181 15 [1,3,8,0,0,10,0,6,0,0,9,0,13,14,5,2] [] Required := by
  refine priced 10000 [(500,p 0x213d8b36c96941524e62268c41862083102),(833,p 0x1b318b2ea92941120e61a48841842082102),(667,p 0x19318b2e99294111ce61a2108),(167,p 0x318c2a992940739c294a),(833,p 0x5494a4294a)] ?_
  decide +kernel

theorem step64003 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,0,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step80636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80637⟩, step80638⟩, True.intro⟩, step80639⟩, True.intro⟩, step80640⟩, step80641⟩, True.intro⟩, step80642⟩, True.intro⟩, step80643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64004 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,0,9,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step9047 : Forces 17 181 11 [1,3,8,0,0,0,10,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xeb663185494a46962108)] ?_
  decide +kernel

theorem step9048 : Forces 17 181 11 [1,3,8,0,0,0,0,6,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(559,p 0x21861418b36629231482eaa678c41862083102),(24,p 0x2185d358b325a922d48269a268a41852082902),(97,p 0x2185d358b325a922d482689e58a41852082902),(25,p 0x2185b358b325a9229482689e58a41852082902),(24,p 0x2185b358b325a9229482689e58841842082102),(97,p 0x2185b358b325a9229482689a58841842082102),(146,p 0x2185b318b2e5a9229482689a58841842082102),(73,p 0x10b66318294a226962108),(134,p 0x10b66318294a1e6962108),(73,p 0x3ad98c60a52879a294a)] ?_
  decide +kernel

theorem step64005 : Forces 17 181 14 [1,3,8,0,0,0,0,6,0,10,9,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51931282eaa678c41862083102),(4,p 0x21861418b1ac5192d282eaa278c41862083102),(12,p 0x21861398b1ac5192d282a9a278c41852082902),(8,p 0x2185b318b18c51729282689e58841842082102),(4,p 0x42db2631629292279a2108),(2,p 0x10b6631825291e6962108)] ?_
  decide +kernel

theorem step64006 : Forces 17 181 14 [1,3,8,13,0,0,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x10c2e9ac58d628b96941344f18a40c51852882942),(527,p 0x10c2d9ac58c628b96941344d18a40a51852882942),(526,p 0x42db663165494a089e314a),(526,p 0x10b6c98c58a4a489e294a),(1053,p 0x1b318c1e318c)] ?_
  decide +kernel

theorem step80644 : Forces 17 181 15 [1,3,8,0,13,0,0,6,0,10,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941754931478c41862083102),(4,p 0x10c30a0c58d628c96941754831478c41862083102),(12,p 0x10c309cc58d628c9694154c831478c41852082902),(8,p 0x10c2d98c58c628b94941344731458841842082102),(4,p 0x216d9318b1494913c63142108),(2,p 0x216cc6304a523c63182108)] ?_
  decide +kernel

theorem step80645 : Forces 17 181 15 [1,3,8,14,13,0,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0baa498a1cc40c61863083182),(4,p 0x86185062c6b1464b4a0baa418a1cc40c61863083182),(12,p 0x21861398b1ac5192d282a99062873103186),(8,p 0x8616cc62c63145ca4a09a2398a),(4,p 0x10b6c98c58a4a489e318a),(2,p 0x10b6631825291e318c)] ?_
  decide +kernel

theorem step100806 : Forces 17 181 16 [1,3,8,0,13,14,0,6,0,10,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step100807 : Forces 17 181 16 [1,3,8,15,13,14,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step127302 : Forces 17 181 17 [1,3,8,0,13,14,15,6,0,10,9,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430c28316358a3262502d2714930949478c41862083102),(4,p 0x21861418b1ac5192d2816938a49878c41862083102),(12,p 0x21861398b1ac5192d2814938949878c41852082902),(8,p 0x10c2d98c58c628b94940949c58841842082102),(4,p 0x10b6c98c58a4a42108),(2,p 0x42d98c6094a42108)] ?_
  decide +kernel

theorem step127303 : Forces 17 181 17 [1,3,8,16,13,14,15,6,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 29 ?_
  decide +kernel

theorem step127304 : Forces 17 181 17 [1,3,8,0,13,14,15,6,16,10,9,0,0,0,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step127305 : Forces 17 181 17 [1,3,8,0,13,14,15,6,0,10,9,16,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step127306 : Forces 17 181 17 [1,3,8,0,13,14,15,6,0,10,9,0,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x850734e9ac58d628b96940a49c68a41852082902),(1,p 0x1ce70c6304a52),(1,p 0xe7386318)] ?_
  decide +kernel

theorem step127307 : Forces 17 181 17 [1,3,8,0,13,14,15,6,0,10,9,0,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step100808 : Forces 17 181 16 [1,3,8,0,13,14,15,6,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step127302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127304⟩, True.intro⟩, True.intro⟩, step127305⟩, step127306⟩, step127307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100809 : Forces 17 181 16 [1,3,8,0,13,14,0,6,15,10,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(586,p 0x430c28316358a18c48c620b94730939478c41862083102),(73,p 0x10c2d9ac58c628990730739468a41852082902),(220,p 0x10c2d98c58c628990730739458841842082102),(73,p 0x8616cc62c63144c839858841842082102),(257,p 0x42d98c60739c2108)] ?_
  decide +kernel

theorem step127308 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,10,9,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x430a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x10c26b585ca4a0990730739458841842082102),(4,p 0x84d6b452524473982108),(2,p 0x2135ad12948739c2108)] ?_
  decide +kernel

theorem step127309 : Forces 17 181 17 [1,3,8,16,13,14,0,6,0,10,9,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step154528 : Forces 17 181 18 [1,3,8,0,13,14,16,6,0,10,9,15,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154529 : Forces 17 181 18 [1,3,8,17,13,14,16,6,0,10,9,15,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 30 ?_
  decide +kernel

theorem step154530 : Forces 17 181 18 [1,3,8,0,13,14,16,6,17,10,9,15,0,0,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step154531 : Forces 17 181 18 [1,3,8,0,13,14,16,6,0,10,9,15,17,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x42839a41cc1ce599312816938949868c41862083102)] ?_
  decide +kernel

theorem step154532 : Forces 17 181 18 [1,3,8,0,13,14,16,6,0,10,9,15,0,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step127310 : Forces 17 181 17 [1,3,8,0,13,14,16,6,0,10,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step154528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154531⟩, step154532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127311 : Forces 17 181 17 [1,3,8,0,13,14,0,6,16,10,9,15,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x86141ac20d58d6a8b94730939478c41862083102)] ?_
  decide +kernel

theorem step127312 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,10,9,15,16,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730739664b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step127313 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,10,9,15,0,16,5,2] [] Required := by
  refine priced 9998 [(238,p 0x10a0d6106ac6b5464c4a0b94730839468c41862083102),(238,p 0x10a0d60f6ac6b5464c4a0b92730839468c41862083102),(238,p 0x10a0d60e6ac6b5464c4a0a92730839468c41862083102),(1429,p 0x35ad12948839c2108)] ?_
  decide +kernel

theorem step100810 : Forces 17 181 16 [1,3,8,0,13,14,0,6,0,10,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step127308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127309⟩, True.intro⟩, True.intro⟩, step127310⟩, True.intro⟩, step127311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127312⟩, step127313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127314 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,10,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127315 : Forces 17 181 17 [1,3,8,16,13,14,0,6,0,10,9,0,15,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step127316 : Forces 17 181 17 [1,3,8,0,13,14,16,6,0,10,9,0,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x850734e9ac58d628b96940a49c68a41852082902),(1,p 0x1ce70c6304a52),(1,p 0xe7386318)] ?_
  decide +kernel

theorem step127317 : Forces 17 181 17 [1,3,8,0,13,14,0,6,16,10,9,0,15,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd427b16358a18c48c620b94730839468c41862083102),(1,p 0x850734d98c58c628990730739458841842082102)] ?_
  decide +kernel

theorem step127318 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,10,9,16,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730739664b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step154533 : Forces 17 181 18 [1,3,8,0,13,14,0,6,0,10,9,0,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154534 : Forces 17 181 18 [1,3,8,17,13,14,0,6,0,10,9,0,15,16,5,2] [] Required := by
  refine collision 2 5 12 16 38 ?_
  decide +kernel

theorem step154535 : Forces 17 181 18 [1,3,8,0,13,14,17,6,0,10,9,0,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154536 : Forces 17 181 18 [1,3,8,0,13,14,0,6,17,10,9,0,15,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154537 : Forces 17 181 18 [1,3,8,0,13,14,0,6,0,10,9,17,15,16,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step127319 : Forces 17 181 17 [1,3,8,0,13,14,0,6,0,10,9,0,15,16,5,2] [] Required := by
  refine splitGap ?_ step154533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154534⟩, True.intro⟩, True.intro⟩, step154535⟩, True.intro⟩, step154536⟩, True.intro⟩, True.intro⟩, step154537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100811 : Forces 17 181 16 [1,3,8,0,13,14,0,6,0,10,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127315⟩, True.intro⟩, True.intro⟩, step127316⟩, True.intro⟩, step127317⟩, True.intro⟩, True.intro⟩, step127318⟩, True.intro⟩, step127319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100812 : Forces 17 181 16 [1,3,8,0,13,14,0,6,0,10,9,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step80646 : Forces 17 181 15 [1,3,8,0,13,14,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100807⟩, True.intro⟩, True.intro⟩, step100808⟩, True.intro⟩, step100809⟩, True.intro⟩, True.intro⟩, step100810⟩, step100811⟩, step100812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80647 : Forces 17 181 15 [1,3,8,0,13,0,14,6,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x86174d62c6b145cb4a0524e44831468a41852082902),(1,p 0x7db318c1294863182108),(1,p 0x3ad98c6094a4318c),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step80648 : Forces 17 181 15 [1,3,8,0,13,0,0,6,14,10,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(458,p 0x86185062c6b14318918c41754931478c41862083102),(153,p 0x430ba6b16358a18c49544731468c41852082902),(458,p 0x2185b318b18c51344731458841842082102),(229,p 0x10b663183c63182108)] ?_
  decide +kernel

theorem step80649 : Forces 17 181 15 [1,3,8,0,13,0,0,6,0,10,9,14,0,0,5,2] [] Required := by
  refine priced 10000 [(638,p 0x86141ac1cd58d6a8c9894174c831468c41862083102),(213,p 0x86139ac1ad58d6a8c96941544831468a41852082902),(426,p 0x84d6b44a524463182108),(851,p 0x1d35ad1e318c),(212,p 0x1e318c)] ?_
  decide +kernel

theorem step80650 : Forces 17 181 15 [1,3,8,0,13,0,0,6,0,10,9,0,14,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x85073509ac58d628b96941544831468a41852082902),(588,p 0x850734e9ac58d628b96941544831458a41852082902),(589,p 0xe738631825291e318c)] ?_
  decide +kernel

theorem step80651 : Forces 17 181 15 [1,3,8,0,13,0,0,6,0,10,9,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step64007 : Forces 17 181 14 [1,3,8,0,13,0,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80645⟩, True.intro⟩, step80646⟩, step80647⟩, True.intro⟩, step80648⟩, True.intro⟩, True.intro⟩, step80649⟩, step80650⟩, step80651⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
