import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25197 : Forces 14 118 11 [1,6,9,0,0,4,0,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step25198 : Forces 14 118 11 [1,6,9,10,0,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step46758 : Forces 14 118 12 [1,6,9,0,10,4,0,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step46759 : Forces 14 118 12 [1,6,9,11,10,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step46760 : Forces 14 118 12 [1,6,9,0,10,4,11,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85254 : Forces 14 118 13 [1,6,9,0,10,4,0,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85255 : Forces 14 118 13 [1,6,9,12,10,4,0,11,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85256 : Forces 14 118 13 [1,6,9,0,10,4,12,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step132235 : Forces 14 118 14 [1,6,9,0,10,4,0,11,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132236 : Forces 14 118 14 [1,6,9,13,10,4,0,11,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step186370 : Forces 14 118 19 [1,6,9,0,10,4,13,11,12,8,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186371 : Forces 14 118 19 [1,6,9,18,10,4,13,11,12,8,0,2,3] [] Required := by
  refine collision 0 5 6 10 44 ?_
  decide +kernel

theorem step186372 : Forces 14 118 19 [1,6,9,0,10,4,13,11,12,8,18,2,3] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step184860 : Forces 14 118 18 [1,6,9,0,10,4,13,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step186370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180604 : Forces 14 118 17 [1,6,9,0,10,4,13,11,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step184860
  decide +kernel

theorem step173536 : Forces 14 118 16 [1,6,9,0,10,4,13,11,12,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180604
  decide +kernel

theorem step160360 : Forces 14 118 15 [1,6,9,0,10,4,13,11,12,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173536
  decide +kernel

theorem step132237 : Forces 14 118 14 [1,6,9,0,10,4,13,11,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step160360
  decide +kernel

theorem step132238 : Forces 14 118 14 [1,6,9,0,10,4,0,11,12,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85257 : Forces 14 118 13 [1,6,9,0,10,4,0,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step132235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132236⟩, True.intro⟩, True.intro⟩, step132237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85258 : Forces 14 118 13 [1,6,9,0,10,4,0,11,0,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46761 : Forces 14 118 12 [1,6,9,0,10,4,0,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85255⟩, True.intro⟩, True.intro⟩, step85256⟩, True.intro⟩, step85257⟩, True.intro⟩, step85258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85259 : Forces 14 118 13 [1,6,9,0,10,4,0,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step85260 : Forces 14 118 13 [1,6,9,12,10,4,0,0,11,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step85261 : Forces 14 118 13 [1,6,9,0,10,4,12,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85262 : Forces 14 118 13 [1,6,9,0,10,4,0,12,11,8,0,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48d5a0a94730939478c41862083102),(715,p 0x62d63c73982108)] ?_
  decide +kernel

theorem step85263 : Forces 14 118 13 [1,6,9,0,10,4,0,0,11,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46762 : Forces 14 118 12 [1,6,9,0,10,4,0,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85260⟩, True.intro⟩, True.intro⟩, step85261⟩, step85262⟩, True.intro⟩, True.intro⟩, step85263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46763 : Forces 14 118 12 [1,6,9,0,10,4,0,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25199 : Forces 14 118 11 [1,6,9,0,10,4,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46759⟩, True.intro⟩, True.intro⟩, step46760⟩, step46761⟩, step46762⟩, True.intro⟩, step46763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46764 : Forces 14 118 12 [1,6,9,0,0,4,10,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step46765 : Forces 14 118 12 [1,6,9,11,0,4,10,0,0,8,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46766 : Forces 14 118 12 [1,6,9,0,11,4,10,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step85264 : Forces 14 118 13 [1,6,9,0,0,4,10,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85265 : Forces 14 118 13 [1,6,9,12,0,4,10,11,0,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step85266 : Forces 14 118 13 [1,6,9,0,12,4,10,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step132239 : Forces 14 118 14 [1,6,9,0,0,4,10,11,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step132240 : Forces 14 118 14 [1,6,9,13,0,4,10,11,12,8,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1e3148),(1666,p 0x294a)] ?_
  decide +kernel

theorem step186373 : Forces 14 118 19 [1,6,9,0,13,4,10,11,12,8,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186374 : Forces 14 118 19 [1,6,9,18,13,4,10,11,12,8,0,2,3] [] Required := by
  refine collision 3 5 7 10 31 ?_
  decide +kernel

theorem step186375 : Forces 14 118 19 [1,6,9,0,13,4,10,11,12,8,18,2,3] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step184861 : Forces 14 118 18 [1,6,9,0,13,4,10,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step186373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180605 : Forces 14 118 17 [1,6,9,0,13,4,10,11,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step184861
  decide +kernel

theorem step173537 : Forces 14 118 16 [1,6,9,0,13,4,10,11,12,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180605
  decide +kernel

theorem step160361 : Forces 14 118 15 [1,6,9,0,13,4,10,11,12,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173537
  decide +kernel

theorem step132241 : Forces 14 118 14 [1,6,9,0,13,4,10,11,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step160361
  decide +kernel

theorem step132242 : Forces 14 118 14 [1,6,9,0,0,4,10,11,12,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85267 : Forces 14 118 13 [1,6,9,0,0,4,10,11,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step132239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132240⟩, step132241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85268 : Forces 14 118 13 [1,6,9,0,0,4,10,11,0,8,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46767 : Forces 14 118 12 [1,6,9,0,0,4,10,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85265⟩, step85266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85267⟩, True.intro⟩, step85268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85269 : Forces 14 118 13 [1,6,9,0,0,4,10,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step85270 : Forces 14 118 13 [1,6,9,12,0,4,10,0,11,8,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x1b356a1ab49529071483111ca40c51862883142),(3,p 0x1b356a2a4a0e21061e3148),(1,p 0x1b356a2a420e21061e3148)] ?_
  decide +kernel

theorem step85271 : Forces 14 118 13 [1,6,9,0,12,4,10,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step132243 : Forces 14 118 14 [1,6,9,0,0,4,10,12,11,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step132244 : Forces 14 118 14 [1,6,9,13,0,4,10,12,11,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step186376 : Forces 14 118 19 [1,6,9,0,13,4,10,12,11,8,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186377 : Forces 14 118 19 [1,6,9,18,13,4,10,12,11,8,0,2,3] [] Required := by
  refine collision 3 5 7 10 31 ?_
  decide +kernel

theorem step186378 : Forces 14 118 19 [1,6,9,0,13,4,10,12,11,8,18,2,3] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step184862 : Forces 14 118 18 [1,6,9,0,13,4,10,12,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step186376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180606 : Forces 14 118 17 [1,6,9,0,13,4,10,12,11,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step184862
  decide +kernel

theorem step173538 : Forces 14 118 16 [1,6,9,0,13,4,10,12,11,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180606
  decide +kernel

theorem step160362 : Forces 14 118 15 [1,6,9,0,13,4,10,12,11,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173538
  decide +kernel

theorem step132245 : Forces 14 118 14 [1,6,9,0,13,4,10,12,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step160362
  decide +kernel

theorem step132246 : Forces 14 118 14 [1,6,9,0,0,4,10,12,11,8,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step85272 : Forces 14 118 13 [1,6,9,0,0,4,10,12,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step132243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132244⟩, step132245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85273 : Forces 14 118 13 [1,6,9,0,0,4,10,0,11,8,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46768 : Forces 14 118 12 [1,6,9,0,0,4,10,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85270⟩, step85271⟩, True.intro⟩, True.intro⟩, step85272⟩, True.intro⟩, True.intro⟩, step85273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46769 : Forces 14 118 12 [1,6,9,0,0,4,10,0,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25200 : Forces 14 118 11 [1,6,9,0,0,4,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46765⟩, step46766⟩, True.intro⟩, True.intro⟩, step46767⟩, step46768⟩, True.intro⟩, step46769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46770 : Forces 14 118 12 [1,6,9,0,0,4,0,10,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46771 : Forces 14 118 12 [1,6,9,11,0,4,0,10,0,8,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step46772 : Forces 14 118 12 [1,6,9,0,11,4,0,10,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46773 : Forces 14 118 12 [1,6,9,0,0,4,11,10,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85274 : Forces 14 118 13 [1,6,9,0,0,4,0,10,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85275 : Forces 14 118 13 [1,6,9,12,0,4,0,10,11,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step85276 : Forces 14 118 13 [1,6,9,0,12,4,0,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85277 : Forces 14 118 13 [1,6,9,0,0,4,12,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85278 : Forces 14 118 13 [1,6,9,0,0,4,0,10,11,8,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step46774 : Forces 14 118 12 [1,6,9,0,0,4,0,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85275⟩, step85276⟩, True.intro⟩, step85277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46775 : Forces 14 118 12 [1,6,9,0,0,4,0,10,0,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25201 : Forces 14 118 11 [1,6,9,0,0,4,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46771⟩, step46772⟩, True.intro⟩, step46773⟩, True.intro⟩, step46774⟩, True.intro⟩, step46775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46776 : Forces 14 118 12 [1,6,9,0,0,4,0,0,10,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step85279 : Forces 14 118 13 [1,6,9,11,0,4,0,0,10,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step85280 : Forces 14 118 13 [1,6,9,11,12,4,0,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85281 : Forces 14 118 13 [1,6,9,11,0,4,12,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85282 : Forces 14 118 13 [1,6,9,11,0,4,0,12,10,8,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(869,p 0xd9ab51320e61e3148)] ?_
  decide +kernel

theorem step85283 : Forces 14 118 13 [1,6,9,11,0,4,0,0,10,8,12,2,3] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step46777 : Forces 14 118 12 [1,6,9,11,0,4,0,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step85279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85280⟩, True.intro⟩, step85281⟩, step85282⟩, True.intro⟩, True.intro⟩, step85283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46778 : Forces 14 118 12 [1,6,9,0,11,4,0,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step46779 : Forces 14 118 12 [1,6,9,0,0,4,11,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85284 : Forces 14 118 13 [1,6,9,0,0,4,0,11,10,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85285 : Forces 14 118 13 [1,6,9,12,0,4,0,11,10,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step85286 : Forces 14 118 13 [1,6,9,0,12,4,0,11,10,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step85287 : Forces 14 118 13 [1,6,9,0,0,4,12,11,10,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85288 : Forces 14 118 13 [1,6,9,0,0,4,0,11,10,8,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step46780 : Forces 14 118 12 [1,6,9,0,0,4,0,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step85284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85285⟩, step85286⟩, True.intro⟩, step85287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46781 : Forces 14 118 12 [1,6,9,0,0,4,0,0,10,8,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25202 : Forces 14 118 11 [1,6,9,0,0,4,0,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step46776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46777⟩, step46778⟩, True.intro⟩, step46779⟩, step46780⟩, True.intro⟩, True.intro⟩, step46781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25203 : Forces 14 118 11 [1,6,9,0,0,4,0,0,0,8,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13298 : Forces 14 118 10 [1,6,9,0,0,4,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25198⟩, step25199⟩, True.intro⟩, step25200⟩, step25201⟩, step25202⟩, True.intro⟩, step25203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25204 : Forces 14 118 11 [1,6,0,9,0,4,0,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step25205 : Forces 14 118 11 [1,6,10,9,0,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step25206 : Forces 14 118 11 [1,6,0,9,10,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x6cd5a8daea92730839441c834518828c2),(406,p 0x6cd5a8daea92730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c834518828c2),(135,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step46782 : Forces 14 118 12 [1,6,0,9,0,4,10,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step46783 : Forces 14 118 12 [1,6,11,9,0,4,10,0,0,8,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46784 : Forces 14 118 12 [1,6,0,9,11,4,10,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46d7290714830941442083c618830c2),(790,p 0xd9ab5154c841c420c24318818c2),(789,p 0x4a52)] ?_
  decide +kernel

theorem step46785 : Forces 14 118 12 [1,6,0,9,0,4,10,11,0,8,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step46786 : Forces 14 118 12 [1,6,0,9,0,4,10,0,11,8,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad435692a520e290622394834518828c2),(435,p 0x366ad431692a4a0e25061e39482c418820c2),(434,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46787 : Forces 14 118 12 [1,6,0,9,0,4,10,0,0,8,11,2,3] [] Required := by
  refine priced 13 [(1,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xaaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25207 : Forces 14 118 11 [1,6,0,9,0,4,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46783⟩, True.intro⟩, step46784⟩, True.intro⟩, True.intro⟩, step46785⟩, step46786⟩, True.intro⟩, step46787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25208 : Forces 14 118 11 [1,6,0,9,0,4,0,10,0,8,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step25209 : Forces 14 118 11 [1,6,0,9,0,4,0,0,10,8,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step25210 : Forces 14 118 11 [1,6,0,9,0,4,0,0,0,8,10,2,3] [] Required := by
  refine priced 10001 [(698,p 0x1b55120e61e394824418820c2),(232,p 0x194d120e61e394824418820c2),(698,p 0x194d120e61e314824418820c2),(232,p 0x2689e39cc34529018c6),(233,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step13299 : Forces 14 118 10 [1,6,0,9,0,4,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25205⟩, True.intro⟩, step25206⟩, True.intro⟩, step25207⟩, step25208⟩, step25209⟩, True.intro⟩, step25210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25211 : Forces 14 118 11 [1,6,0,0,9,4,0,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step46788 : Forces 14 118 12 [1,6,10,0,9,4,0,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step46789 : Forces 14 118 12 [1,6,10,11,9,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step85289 : Forces 14 118 13 [1,6,10,0,9,4,11,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85290 : Forces 14 118 13 [1,6,10,12,9,4,11,0,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step160363 : Forces 14 118 15 [1,6,10,0,9,4,11,12,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160364 : Forces 14 118 15 [1,6,10,14,9,4,11,12,0,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step186379 : Forces 14 118 19 [1,6,10,0,9,4,11,12,14,8,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186380 : Forces 14 118 19 [1,6,10,18,9,4,11,12,14,8,0,2,3] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step186381 : Forces 14 118 19 [1,6,10,0,9,4,11,12,14,8,18,2,3] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step184863 : Forces 14 118 18 [1,6,10,0,9,4,11,12,14,8,0,2,3] [] Required := by
  refine splitGap ?_ step186379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180607 : Forces 14 118 17 [1,6,10,0,9,4,11,12,14,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step184863
  decide +kernel

theorem step173539 : Forces 14 118 16 [1,6,10,0,9,4,11,12,14,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step180607
  decide +kernel

theorem step160365 : Forces 14 118 15 [1,6,10,0,9,4,11,12,14,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step173539
  decide +kernel

theorem step160366 : Forces 14 118 15 [1,6,10,0,9,4,11,12,0,8,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132247 : Forces 14 118 14 [1,6,10,0,9,4,11,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160365⟩, True.intro⟩, step160366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85291 : Forces 14 118 13 [1,6,10,0,9,4,11,12,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step132247
  decide +kernel

theorem step85292 : Forces 14 118 13 [1,6,10,0,9,4,11,0,12,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a1ab499290714830941478e41862083102),(2,p 0x18b5884202108),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step85293 : Forces 14 118 13 [1,6,10,0,9,4,11,0,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46790 : Forces 14 118 12 [1,6,10,0,9,4,11,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85291⟩, step85292⟩, True.intro⟩, step85293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85294 : Forces 14 118 13 [1,6,10,0,9,4,0,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85295 : Forces 14 118 13 [1,6,10,12,9,4,0,11,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85296 : Forces 14 118 13 [1,6,10,0,9,4,12,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85297 : Forces 14 118 13 [1,6,10,0,9,4,0,11,12,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85298 : Forces 14 118 13 [1,6,10,0,9,4,0,11,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46791 : Forces 14 118 12 [1,6,10,0,9,4,0,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85295⟩, True.intro⟩, True.intro⟩, step85296⟩, True.intro⟩, step85297⟩, True.intro⟩, step85298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46792 : Forces 14 118 12 [1,6,10,0,9,4,0,0,11,8,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366ad4356932a94730939478c41862083102),(715,p 0x1ab5913c73982108)] ?_
  decide +kernel

theorem step46793 : Forces 14 118 12 [1,6,10,0,9,4,0,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25212 : Forces 14 118 11 [1,6,10,0,9,4,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46789⟩, True.intro⟩, True.intro⟩, step46790⟩, step46791⟩, step46792⟩, True.intro⟩, step46793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25213 : Forces 14 118 11 [1,6,0,10,9,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x6cd5a8daea92730839441c834518828c2),(406,p 0x6cd5a8daea92730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c834518828c2),(135,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step46794 : Forces 14 118 12 [1,6,0,0,9,4,10,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step85299 : Forces 14 118 13 [1,6,11,0,9,4,10,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85300 : Forces 14 118 13 [1,6,11,12,9,4,10,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step85301 : Forces 14 118 13 [1,6,11,0,9,4,10,12,0,8,0,2,3] [] Required := by
  refine priced 10002 [(435,p 0x1b356a366250292714930949488e41862083102),(869,p 0xd9ab51525281a2106),(1305,p 0x4a52)] ?_
  decide +kernel

theorem step85302 : Forces 14 118 13 [1,6,11,0,9,4,10,0,12,8,0,2,3] [] Required := by
  refine priced 9998 [(588,p 0x1b356a1ab495290714830941478c41862083102),(2353,p 0x18b5884202108),(1177,p 0x4210)] ?_
  decide +kernel

theorem step85303 : Forces 14 118 13 [1,6,11,0,9,4,10,0,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46795 : Forces 14 118 12 [1,6,11,0,9,4,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85301⟩, step85302⟩, True.intro⟩, step85303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46796 : Forces 14 118 12 [1,6,0,11,9,4,10,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46d7290714830941442083c618830c2),(790,p 0xd9ab5154c841c420c24318818c2),(789,p 0x4a52)] ?_
  decide +kernel

theorem step46797 : Forces 14 118 12 [1,6,0,0,9,4,10,11,0,8,0,2,3] [] Required := by
  refine priced 9996 [(180,p 0x366ad46cd4a0524e29261492913c618830c2),(270,p 0x366ad46cc4a0524e29261292913c618830c2),(811,p 0x6cd5a8a92940d24318818c2),(901,p 0x94a418c6)] ?_
  decide +kernel

theorem step85304 : Forces 14 118 13 [1,6,0,0,9,4,10,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step85305 : Forces 14 118 13 [1,6,12,0,9,4,10,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step85306 : Forces 14 118 13 [1,6,0,12,9,4,10,0,11,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step85307 : Forces 14 118 13 [1,6,0,0,9,4,10,12,11,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step85308 : Forces 14 118 13 [1,6,0,0,9,4,10,0,11,8,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step46798 : Forces 14 118 12 [1,6,0,0,9,4,10,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85305⟩, step85306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85307⟩, True.intro⟩, True.intro⟩, step85308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46799 : Forces 14 118 12 [1,6,0,0,9,4,10,0,0,8,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step25214 : Forces 14 118 11 [1,6,0,0,9,4,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46795⟩, step46796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46797⟩, step46798⟩, True.intro⟩, step46799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46800 : Forces 14 118 12 [1,6,0,0,9,4,0,10,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step85309 : Forces 14 118 13 [1,6,11,0,9,4,0,10,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85310 : Forces 14 118 13 [1,6,11,12,9,4,0,10,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step160367 : Forces 14 118 15 [1,6,11,0,9,4,12,10,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160368 : Forces 14 118 15 [1,6,11,14,9,4,12,10,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step160369 : Forces 14 118 15 [1,6,11,0,9,4,12,10,14,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step160370 : Forces 14 118 15 [1,6,11,0,9,4,12,10,0,8,14,2,3] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step132248 : Forces 14 118 14 [1,6,11,0,9,4,12,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160369⟩, True.intro⟩, step160370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85311 : Forces 14 118 13 [1,6,11,0,9,4,12,10,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step132248
  decide +kernel

theorem step85312 : Forces 14 118 13 [1,6,11,0,9,4,0,10,12,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85313 : Forces 14 118 13 [1,6,11,0,9,4,0,10,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46801 : Forces 14 118 12 [1,6,11,0,9,4,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85310⟩, True.intro⟩, True.intro⟩, step85311⟩, True.intro⟩, step85312⟩, True.intro⟩, step85313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46802 : Forces 14 118 12 [1,6,0,11,9,4,0,10,0,8,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46803 : Forces 14 118 12 [1,6,0,0,9,4,11,10,0,8,0,2,3] [] Required := by
  refine priced 42 [(2,p 0x366ad46cd4a0524e29261292913c618830c2),(3,p 0x6cd5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step46804 : Forces 14 118 12 [1,6,0,0,9,4,0,10,11,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step46805 : Forces 14 118 12 [1,6,0,0,9,4,0,10,0,8,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step25215 : Forces 14 118 11 [1,6,0,0,9,4,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46801⟩, step46802⟩, True.intro⟩, True.intro⟩, step46803⟩, True.intro⟩, step46804⟩, True.intro⟩, step46805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46806 : Forces 14 118 12 [1,6,0,0,9,4,0,0,10,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step46807 : Forces 14 118 12 [1,6,11,0,9,4,0,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step46808 : Forces 14 118 12 [1,6,0,11,9,4,0,0,10,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step85314 : Forces 14 118 13 [1,6,0,0,9,4,11,0,10,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step85315 : Forces 14 118 13 [1,6,12,0,9,4,11,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step85316 : Forces 14 118 13 [1,6,0,12,9,4,11,0,10,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step85317 : Forces 14 118 13 [1,6,0,0,9,4,11,12,10,8,0,2,3] [] Required := by
  refine priced 9997 [(645,p 0x6cd5a86ad2356818b3913c618830c2),(161,p 0xd9ab50b1c318818c2)] ?_
  decide +kernel

theorem step85318 : Forces 14 118 13 [1,6,0,0,9,4,11,0,10,8,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step46809 : Forces 14 118 12 [1,6,0,0,9,4,11,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step85314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85315⟩, step85316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85317⟩, True.intro⟩, True.intro⟩, step85318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46810 : Forces 14 118 12 [1,6,0,0,9,4,0,11,10,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step46811 : Forces 14 118 12 [1,6,0,0,9,4,0,0,10,8,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step25216 : Forces 14 118 11 [1,6,0,0,9,4,0,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step46806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46807⟩, step46808⟩, True.intro⟩, True.intro⟩, step46809⟩, step46810⟩, True.intro⟩, True.intro⟩, step46811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25217 : Forces 14 118 11 [1,6,0,0,9,4,0,0,0,8,10,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b5511ce60e728d24318818c2),(1363,p 0x154d11ce60e728d1c318818c2),(1364,p 0x2a88e738b1c318818c2),(1363,p 0x44739c2108)] ?_
  decide +kernel

theorem step13300 : Forces 14 118 10 [1,6,0,0,9,4,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25212⟩, step25213⟩, True.intro⟩, True.intro⟩, step25214⟩, step25215⟩, step25216⟩, True.intro⟩, step25217⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
