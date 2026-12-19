import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10629 : Forces 14 118 9 [1,0,4,0,0,6,0,0,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37246 : Forces 14 118 11 [1,8,4,0,0,6,0,0,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step37247 : Forces 14 118 11 [1,8,4,10,0,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 9998 [(391,p 0x6cd5a8daea9473111ca40c51862883142),(107,p 0x1b356a36aa641cc3c62902946),(748,p 0xd9ab51555320e61e3148),(106,p 0xd9ab5155511ce61e3148),(143,p 0xaa239ce)] ?_
  decide +kernel

theorem step70151 : Forces 14 118 12 [1,8,4,0,10,6,0,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step70152 : Forces 14 118 12 [1,8,4,11,10,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step70153 : Forces 14 118 12 [1,8,4,0,10,6,11,0,0,7,0,3,2] [] Required := by
  refine priced 4999 [(306,p 0x366ad46d5290712830841478e41862083102),(102,p 0x1b356a2a990838841868a41842082102),(1633,p 0x2d6b264210)] ?_
  decide +kernel

theorem step70154 : Forces 14 118 12 [1,8,4,0,10,6,0,11,0,7,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x366ad454a4a0890730739468a41842082102),(1428,p 0x16b5894a439ce),(1429,p 0x94a439ce),(1428,p 0x4a52)] ?_
  decide +kernel

theorem step70155 : Forces 14 118 12 [1,8,4,0,10,6,0,0,11,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a990730739468c41852082902),(1,p 0x2d6b2239ce),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step70156 : Forces 14 118 12 [1,8,4,0,10,6,0,0,0,7,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step37248 : Forces 14 118 11 [1,8,4,0,10,6,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70152⟩, True.intro⟩, True.intro⟩, step70153⟩, step70154⟩, step70155⟩, True.intro⟩, step70156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70157 : Forces 14 118 12 [1,8,4,0,0,6,10,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step70158 : Forces 14 118 12 [1,8,4,11,0,6,10,0,0,7,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46d529071483111ca40c51852882942),(371,p 0xd9ab51554941c420c3c62902946),(370,p 0x6cd5a8aaa4a0e21061e3148),(370,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step70159 : Forces 14 118 12 [1,8,4,0,11,6,10,0,0,7,0,3,2] [] Required := by
  refine priced 4999 [(306,p 0x366ad46d5290712830841478e41862083102),(102,p 0x1b356a2a990838841868a41842082102),(1633,p 0x2d6b264210)] ?_
  decide +kernel

theorem step70160 : Forces 14 118 12 [1,8,4,0,0,6,10,11,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a525025271e68a41842082102),(834,p 0x1b356a2a525025271e58841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step169230 : Forces 14 118 15 [1,8,4,0,0,6,10,0,11,7,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step169231 : Forces 14 118 15 [1,8,4,14,0,6,10,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step178272 : Forces 14 118 16 [1,8,4,0,14,6,10,0,11,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step178273 : Forces 14 118 16 [1,8,4,15,14,6,10,0,11,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step185816 : Forces 14 118 18 [1,8,4,0,14,6,10,15,11,7,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185817 : Forces 14 118 18 [1,8,4,17,14,6,10,15,11,7,0,3,2] [] Required := by
  refine collision 1 5 6 10 43 ?_
  decide +kernel

theorem step185818 : Forces 14 118 18 [1,8,4,0,14,6,10,15,11,7,17,3,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step183671 : Forces 14 118 17 [1,8,4,0,14,6,10,15,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step185816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178274 : Forces 14 118 16 [1,8,4,0,14,6,10,15,11,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step183671
  decide +kernel

theorem step178275 : Forces 14 118 16 [1,8,4,0,14,6,10,0,11,7,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169232 : Forces 14 118 15 [1,8,4,0,14,6,10,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step178272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178274⟩, True.intro⟩, True.intro⟩, step178275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178276 : Forces 14 118 16 [1,8,4,0,0,6,10,14,11,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step178277 : Forces 14 118 16 [1,8,4,15,0,6,10,14,11,7,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step185819 : Forces 14 118 18 [1,8,4,0,15,6,10,14,11,7,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185820 : Forces 14 118 18 [1,8,4,17,15,6,10,14,11,7,0,3,2] [] Required := by
  refine collision 3 5 7 10 32 ?_
  decide +kernel

theorem step185821 : Forces 14 118 18 [1,8,4,0,15,6,10,14,11,7,17,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step183672 : Forces 14 118 17 [1,8,4,0,15,6,10,14,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step185819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178278 : Forces 14 118 16 [1,8,4,0,15,6,10,14,11,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step183672
  decide +kernel

theorem step178279 : Forces 14 118 16 [1,8,4,0,0,6,10,14,11,7,15,3,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step169233 : Forces 14 118 15 [1,8,4,0,0,6,10,14,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step178276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178277⟩, step178278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169234 : Forces 14 118 15 [1,8,4,0,0,6,10,0,11,7,14,3,2] [] Required := by
  refine priced 10002 [(30,p 0x36520e29062678e41862083102),(31,p 0x2e520e29062678e41862083102),(427,p 0x2a520e25062268c41852082902),(183,p 0x2a4a0e25062268c41852082902),(183,p 0x2a4a0e21062258a41842082102),(122,p 0x2a4a0e21061e58a41842082102),(609,p 0x4c841c6922106),(61,p 0x8420294a)] ?_
  decide +kernel

theorem step151935 : Forces 14 118 14 [1,8,4,0,0,6,10,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step169230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169231⟩, step169232⟩, True.intro⟩, True.intro⟩, step169233⟩, True.intro⟩, True.intro⟩, step169234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116629 : Forces 14 118 13 [1,8,4,0,0,6,10,0,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151935
  decide +kernel

theorem step70161 : Forces 14 118 12 [1,8,4,0,0,6,10,0,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116629
  decide +kernel

theorem step70162 : Forces 14 118 12 [1,8,4,0,0,6,10,0,0,7,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step37249 : Forces 14 118 11 [1,8,4,0,0,6,10,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70158⟩, step70159⟩, True.intro⟩, True.intro⟩, step70160⟩, step70161⟩, True.intro⟩, step70162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70163 : Forces 14 118 12 [1,8,4,0,0,6,0,10,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70164 : Forces 14 118 12 [1,8,4,11,0,6,0,10,0,7,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step169235 : Forces 14 118 15 [1,8,4,0,11,6,0,10,0,7,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169236 : Forces 14 118 15 [1,8,4,14,11,6,0,10,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step169237 : Forces 14 118 15 [1,8,4,0,11,6,14,10,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a068a41842082102),(834,p 0x366ad454a4a058841842082102)] ?_
  decide +kernel

theorem step178280 : Forces 14 118 16 [1,8,4,0,11,6,0,10,14,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178281 : Forces 14 118 16 [1,8,4,15,11,6,0,10,14,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step178282 : Forces 14 118 16 [1,8,4,0,11,6,15,10,14,7,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step178283 : Forces 14 118 16 [1,8,4,0,11,6,0,10,14,7,15,3,2] [] Required := by
  refine priced 7 [(1,p 0x890730739468a41842082102)] ?_
  decide +kernel

theorem step169238 : Forces 14 118 15 [1,8,4,0,11,6,0,10,14,7,0,3,2] [] Required := by
  refine splitGap ?_ step178280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178281⟩, True.intro⟩, True.intro⟩, step178282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169239 : Forces 14 118 15 [1,8,4,0,11,6,0,10,0,7,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step151936 : Forces 14 118 14 [1,8,4,0,11,6,0,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step169235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169236⟩, True.intro⟩, True.intro⟩, step169237⟩, True.intro⟩, step169238⟩, True.intro⟩, step169239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116630 : Forces 14 118 13 [1,8,4,0,11,6,0,10,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151936
  decide +kernel

theorem step70165 : Forces 14 118 12 [1,8,4,0,11,6,0,10,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116630
  decide +kernel

theorem step70166 : Forces 14 118 12 [1,8,4,0,0,6,11,10,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a525025271e68a41842082102),(834,p 0x1b356a2a525025271e58841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step169240 : Forces 14 118 15 [1,8,4,0,0,6,0,10,11,7,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step169241 : Forces 14 118 15 [1,8,4,14,0,6,0,10,11,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step178284 : Forces 14 118 16 [1,8,4,0,14,6,0,10,11,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178285 : Forces 14 118 16 [1,8,4,15,14,6,0,10,11,7,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step178286 : Forces 14 118 16 [1,8,4,0,14,6,15,10,11,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178287 : Forces 14 118 16 [1,8,4,0,14,6,0,10,11,7,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169242 : Forces 14 118 15 [1,8,4,0,14,6,0,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step178284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178285⟩, True.intro⟩, True.intro⟩, step178286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178288 : Forces 14 118 16 [1,8,4,0,0,6,14,10,11,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step178289 : Forces 14 118 16 [1,8,4,15,0,6,14,10,11,7,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step178290 : Forces 14 118 16 [1,8,4,0,15,6,14,10,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step178291 : Forces 14 118 16 [1,8,4,0,0,6,14,10,11,7,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step169243 : Forces 14 118 15 [1,8,4,0,0,6,14,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step178288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178289⟩, step178290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169244 : Forces 14 118 15 [1,8,4,0,0,6,0,10,11,7,14,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step151937 : Forces 14 118 14 [1,8,4,0,0,6,0,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step169240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169241⟩, step169242⟩, True.intro⟩, step169243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116631 : Forces 14 118 13 [1,8,4,0,0,6,0,10,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151937
  decide +kernel

theorem step70167 : Forces 14 118 12 [1,8,4,0,0,6,0,10,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116631
  decide +kernel

theorem step70168 : Forces 14 118 12 [1,8,4,0,0,6,0,10,0,7,11,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e62678e41862083102),(31,p 0xd96941528e62678e41862083102),(427,p 0xd94941524e62268c41852082902),(183,p 0xc94941324e62268c41852082902),(183,p 0xa94941320e62258a41842082102),(122,p 0xa94941320e61e58a41842082102),(609,p 0x2a4a504473986922106),(61,p 0x12948739c294a)] ?_
  decide +kernel

theorem step37250 : Forces 14 118 11 [1,8,4,0,0,6,0,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70164⟩, step70165⟩, True.intro⟩, step70166⟩, True.intro⟩, step70167⟩, True.intro⟩, step70168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70169 : Forces 14 118 12 [1,8,4,0,0,6,0,0,10,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step70170 : Forces 14 118 12 [1,8,4,11,0,6,0,0,10,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8aa641cc3c62903146),(1,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step70171 : Forces 14 118 12 [1,8,4,0,11,6,0,0,10,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step70172 : Forces 14 118 12 [1,8,4,0,0,6,11,0,10,7,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step169245 : Forces 14 118 15 [1,8,4,0,0,6,0,11,10,7,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step169246 : Forces 14 118 15 [1,8,4,14,0,6,0,11,10,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a92730f18a40c51852882942)] ?_
  decide +kernel

theorem step178292 : Forces 14 118 16 [1,8,4,0,14,6,0,11,10,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178293 : Forces 14 118 16 [1,8,4,15,14,6,0,11,10,7,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step178294 : Forces 14 118 16 [1,8,4,0,14,6,15,11,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178295 : Forces 14 118 16 [1,8,4,0,14,6,0,11,10,7,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169247 : Forces 14 118 15 [1,8,4,0,14,6,0,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step178292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178293⟩, True.intro⟩, True.intro⟩, step178294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178296 : Forces 14 118 16 [1,8,4,0,0,6,14,11,10,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step178297 : Forces 14 118 16 [1,8,4,15,0,6,14,11,10,7,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step178298 : Forces 14 118 16 [1,8,4,0,15,6,14,11,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step178299 : Forces 14 118 16 [1,8,4,0,0,6,14,11,10,7,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step169248 : Forces 14 118 15 [1,8,4,0,0,6,14,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step178296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178297⟩, step178298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169249 : Forces 14 118 15 [1,8,4,0,0,6,0,11,10,7,14,3,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151938 : Forces 14 118 14 [1,8,4,0,0,6,0,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step169245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169246⟩, step169247⟩, True.intro⟩, step169248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116632 : Forces 14 118 13 [1,8,4,0,0,6,0,11,10,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151938
  decide +kernel

theorem step70173 : Forces 14 118 12 [1,8,4,0,0,6,0,11,10,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116632
  decide +kernel

theorem step70174 : Forces 14 118 12 [1,8,4,0,0,6,0,0,10,7,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e62278c41852082902),(2,p 0x55320e61e68841842082102),(2,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step37251 : Forces 14 118 11 [1,8,4,0,0,6,0,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step70169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70170⟩, step70171⟩, True.intro⟩, step70172⟩, step70173⟩, True.intro⟩, True.intro⟩, step70174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37252 : Forces 14 118 11 [1,8,4,0,0,6,0,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step20001 : Forces 14 118 10 [1,8,4,0,0,6,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37247⟩, step37248⟩, True.intro⟩, step37249⟩, step37250⟩, step37251⟩, True.intro⟩, step37252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10630 : Forces 14 118 9 [1,8,4,0,0,6,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20001
  decide +kernel

theorem step10631 : Forces 14 118 9 [1,0,4,8,0,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(23,p 0xd9ab51b5d524e622394818a31a3082),(538,p 0xd9ab51b5d524e622394818a3162882),(23,p 0xd9ab51b55320e61e314818a3162882),(583,p 0x6cd5a8aaa990730f18a4122082),(23,p 0x6cd5a8aaa890730f18a4122082),(91,p 0x6cd5a8aaa88e730d14a4122082),(275,p 0x9a239ce14a50e1882)] ?_
  decide +kernel

theorem step20002 : Forces 14 118 10 [1,0,4,0,8,6,0,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20003 : Forces 14 118 10 [1,9,4,0,8,6,0,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step20004 : Forces 14 118 10 [1,0,4,9,8,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46d754939841ca1ce4162882),(2,p 0x1b356a2aaa641cc1ce5122082),(2,p 0x1ab5934d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20005 : Forces 14 118 10 [1,0,4,0,8,6,9,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(147,p 0x6cd5a8db2520e290612828f1c831a3082),(441,p 0x6cd5a8dae520e290612828f1c831a3082),(588,p 0x366ad4553210710830b10830e1882),(442,p 0x16b59321080e1882)] ?_
  decide +kernel

theorem step37253 : Forces 14 118 11 [1,0,4,0,8,6,0,9,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37254 : Forces 14 118 11 [1,10,4,0,8,6,0,9,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step37255 : Forces 14 118 11 [1,0,4,10,8,6,0,9,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step37256 : Forces 14 118 11 [1,0,4,0,8,6,10,9,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37257 : Forces 14 118 11 [1,0,4,0,8,6,0,9,10,7,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37258 : Forces 14 118 11 [1,0,4,0,8,6,0,9,0,7,10,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e612728f1c831a3082),(31,p 0xd96941528e612728f1c831a3082),(427,p 0xd94941524e610728d1883162882),(183,p 0xc94941324e610728d1883162882),(183,p 0xa94941320e610728b1483122082),(122,p 0xa94941320e60e728b1483122082),(609,p 0x5494a088e730910830e1882),(61,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step20006 : Forces 14 118 10 [1,0,4,0,8,6,0,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37254⟩, True.intro⟩, step37255⟩, True.intro⟩, True.intro⟩, step37256⟩, True.intro⟩, step37257⟩, True.intro⟩, step37258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20007 : Forces 14 118 10 [1,0,4,0,8,6,0,0,9,7,0,3,2] [] Required := by
  refine priced 9996 [(156,p 0x6cd5a86ad26d528e614728f1c831a3082),(781,p 0x6cd5a86ad255524e610728d1883162882),(157,p 0x6ad64cf1ce60e1882),(156,p 0x62d644f1ce60e1882),(156,p 0x18b5911ce70e1882)] ?_
  decide +kernel

theorem step20008 : Forces 14 118 10 [1,0,4,0,8,6,0,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step10632 : Forces 14 118 9 [1,0,4,0,8,6,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20003⟩, True.intro⟩, step20004⟩, True.intro⟩, True.intro⟩, step20005⟩, step20006⟩, step20007⟩, True.intro⟩, step20008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20009 : Forces 14 118 10 [1,0,4,0,0,6,8,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20010 : Forces 14 118 10 [1,9,4,0,0,6,8,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step20011 : Forces 14 118 10 [1,0,4,9,0,6,8,0,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082)] ?_
  decide +kernel

theorem step20012 : Forces 14 118 10 [1,0,4,0,9,6,8,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(147,p 0x6cd5a8db2520e290612828f1c831a3082),(441,p 0x6cd5a8dae520e290612828f1c831a3082),(588,p 0x366ad4553210710830b10830e1882),(442,p 0x16b59321080e1882)] ?_
  decide +kernel

theorem step20013 : Forces 14 118 10 [1,0,4,0,0,6,8,9,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20014 : Forces 14 118 10 [1,0,4,0,0,6,8,0,9,7,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20015 : Forces 14 118 10 [1,0,4,0,0,6,8,0,0,7,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step10633 : Forces 14 118 9 [1,0,4,0,0,6,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20010⟩, True.intro⟩, step20011⟩, step20012⟩, True.intro⟩, True.intro⟩, step20013⟩, step20014⟩, True.intro⟩, step20015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20016 : Forces 14 118 10 [1,0,4,0,0,6,0,8,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70175 : Forces 14 118 12 [1,9,4,0,0,6,0,8,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70176 : Forces 14 118 12 [1,9,4,11,0,6,0,8,0,7,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step116633 : Forces 14 118 13 [1,9,4,0,11,6,0,8,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116634 : Forces 14 118 13 [1,9,4,12,11,6,0,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178300 : Forces 14 118 16 [1,9,4,0,11,6,12,8,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178301 : Forces 14 118 16 [1,9,4,15,11,6,12,8,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step183673 : Forces 14 118 17 [1,9,4,0,11,6,12,8,15,7,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183674 : Forces 14 118 17 [1,9,4,16,11,6,12,8,15,7,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183675 : Forces 14 118 17 [1,9,4,0,11,6,12,8,15,7,16,3,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step178302 : Forces 14 118 16 [1,9,4,0,11,6,12,8,15,7,0,3,2] [] Required := by
  refine splitGap ?_ step183673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178303 : Forces 14 118 16 [1,9,4,0,11,6,12,8,0,7,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169250 : Forces 14 118 15 [1,9,4,0,11,6,12,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178302⟩, True.intro⟩, step178303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151939 : Forces 14 118 14 [1,9,4,0,11,6,12,8,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169250
  decide +kernel

theorem step116635 : Forces 14 118 13 [1,9,4,0,11,6,12,8,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151939
  decide +kernel

theorem step116636 : Forces 14 118 13 [1,9,4,0,11,6,0,8,12,7,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116637 : Forces 14 118 13 [1,9,4,0,11,6,0,8,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70177 : Forces 14 118 12 [1,9,4,0,11,6,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116634⟩, True.intro⟩, True.intro⟩, step116635⟩, True.intro⟩, step116636⟩, True.intro⟩, step116637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116638 : Forces 14 118 13 [1,9,4,0,0,6,11,8,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116639 : Forces 14 118 13 [1,9,4,12,0,6,11,8,0,7,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step178304 : Forces 14 118 16 [1,9,4,0,12,6,11,8,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178305 : Forces 14 118 16 [1,9,4,15,12,6,11,8,0,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step183676 : Forces 14 118 17 [1,9,4,0,12,6,11,8,15,7,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183677 : Forces 14 118 17 [1,9,4,16,12,6,11,8,15,7,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183678 : Forces 14 118 17 [1,9,4,0,12,6,11,8,15,7,16,3,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step178306 : Forces 14 118 16 [1,9,4,0,12,6,11,8,15,7,0,3,2] [] Required := by
  refine splitGap ?_ step183676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178307 : Forces 14 118 16 [1,9,4,0,12,6,11,8,0,7,15,3,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step169251 : Forces 14 118 15 [1,9,4,0,12,6,11,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178306⟩, True.intro⟩, step178307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151940 : Forces 14 118 14 [1,9,4,0,12,6,11,8,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169251
  decide +kernel

theorem step116640 : Forces 14 118 13 [1,9,4,0,12,6,11,8,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151940
  decide +kernel

theorem step116641 : Forces 14 118 13 [1,9,4,0,0,6,11,8,12,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116642 : Forces 14 118 13 [1,9,4,0,0,6,11,8,0,7,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70178 : Forces 14 118 12 [1,9,4,0,0,6,11,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116639⟩, step116640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116641⟩, True.intro⟩, step116642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70179 : Forces 14 118 12 [1,9,4,0,0,6,0,8,11,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step70180 : Forces 14 118 12 [1,9,4,0,0,6,0,8,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37259 : Forces 14 118 11 [1,9,4,0,0,6,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70176⟩, step70177⟩, True.intro⟩, step70178⟩, True.intro⟩, step70179⟩, True.intro⟩, step70180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20017 : Forces 14 118 10 [1,9,4,0,0,6,0,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37259
  decide +kernel

theorem step20018 : Forces 14 118 10 [1,0,4,9,0,6,0,8,0,7,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step37260 : Forces 14 118 11 [1,0,4,0,9,6,0,8,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37261 : Forces 14 118 11 [1,10,4,0,9,6,0,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37262 : Forces 14 118 11 [1,0,4,10,9,6,0,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37263 : Forces 14 118 11 [1,0,4,0,9,6,10,8,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37264 : Forces 14 118 11 [1,0,4,0,9,6,0,8,10,7,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37265 : Forces 14 118 11 [1,0,4,0,9,6,0,8,0,7,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step20019 : Forces 14 118 10 [1,0,4,0,9,6,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37261⟩, True.intro⟩, step37262⟩, True.intro⟩, True.intro⟩, step37263⟩, True.intro⟩, step37264⟩, True.intro⟩, step37265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20020 : Forces 14 118 10 [1,0,4,0,0,6,9,8,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20021 : Forces 14 118 10 [1,0,4,0,0,6,0,8,9,7,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20022 : Forces 14 118 10 [1,0,4,0,0,6,0,8,0,7,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step10634 : Forces 14 118 9 [1,0,4,0,0,6,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20017⟩, True.intro⟩, step20018⟩, step20019⟩, True.intro⟩, step20020⟩, True.intro⟩, step20021⟩, True.intro⟩, step20022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10635 : Forces 14 118 9 [1,0,4,0,0,6,0,0,8,7,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step10636 : Forces 14 118 9 [1,0,4,0,0,6,0,0,0,7,8,3,2] [] Required := by
  refine priced 10002 [(30,p 0x36daa51cc4cf1c831a3082),(31,p 0x36baa51cc4cf1c831a3082),(427,p 0x36aaa49cc44d1883162882),(183,p 0x32aa649cc44d1883162882),(183,p 0x2aaa641cc44b1483122082),(122,p 0x2aaa641cc3cb1483122082),(609,p 0x2a9a239cc34910830e1882),(61,p 0x9a239ce14a50e1882)] ?_
  decide +kernel

theorem step4561 : Forces 14 118 8 [1,0,4,0,0,6,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step10629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10630⟩, True.intro⟩, step10631⟩, step10632⟩, True.intro⟩, step10633⟩, step10634⟩, step10635⟩, True.intro⟩, step10636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4562 : Forces 14 118 8 [1,0,4,0,0,6,0,0,0,0,7,3,2] [] Required := by
  refine priced 10003 [(203,p 0xdb6ba649cc44d1883162882),(540,p 0xdb6aa649cc44d1883122082),(203,p 0xdaa9a641cc3cd1483122082),(68,p 0xdaa9a239cc34d1483122082),(878,p 0xba69a239cc34910830e1882)] ?_
  decide +kernel

theorem step4563 : Forces 14 118 8 [1,0,4,0,0,0,6,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f1883162882),(2,p 0x36daaa9283913cd1083122082),(2,p 0xdaa9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
