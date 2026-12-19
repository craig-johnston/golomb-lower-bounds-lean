import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13223 : Forces 14 118 10 [1,7,0,0,4,0,0,6,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step24903 : Forces 14 118 11 [1,7,9,0,4,0,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step24904 : Forces 14 118 11 [1,7,9,10,4,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step46214 : Forces 14 118 12 [1,7,9,0,4,10,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46215 : Forces 14 118 12 [1,7,9,11,4,10,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46216 : Forces 14 118 12 [1,7,9,0,4,10,11,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step46217 : Forces 14 118 12 [1,7,9,0,4,10,0,6,11,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step84810 : Forces 14 118 13 [1,7,9,0,4,10,0,6,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84811 : Forces 14 118 13 [1,7,9,12,4,10,0,6,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step131980 : Forces 14 118 14 [1,7,9,0,4,10,12,6,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131981 : Forces 14 118 14 [1,7,9,13,4,10,12,6,0,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step131982 : Forces 14 118 14 [1,7,9,0,4,10,12,6,13,11,0,2,3] [] Required := by
  refine priced 10002 [(625,p 0x1b356a1ab48d5a088c41862083102),(417,p 0x1b356a162106)] ?_
  decide +kernel

theorem step131983 : Forces 14 118 14 [1,7,9,0,4,10,12,6,0,11,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84812 : Forces 14 118 13 [1,7,9,0,4,10,12,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step131980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131982⟩, True.intro⟩, step131983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84813 : Forces 14 118 13 [1,7,9,0,4,10,0,6,12,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step84814 : Forces 14 118 13 [1,7,9,0,4,10,0,6,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46218 : Forces 14 118 12 [1,7,9,0,4,10,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84811⟩, True.intro⟩, True.intro⟩, step84812⟩, True.intro⟩, step84813⟩, True.intro⟩, step84814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46219 : Forces 14 118 12 [1,7,9,0,4,10,0,6,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24905 : Forces 14 118 11 [1,7,9,0,4,10,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46215⟩, True.intro⟩, True.intro⟩, step46216⟩, True.intro⟩, step46217⟩, step46218⟩, step46219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24906 : Forces 14 118 11 [1,7,9,0,4,0,10,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step24907 : Forces 14 118 11 [1,7,9,0,4,0,0,6,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step46220 : Forces 14 118 12 [1,7,9,0,4,0,0,6,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step46221 : Forces 14 118 12 [1,7,9,11,4,0,0,6,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step84815 : Forces 14 118 13 [1,7,9,0,4,11,0,6,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84816 : Forces 14 118 13 [1,7,9,12,4,11,0,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step131984 : Forces 14 118 14 [1,7,9,0,4,11,12,6,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131985 : Forces 14 118 14 [1,7,9,13,4,11,12,6,0,10,0,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step131986 : Forces 14 118 14 [1,7,9,0,4,11,12,6,13,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131987 : Forces 14 118 14 [1,7,9,0,4,11,12,6,0,10,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84817 : Forces 14 118 13 [1,7,9,0,4,11,12,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step131984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131986⟩, True.intro⟩, step131987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84818 : Forces 14 118 13 [1,7,9,0,4,11,0,6,12,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step84819 : Forces 14 118 13 [1,7,9,0,4,11,0,6,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46222 : Forces 14 118 12 [1,7,9,0,4,11,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84816⟩, True.intro⟩, True.intro⟩, step84817⟩, True.intro⟩, step84818⟩, True.intro⟩, step84819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46223 : Forces 14 118 12 [1,7,9,0,4,0,11,6,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step46224 : Forces 14 118 12 [1,7,9,0,4,0,0,6,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step46225 : Forces 14 118 12 [1,7,9,0,4,0,0,6,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24908 : Forces 14 118 11 [1,7,9,0,4,0,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46221⟩, True.intro⟩, step46222⟩, step46223⟩, True.intro⟩, step46224⟩, True.intro⟩, step46225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24909 : Forces 14 118 11 [1,7,9,0,4,0,0,6,0,0,10,2,3] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step13224 : Forces 14 118 10 [1,7,9,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24904⟩, True.intro⟩, step24905⟩, step24906⟩, True.intro⟩, step24907⟩, step24908⟩, step24909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13225 : Forces 14 118 10 [1,7,0,9,4,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 9997 [(381,p 0xdb6d9894154c8314418834518828c2),(85,p 0xdb6c9494134c8314418834518828c2),(593,p 0xdb6c94941344831439882c518828c2),(127,p 0x6ad625291e318c)] ?_
  decide +kernel

theorem step24910 : Forces 14 118 11 [1,7,0,0,4,9,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step46226 : Forces 14 118 12 [1,7,10,0,4,9,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46227 : Forces 14 118 12 [1,7,10,11,4,9,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46228 : Forces 14 118 12 [1,7,10,0,4,9,11,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step46229 : Forces 14 118 12 [1,7,10,0,4,9,0,6,11,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step84820 : Forces 14 118 13 [1,7,10,0,4,9,0,6,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84821 : Forces 14 118 13 [1,7,10,12,4,9,0,6,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step84822 : Forces 14 118 13 [1,7,10,0,4,9,12,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step84823 : Forces 14 118 13 [1,7,10,0,4,9,0,6,12,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step84824 : Forces 14 118 13 [1,7,10,0,4,9,0,6,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46230 : Forces 14 118 12 [1,7,10,0,4,9,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84821⟩, True.intro⟩, True.intro⟩, step84822⟩, True.intro⟩, step84823⟩, True.intro⟩, step84824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46231 : Forces 14 118 12 [1,7,10,0,4,9,0,6,0,0,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24911 : Forces 14 118 11 [1,7,10,0,4,9,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46227⟩, True.intro⟩, True.intro⟩, step46228⟩, True.intro⟩, step46229⟩, step46230⟩, step46231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24912 : Forces 14 118 11 [1,7,0,10,4,9,0,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x6db6cb4a0a92730839441c834518828c2),(334,p 0x6db6cb4a0a92730839439c834518828c2),(333,p 0x6db64a4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step24913 : Forces 14 118 11 [1,7,0,0,4,9,10,6,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step24914 : Forces 14 118 11 [1,7,0,0,4,9,0,6,10,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x36a94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step46232 : Forces 14 118 12 [1,7,0,0,4,9,0,6,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step84825 : Forces 14 118 13 [1,7,11,0,4,9,0,6,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84826 : Forces 14 118 13 [1,7,11,12,4,9,0,6,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step84827 : Forces 14 118 13 [1,7,11,0,4,9,12,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step84828 : Forces 14 118 13 [1,7,11,0,4,9,0,6,12,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step84829 : Forces 14 118 13 [1,7,11,0,4,9,0,6,0,10,12,2,3] [] Required := by
  refine priced 9997 [(467,p 0x6cd4a0a92730939478c41862083102),(374,p 0x54a4a0890730839468a41842082102),(654,p 0x5494a088e73073942908)] ?_
  decide +kernel

theorem step46233 : Forces 14 118 12 [1,7,11,0,4,9,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84826⟩, True.intro⟩, True.intro⟩, step84827⟩, True.intro⟩, step84828⟩, True.intro⟩, step84829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46234 : Forces 14 118 12 [1,7,0,11,4,9,0,6,0,10,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46235 : Forces 14 118 12 [1,7,0,0,4,9,11,6,0,10,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x366ad46ca4a0524e252612928f34518828c2),(953,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step46236 : Forces 14 118 12 [1,7,0,0,4,9,0,6,11,10,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step46237 : Forces 14 118 12 [1,7,0,0,4,9,0,6,0,10,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24915 : Forces 14 118 11 [1,7,0,0,4,9,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46233⟩, step46234⟩, True.intro⟩, True.intro⟩, step46235⟩, True.intro⟩, step46236⟩, True.intro⟩, step46237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24916 : Forces 14 118 11 [1,7,0,0,4,9,0,6,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step13226 : Forces 14 118 10 [1,7,0,0,4,9,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24911⟩, step24912⟩, True.intro⟩, True.intro⟩, step24913⟩, True.intro⟩, step24914⟩, step24915⟩, step24916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24917 : Forces 14 118 11 [1,7,0,0,4,0,9,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step46238 : Forces 14 118 12 [1,7,10,0,4,0,9,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step46239 : Forces 14 118 12 [1,7,10,11,4,0,9,6,0,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step46240 : Forces 14 118 12 [1,7,10,0,4,11,9,6,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step46241 : Forces 14 118 12 [1,7,10,0,4,0,9,6,11,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step84830 : Forces 14 118 13 [1,7,10,0,4,0,9,6,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84831 : Forces 14 118 13 [1,7,10,12,4,0,9,6,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84832 : Forces 14 118 13 [1,7,10,0,4,12,9,6,0,11,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x1b356a366a50292714930a49488e41862083102),(463,p 0x6cd5a8a94940949c68a41842082102),(648,p 0x1b356a2a52502527162906)] ?_
  decide +kernel

theorem step84833 : Forces 14 118 13 [1,7,10,0,4,0,9,6,12,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step84834 : Forces 14 118 13 [1,7,10,0,4,0,9,6,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46242 : Forces 14 118 12 [1,7,10,0,4,0,9,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84831⟩, True.intro⟩, step84832⟩, True.intro⟩, True.intro⟩, step84833⟩, True.intro⟩, step84834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46243 : Forces 14 118 12 [1,7,10,0,4,0,9,6,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step24918 : Forces 14 118 11 [1,7,10,0,4,0,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46239⟩, True.intro⟩, step46240⟩, True.intro⟩, True.intro⟩, step46241⟩, step46242⟩, step46243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24919 : Forces 14 118 11 [1,7,0,10,4,0,9,6,0,0,0,2,3] [] Required := by
  refine priced 9997 [(357,p 0x6db6cc4a0524e4c9314418834518828c2),(714,p 0x6db64a4a04a4e44831439882c518828c2),(358,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step24920 : Forces 14 118 11 [1,7,0,0,4,10,9,6,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step24921 : Forces 14 118 11 [1,7,0,0,4,0,9,6,10,0,0,2,3] [] Required := by
  refine priced 10001 [(755,p 0x6db354918a40a51c992628f34518828c2),(94,p 0x36d94a48a520890628d2c518828c2),(94,p 0x6ca52878c628b24318818c2),(189,p 0x6ca52878c628b1c318818c2),(94,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step46244 : Forces 14 118 12 [1,7,0,0,4,0,9,6,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84835 : Forces 14 118 13 [1,7,11,0,4,0,9,6,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84836 : Forces 14 118 13 [1,7,11,12,4,0,9,6,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step84837 : Forces 14 118 13 [1,7,11,0,4,12,9,6,0,10,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x1b356a366a50292714930a49488e41862083102),(463,p 0x6cd5a8a94940949c68a41842082102),(648,p 0x1b356a2a52502527162906)] ?_
  decide +kernel

theorem step84838 : Forces 14 118 13 [1,7,11,0,4,0,9,6,12,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step84839 : Forces 14 118 13 [1,7,11,0,4,0,9,6,0,10,12,2,3] [] Required := by
  refine priced 3 [(1,p 0xa92940f18c5162106)] ?_
  decide +kernel

theorem step46245 : Forces 14 118 12 [1,7,11,0,4,0,9,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84836⟩, True.intro⟩, step84837⟩, True.intro⟩, True.intro⟩, step84838⟩, True.intro⟩, step84839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46246 : Forces 14 118 12 [1,7,0,11,4,0,9,6,0,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step46247 : Forces 14 118 12 [1,7,0,0,4,11,9,6,0,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step46248 : Forces 14 118 12 [1,7,0,0,4,0,9,6,11,10,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46249 : Forces 14 118 12 [1,7,0,0,4,0,9,6,0,10,11,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24922 : Forces 14 118 11 [1,7,0,0,4,0,9,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46245⟩, step46246⟩, True.intro⟩, step46247⟩, True.intro⟩, True.intro⟩, step46248⟩, True.intro⟩, step46249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24923 : Forces 14 118 11 [1,7,0,0,4,0,9,6,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step13227 : Forces 14 118 10 [1,7,0,0,4,0,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24918⟩, step24919⟩, True.intro⟩, step24920⟩, True.intro⟩, True.intro⟩, step24921⟩, step24922⟩, step24923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13228 : Forces 14 118 10 [1,7,0,0,4,0,0,6,9,0,0,2,3] [] Required := by
  refine priced 9997 [(208,p 0xdb66a9235482a992628f34518828c2),(625,p 0xdb66a922d482a992628f34518828c2),(417,p 0x1b294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step24924 : Forces 14 118 11 [1,7,0,0,4,0,0,6,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step46250 : Forces 14 118 12 [1,7,10,0,4,0,0,6,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step46251 : Forces 14 118 12 [1,7,10,11,4,0,0,6,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step84840 : Forces 14 118 13 [1,7,10,0,4,11,0,6,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84841 : Forces 14 118 13 [1,7,10,12,4,11,0,6,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step84842 : Forces 14 118 13 [1,7,10,0,4,11,12,6,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step84843 : Forces 14 118 13 [1,7,10,0,4,11,0,6,12,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step84844 : Forces 14 118 13 [1,7,10,0,4,11,0,6,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46252 : Forces 14 118 12 [1,7,10,0,4,11,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84841⟩, True.intro⟩, True.intro⟩, step84842⟩, True.intro⟩, step84843⟩, True.intro⟩, step84844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46253 : Forces 14 118 12 [1,7,10,0,4,0,11,6,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step46254 : Forces 14 118 12 [1,7,10,0,4,0,0,6,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step46255 : Forces 14 118 12 [1,7,10,0,4,0,0,6,0,9,11,2,3] [] Required := by
  refine priced 10001 [(1429,p 0x2a4a5044f18c5162106),(1428,p 0xa9294113463142908),(1429,p 0x1294913463142908)] ?_
  decide +kernel

theorem step24925 : Forces 14 118 11 [1,7,10,0,4,0,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46251⟩, True.intro⟩, step46252⟩, step46253⟩, True.intro⟩, step46254⟩, True.intro⟩, step46255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24926 : Forces 14 118 11 [1,7,0,10,4,0,0,6,0,9,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d9694154c8314398834518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(128,p 0xd5ac79a318a)] ?_
  decide +kernel

theorem step46256 : Forces 14 118 12 [1,7,0,0,4,10,0,6,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step84845 : Forces 14 118 13 [1,7,11,0,4,10,0,6,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84846 : Forces 14 118 13 [1,7,11,12,4,10,0,6,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step84847 : Forces 14 118 13 [1,7,11,0,4,10,12,6,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step84848 : Forces 14 118 13 [1,7,11,0,4,10,0,6,12,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step84849 : Forces 14 118 13 [1,7,11,0,4,10,0,6,0,9,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46257 : Forces 14 118 12 [1,7,11,0,4,10,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84846⟩, True.intro⟩, True.intro⟩, step84847⟩, True.intro⟩, step84848⟩, True.intro⟩, step84849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46258 : Forces 14 118 12 [1,7,0,11,4,10,0,6,0,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46259 : Forces 14 118 12 [1,7,0,0,4,10,11,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x366ad46ca4a0524e252612928f34518828c2),(953,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step46260 : Forces 14 118 12 [1,7,0,0,4,10,0,6,11,9,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step46261 : Forces 14 118 12 [1,7,0,0,4,10,0,6,0,9,11,2,3] [] Required := by
  refine priced 20 [(1,p 0xd9a941524e612728f34618830c2),(1,p 0xa92941120e60e728d2c318818c2),(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step24927 : Forces 14 118 11 [1,7,0,0,4,10,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46257⟩, step46258⟩, True.intro⟩, True.intro⟩, step46259⟩, True.intro⟩, step46260⟩, True.intro⟩, step46261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46262 : Forces 14 118 12 [1,7,0,0,4,0,10,6,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84850 : Forces 14 118 13 [1,7,11,0,4,0,10,6,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84851 : Forces 14 118 13 [1,7,11,12,4,0,10,6,0,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step84852 : Forces 14 118 13 [1,7,11,0,4,12,10,6,0,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step84853 : Forces 14 118 13 [1,7,11,0,4,0,10,6,12,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step84854 : Forces 14 118 13 [1,7,11,0,4,0,10,6,0,9,12,2,3] [] Required := by
  refine priced 3 [(1,p 0xa92940f18c5162106)] ?_
  decide +kernel

theorem step46263 : Forces 14 118 12 [1,7,11,0,4,0,10,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84851⟩, True.intro⟩, step84852⟩, True.intro⟩, True.intro⟩, step84853⟩, True.intro⟩, step84854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46264 : Forces 14 118 12 [1,7,0,11,4,0,10,6,0,9,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step46265 : Forces 14 118 12 [1,7,0,0,4,11,10,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x366ad46ca4a0524e252612928f34518828c2),(953,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step46266 : Forces 14 118 12 [1,7,0,0,4,0,10,6,11,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46267 : Forces 14 118 12 [1,7,0,0,4,0,10,6,0,9,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step24928 : Forces 14 118 11 [1,7,0,0,4,0,10,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46263⟩, step46264⟩, True.intro⟩, step46265⟩, True.intro⟩, True.intro⟩, step46266⟩, True.intro⟩, step46267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24929 : Forces 14 118 11 [1,7,0,0,4,0,0,6,10,9,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step24930 : Forces 14 118 11 [1,7,0,0,4,0,0,6,0,9,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13229 : Forces 14 118 10 [1,7,0,0,4,0,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step24924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24925⟩, step24926⟩, True.intro⟩, step24927⟩, step24928⟩, True.intro⟩, step24929⟩, True.intro⟩, step24930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13230 : Forces 14 118 10 [1,7,0,0,4,0,0,6,0,0,9,2,3] [] Required := by
  refine priced 10004 [(227,p 0x6db35282a992629134518828c2),(228,p 0x6db35282a990629134518828c2),(227,p 0x65325282278c628b1c318818c2),(1363,p 0x5d325282268c628b1c318818c2),(682,p 0x2a4a5244d18c51618c6)] ?_
  decide +kernel

theorem step6269 : Forces 14 118 9 [1,7,0,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13224⟩, step13225⟩, True.intro⟩, step13226⟩, step13227⟩, True.intro⟩, step13228⟩, step13229⟩, step13230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2666 : Forces 14 118 8 [1,7,0,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6269
  decide +kernel

theorem step6270 : Forces 14 118 9 [1,0,7,0,4,0,0,6,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step24931 : Forces 14 118 11 [1,8,7,0,4,0,0,6,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step24932 : Forces 14 118 11 [1,8,7,10,4,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step46268 : Forces 14 118 12 [1,8,7,0,4,10,0,6,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46269 : Forces 14 118 12 [1,8,7,11,4,10,0,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step46270 : Forces 14 118 12 [1,8,7,0,4,10,11,6,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36db66a50292714930949488e41862083102),(416,p 0xdb6a94940949c68a41842082102),(834,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step46271 : Forces 14 118 12 [1,8,7,0,4,10,0,6,11,0,0,2,3] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48c520a92730939478c41862083102),(357,p 0x1b54a52488e73073942908),(536,p 0x64a52839ce),(179,p 0xa52839ce)] ?_
  decide +kernel

theorem step84855 : Forces 14 118 13 [1,8,7,0,4,10,0,6,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84856 : Forces 14 118 13 [1,8,7,12,4,10,0,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84857 : Forces 14 118 13 [1,8,7,0,4,10,12,6,0,11,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x1b356a366a50292714930a49488e41862083102),(463,p 0x6cd5a8a94940949c68a41842082102),(648,p 0x1b356a2a52502527162906)] ?_
  decide +kernel

theorem step84858 : Forces 14 118 13 [1,8,7,0,4,10,0,6,12,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step84859 : Forces 14 118 13 [1,8,7,0,4,10,0,6,0,11,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46272 : Forces 14 118 12 [1,8,7,0,4,10,0,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84856⟩, True.intro⟩, True.intro⟩, step84857⟩, True.intro⟩, step84858⟩, True.intro⟩, step84859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46273 : Forces 14 118 12 [1,8,7,0,4,10,0,6,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24933 : Forces 14 118 11 [1,8,7,0,4,10,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46269⟩, True.intro⟩, True.intro⟩, step46270⟩, True.intro⟩, step46271⟩, step46272⟩, step46273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24934 : Forces 14 118 11 [1,8,7,0,4,0,10,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step24935 : Forces 14 118 11 [1,8,7,0,4,0,0,6,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step46274 : Forces 14 118 12 [1,8,7,0,4,0,0,6,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step46275 : Forces 14 118 12 [1,8,7,11,4,0,0,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step46276 : Forces 14 118 12 [1,8,7,0,4,11,0,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84860 : Forces 14 118 13 [1,8,7,0,4,0,11,6,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84861 : Forces 14 118 13 [1,8,7,12,4,0,11,6,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84862 : Forces 14 118 13 [1,8,7,0,4,12,11,6,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step84863 : Forces 14 118 13 [1,8,7,0,4,0,11,6,12,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step84864 : Forces 14 118 13 [1,8,7,0,4,0,11,6,0,10,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step46277 : Forces 14 118 12 [1,8,7,0,4,0,11,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84861⟩, True.intro⟩, step84862⟩, True.intro⟩, True.intro⟩, step84863⟩, True.intro⟩, step84864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46278 : Forces 14 118 12 [1,8,7,0,4,0,0,6,11,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c931478c41852082902)] ?_
  decide +kernel

theorem step46279 : Forces 14 118 12 [1,8,7,0,4,0,0,6,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24936 : Forces 14 118 11 [1,8,7,0,4,0,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46275⟩, True.intro⟩, step46276⟩, step46277⟩, True.intro⟩, step46278⟩, True.intro⟩, step46279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24937 : Forces 14 118 11 [1,8,7,0,4,0,0,6,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13231 : Forces 14 118 10 [1,8,7,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24932⟩, True.intro⟩, step24933⟩, step24934⟩, True.intro⟩, step24935⟩, step24936⟩, step24937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6271 : Forces 14 118 9 [1,8,7,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13231
  decide +kernel

theorem step6272 : Forces 14 118 9 [1,0,7,8,4,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6273 : Forces 14 118 9 [1,0,7,0,4,8,0,6,0,0,0,2,3] [] Required := by
  refine priced 10004 [(147,p 0xdb6d9a941528e61272911c831a3082),(324,p 0xdb6d9a941524e612728f18831a3082),(470,p 0xdb6a94941320e610728d1483122082),(59,p 0xdb6a94941320e610728b14830e1882),(59,p 0x1b55325282239cc10840e1882),(500,p 0xcaa4a521ce70e1882)] ?_
  decide +kernel

theorem step6274 : Forces 14 118 9 [1,0,7,0,4,0,8,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(238,p 0xdb6d98940a49c992628f1883162882),(238,p 0xdb6d96940a49c992628f1883162882),(714,p 0xdb6a94940949c890628b1483122082),(239,p 0x1b55325281a318a14840e1882)] ?_
  decide +kernel

theorem step6275 : Forces 14 118 9 [1,0,7,0,4,0,0,6,8,0,0,2,3] [] Required := by
  refine priced 10002 [(152,p 0xdb66a9235482a992628d1883162882),(757,p 0xdb66a9229482a992628d1883162882),(227,p 0x1b294a2268c628b10830e1882),(228,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step6276 : Forces 14 118 9 [1,0,7,0,4,0,0,6,0,8,0,2,3] [] Required := by
  refine priced 10001 [(625,p 0xd9ab51b2d282a990628d1883162882),(417,p 0xd9ab515292826890628d1483122082),(208,p 0xd9ab515292826890628b14830e1882),(208,p 0x18c60a1082)] ?_
  decide +kernel

theorem step6277 : Forces 14 118 9 [1,0,7,0,4,0,0,6,0,0,8,2,3] [] Required := by
  refine priced 10000 [(714,p 0x6db2d282a990628f1883162882),(179,p 0x6d325282278e628b14830e1882),(357,p 0x174c94a089e318a14840e1882),(179,p 0x174c94a089a318a14840e1882),(357,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step2667 : Forces 14 118 8 [1,0,7,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6271⟩, True.intro⟩, step6272⟩, True.intro⟩, step6273⟩, step6274⟩, True.intro⟩, step6275⟩, step6276⟩, step6277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2668 : Forces 14 118 8 [1,0,0,7,4,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6db35282a992628831079a3082),(233,p 0x1b6db2d282a99062883106962882),(407,p 0x1b6db2d282a99062873106962882),(73,p 0x1b6db29282689062873106962882),(160,p 0x1b6d729282689062873105962882),(73,p 0x1b6d729282688e62873105962882),(102,p 0x36aa64a5044631848a1082),(58,p 0x356b12949118c60a1082),(102,p 0x356b12948f18c60a1082)] ?_
  decide +kernel

theorem step2669 : Forces 14 118 8 [1,0,0,0,4,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 10004 [(370,p 0x1b6db35282a51cc24e52279a3082),(186,p 0x1b6db35282a49cc24e51e69a3082),(370,p 0x1b6d529282241cc20e51a58e1882),(185,p 0xdaa99294111ce61238e1882),(556,p 0xb5ac38a1082)] ?_
  decide +kernel

end Pure14L118
