import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13241 : Forces 14 118 10 [1,7,0,0,4,0,0,0,0,6,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step24959 : Forces 14 118 11 [1,7,9,0,4,0,0,0,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step24960 : Forces 14 118 11 [1,7,9,10,4,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step46310 : Forces 14 118 12 [1,7,9,0,4,10,0,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step46311 : Forces 14 118 12 [1,7,9,11,4,10,0,0,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step84871 : Forces 14 118 13 [1,7,9,0,4,10,11,0,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step84872 : Forces 14 118 13 [1,7,9,12,4,10,11,0,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step131993 : Forces 14 118 14 [1,7,9,0,4,10,11,12,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131994 : Forces 14 118 14 [1,7,9,13,4,10,11,12,0,6,0,2,3] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step131995 : Forces 14 118 14 [1,7,9,0,4,10,11,12,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step131996 : Forces 14 118 14 [1,7,9,0,4,10,11,12,0,6,13,2,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step84873 : Forces 14 118 13 [1,7,9,0,4,10,11,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step131993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131995⟩, True.intro⟩, step131996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84874 : Forces 14 118 13 [1,7,9,0,4,10,11,0,12,6,0,2,3] [] Required := by
  refine priced 10001 [(811,p 0x1b356a1ab495290712830841478c41852082902),(540,p 0x3662d44c841c2908),(1081,p 0x4210)] ?_
  decide +kernel

theorem step84875 : Forces 14 118 13 [1,7,9,0,4,10,11,0,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46312 : Forces 14 118 12 [1,7,9,0,4,10,11,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84873⟩, step84874⟩, True.intro⟩, step84875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84876 : Forces 14 118 13 [1,7,9,0,4,10,0,11,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84877 : Forces 14 118 13 [1,7,9,12,4,10,0,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step131997 : Forces 14 118 14 [1,7,9,0,4,10,12,11,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131998 : Forces 14 118 14 [1,7,9,13,4,10,12,11,0,6,0,2,3] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step131999 : Forces 14 118 14 [1,7,9,0,4,10,12,11,13,6,0,2,3] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step132000 : Forces 14 118 14 [1,7,9,0,4,10,12,11,0,6,13,2,3] [] Required := by
  refine priced 9999 [(833,p 0xd94940949c68c41852082902),(834,p 0x5494a02908),(833,p 0x4a52)] ?_
  decide +kernel

theorem step84878 : Forces 14 118 13 [1,7,9,0,4,10,12,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step131997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131999⟩, True.intro⟩, step132000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84879 : Forces 14 118 13 [1,7,9,0,4,10,0,11,12,6,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step84880 : Forces 14 118 13 [1,7,9,0,4,10,0,11,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46313 : Forces 14 118 12 [1,7,9,0,4,10,0,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84877⟩, True.intro⟩, True.intro⟩, step84878⟩, True.intro⟩, step84879⟩, True.intro⟩, step84880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46314 : Forces 14 118 12 [1,7,9,0,4,10,0,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step46315 : Forces 14 118 12 [1,7,9,0,4,10,0,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24961 : Forces 14 118 11 [1,7,9,0,4,10,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46311⟩, True.intro⟩, True.intro⟩, step46312⟩, step46313⟩, step46314⟩, True.intro⟩, step46315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46316 : Forces 14 118 12 [1,7,9,0,4,0,10,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step46317 : Forces 14 118 12 [1,7,9,11,4,0,10,0,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step84881 : Forces 14 118 13 [1,7,9,0,4,11,10,0,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step84882 : Forces 14 118 13 [1,7,9,12,4,11,10,0,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step132001 : Forces 14 118 14 [1,7,9,0,4,11,10,12,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132002 : Forces 14 118 14 [1,7,9,13,4,11,10,12,0,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step132003 : Forces 14 118 14 [1,7,9,0,4,11,10,12,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step132004 : Forces 14 118 14 [1,7,9,0,4,11,10,12,0,6,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84883 : Forces 14 118 13 [1,7,9,0,4,11,10,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step132001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132003⟩, True.intro⟩, step132004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84884 : Forces 14 118 13 [1,7,9,0,4,11,10,0,12,6,0,2,3] [] Required := by
  refine priced 10001 [(811,p 0x1b356a1ab495290712830841478c41852082902),(540,p 0x3662d44c841c2908),(1081,p 0x4210)] ?_
  decide +kernel

theorem step84885 : Forces 14 118 13 [1,7,9,0,4,11,10,0,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46318 : Forces 14 118 12 [1,7,9,0,4,11,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84883⟩, step84884⟩, True.intro⟩, step84885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46319 : Forces 14 118 12 [1,7,9,0,4,0,10,11,0,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step46320 : Forces 14 118 12 [1,7,9,0,4,0,10,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step46321 : Forces 14 118 12 [1,7,9,0,4,0,10,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24962 : Forces 14 118 11 [1,7,9,0,4,0,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46317⟩, True.intro⟩, step46318⟩, True.intro⟩, step46319⟩, step46320⟩, True.intro⟩, step46321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46322 : Forces 14 118 12 [1,7,9,0,4,0,0,10,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step46323 : Forces 14 118 12 [1,7,9,11,4,0,0,10,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step84886 : Forces 14 118 13 [1,7,9,0,4,11,0,10,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84887 : Forces 14 118 13 [1,7,9,12,4,11,0,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step132005 : Forces 14 118 14 [1,7,9,0,4,11,12,10,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132006 : Forces 14 118 14 [1,7,9,13,4,11,12,10,0,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step132007 : Forces 14 118 14 [1,7,9,0,4,11,12,10,13,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step132008 : Forces 14 118 14 [1,7,9,0,4,11,12,10,0,6,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84888 : Forces 14 118 13 [1,7,9,0,4,11,12,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step132005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132007⟩, True.intro⟩, step132008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84889 : Forces 14 118 13 [1,7,9,0,4,11,0,10,12,6,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step84890 : Forces 14 118 13 [1,7,9,0,4,11,0,10,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46324 : Forces 14 118 12 [1,7,9,0,4,11,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84887⟩, True.intro⟩, True.intro⟩, step84888⟩, True.intro⟩, step84889⟩, True.intro⟩, step84890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46325 : Forces 14 118 12 [1,7,9,0,4,0,11,10,0,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step46326 : Forces 14 118 12 [1,7,9,0,4,0,0,10,11,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step46327 : Forces 14 118 12 [1,7,9,0,4,0,0,10,0,6,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24963 : Forces 14 118 11 [1,7,9,0,4,0,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46323⟩, True.intro⟩, step46324⟩, step46325⟩, True.intro⟩, step46326⟩, True.intro⟩, step46327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24964 : Forces 14 118 11 [1,7,9,0,4,0,0,0,10,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step24965 : Forces 14 118 11 [1,7,9,0,4,0,0,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step13242 : Forces 14 118 10 [1,7,9,0,4,0,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step24959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24960⟩, True.intro⟩, step24961⟩, step24962⟩, step24963⟩, step24964⟩, True.intro⟩, step24965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13243 : Forces 14 118 10 [1,7,0,9,4,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0xd9ab51b5d54c8314418834518828c2),(334,p 0xd9ab51b5d54c8314398834518828c2),(333,p 0xd9ab51b553448314398834518828c2)] ?_
  decide +kernel

theorem step24966 : Forces 14 118 11 [1,7,0,0,4,9,0,0,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step46328 : Forces 14 118 12 [1,7,10,0,4,9,0,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step46329 : Forces 14 118 12 [1,7,10,11,4,9,0,0,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step46330 : Forces 14 118 12 [1,7,10,0,4,9,11,0,0,6,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x366ad46d5290712830841478c41852082902),(417,p 0xd9ab5154c841c2908),(417,p 0x264210)] ?_
  decide +kernel

theorem step84891 : Forces 14 118 13 [1,7,10,0,4,9,0,11,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84892 : Forces 14 118 13 [1,7,10,12,4,9,0,11,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step160209 : Forces 14 118 15 [1,7,10,0,4,9,12,11,0,6,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160210 : Forces 14 118 15 [1,7,10,14,4,9,12,11,0,6,0,2,3] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step160211 : Forces 14 118 15 [1,7,10,0,4,9,12,11,14,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step160212 : Forces 14 118 15 [1,7,10,0,4,9,12,11,0,6,14,2,3] [] Required := by
  refine collision 4 7 9 13 25 ?_
  decide +kernel

theorem step132009 : Forces 14 118 14 [1,7,10,0,4,9,12,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step160209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160211⟩, True.intro⟩, step160212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84893 : Forces 14 118 13 [1,7,10,0,4,9,12,11,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step132009
  decide +kernel

theorem step84894 : Forces 14 118 13 [1,7,10,0,4,9,0,11,12,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step84895 : Forces 14 118 13 [1,7,10,0,4,9,0,11,0,6,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46331 : Forces 14 118 12 [1,7,10,0,4,9,0,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84892⟩, True.intro⟩, True.intro⟩, step84893⟩, True.intro⟩, step84894⟩, True.intro⟩, step84895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46332 : Forces 14 118 12 [1,7,10,0,4,9,0,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step46333 : Forces 14 118 12 [1,7,10,0,4,9,0,0,0,6,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24967 : Forces 14 118 11 [1,7,10,0,4,9,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46329⟩, True.intro⟩, True.intro⟩, step46330⟩, step46331⟩, step46332⟩, True.intro⟩, step46333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24968 : Forces 14 118 11 [1,7,0,10,4,9,0,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(270,p 0x6cd5a8daea92730839441c834518828c2),(406,p 0x6cd5a8daea92730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c834518828c2),(135,p 0x366ad455344839839ca24318818c2)] ?_
  decide +kernel

theorem step24969 : Forces 14 118 11 [1,7,0,0,4,9,10,0,0,6,0,2,3] [] Required := by
  refine priced 10000 [(132,p 0x6cd5a8db2520e290612828f34618830c2),(657,p 0x6cd5a8daa520e250610828f34518828c2),(527,p 0x1b316a2a990838b1c318818c2),(263,p 0x842018c6)] ?_
  decide +kernel

theorem step46334 : Forces 14 118 12 [1,7,0,0,4,9,0,10,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step84896 : Forces 14 118 13 [1,7,11,0,4,9,0,10,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84897 : Forces 14 118 13 [1,7,11,12,4,9,0,10,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step160213 : Forces 14 118 15 [1,7,11,0,4,9,12,10,0,6,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160214 : Forces 14 118 15 [1,7,11,14,4,9,12,10,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step160215 : Forces 14 118 15 [1,7,11,0,4,9,12,10,14,6,0,2,3] [] Required := by
  refine priced 10002 [(606,p 0x1b356a1ab48d5a088e41862083102),(455,p 0x6cd5a82908)] ?_
  decide +kernel

theorem step160216 : Forces 14 118 15 [1,7,11,0,4,9,12,10,0,6,14,2,3] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step132010 : Forces 14 118 14 [1,7,11,0,4,9,12,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step160213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160215⟩, True.intro⟩, step160216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84898 : Forces 14 118 13 [1,7,11,0,4,9,12,10,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step132010
  decide +kernel

theorem step84899 : Forces 14 118 13 [1,7,11,0,4,9,0,10,12,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step84900 : Forces 14 118 13 [1,7,11,0,4,9,0,10,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step46335 : Forces 14 118 12 [1,7,11,0,4,9,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84897⟩, True.intro⟩, True.intro⟩, step84898⟩, True.intro⟩, step84899⟩, True.intro⟩, step84900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46336 : Forces 14 118 12 [1,7,0,11,4,9,0,10,0,6,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46337 : Forces 14 118 12 [1,7,0,0,4,9,11,10,0,6,0,2,3] [] Required := by
  refine priced 10005 [(439,p 0x366ad46cd4a0524e29261492913c618830c2),(614,p 0x6cd5a8a94940d2c318818c2),(175,p 0x6cd5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step46338 : Forces 14 118 12 [1,7,0,0,4,9,0,10,11,6,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step46339 : Forces 14 118 12 [1,7,0,0,4,9,0,10,0,6,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24970 : Forces 14 118 11 [1,7,0,0,4,9,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46335⟩, step46336⟩, True.intro⟩, True.intro⟩, step46337⟩, True.intro⟩, step46338⟩, True.intro⟩, step46339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24971 : Forces 14 118 11 [1,7,0,0,4,9,0,0,10,6,0,2,3] [] Required := by
  refine priced 10004 [(103,p 0x6cd5a86ad26d528e612728f34618830c2),(516,p 0x6cd5a86ad265524e612728f34618830c2),(103,p 0x6cd5a86ad25d524e612728f34518828c2),(412,p 0x3662d44d11ce60e728b1c318818c2),(309,p 0x739c18c6)] ?_
  decide +kernel

theorem step24972 : Forces 14 118 11 [1,7,0,0,4,9,0,0,0,6,10,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b5511ce60e728d24318818c2),(1363,p 0x154d11ce60e728d1c318818c2),(1364,p 0x2a88e738b1c318818c2),(1363,p 0x44739c2108)] ?_
  decide +kernel

theorem step13244 : Forces 14 118 10 [1,7,0,0,4,9,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step24966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24967⟩, step24968⟩, True.intro⟩, True.intro⟩, step24969⟩, step24970⟩, step24971⟩, True.intro⟩, step24972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24973 : Forces 14 118 11 [1,7,0,0,4,0,9,0,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step46340 : Forces 14 118 12 [1,7,10,0,4,0,9,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step46341 : Forces 14 118 12 [1,7,10,11,4,0,9,0,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step46342 : Forces 14 118 12 [1,7,10,0,4,11,9,0,0,6,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x366ad46d5290712830841478c41852082902),(417,p 0xd9ab5154c841c2908),(417,p 0x264210)] ?_
  decide +kernel

theorem step84901 : Forces 14 118 13 [1,7,10,0,4,0,9,11,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84902 : Forces 14 118 13 [1,7,10,12,4,0,9,11,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step132011 : Forces 14 118 14 [1,7,10,0,4,12,9,11,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132012 : Forces 14 118 14 [1,7,10,13,4,12,9,11,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step160217 : Forces 14 118 15 [1,7,10,0,4,12,9,11,13,6,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160218 : Forces 14 118 15 [1,7,10,14,4,12,9,11,13,6,0,2,3] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step160219 : Forces 14 118 15 [1,7,10,0,4,12,9,11,13,6,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132013 : Forces 14 118 14 [1,7,10,0,4,12,9,11,13,6,0,2,3] [] Required := by
  refine splitGap ?_ step160217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132014 : Forces 14 118 14 [1,7,10,0,4,12,9,11,0,6,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84903 : Forces 14 118 13 [1,7,10,0,4,12,9,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step132011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132013⟩, True.intro⟩, step132014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84904 : Forces 14 118 13 [1,7,10,0,4,0,9,11,12,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step84905 : Forces 14 118 13 [1,7,10,0,4,0,9,11,0,6,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46343 : Forces 14 118 12 [1,7,10,0,4,0,9,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84902⟩, True.intro⟩, step84903⟩, True.intro⟩, True.intro⟩, step84904⟩, True.intro⟩, step84905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46344 : Forces 14 118 12 [1,7,10,0,4,0,9,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step46345 : Forces 14 118 12 [1,7,10,0,4,0,9,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step24974 : Forces 14 118 11 [1,7,10,0,4,0,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46341⟩, True.intro⟩, step46342⟩, True.intro⟩, step46343⟩, step46344⟩, True.intro⟩, step46345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24975 : Forces 14 118 11 [1,7,0,10,4,0,9,0,0,6,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8dae520e4c8314398834518828c2),(257,p 0x6cd5a8baa4a0e44831439882c518828c2),(128,p 0x6ad621081a318a)] ?_
  decide +kernel

theorem step24976 : Forces 14 118 11 [1,7,0,0,4,10,9,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(171,p 0x6cd5a8db6520e29061482913c618830c2),(598,p 0x6cd5a8daa520e250610828f34518828c2),(428,p 0x1b356a2a990838b1c318818c2),(512,p 0x842018c6)] ?_
  decide +kernel

theorem step46346 : Forces 14 118 12 [1,7,0,0,4,0,9,10,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step46347 : Forces 14 118 12 [1,7,11,0,4,0,9,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step46348 : Forces 14 118 12 [1,7,0,11,4,0,9,10,0,6,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step84906 : Forces 14 118 13 [1,7,0,0,4,11,9,10,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84907 : Forces 14 118 13 [1,7,12,0,4,11,9,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step84908 : Forces 14 118 13 [1,7,0,12,4,11,9,10,0,6,0,2,3] [] Required := by
  refine priced 9997 [(361,p 0x6cd5a8d98940a49c4a4c2c518828c2),(844,p 0x366ad454a4a0524e2c418820c2),(120,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step84909 : Forces 14 118 13 [1,7,0,0,4,11,9,10,12,6,0,2,3] [] Required := by
  refine priced 9997 [(645,p 0x6cd5a86ad2356818b3913c618830c2),(161,p 0xd9ab50b1c318818c2)] ?_
  decide +kernel

theorem step84910 : Forces 14 118 13 [1,7,0,0,4,11,9,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step46349 : Forces 14 118 12 [1,7,0,0,4,11,9,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84907⟩, step84908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84909⟩, True.intro⟩, step84910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46350 : Forces 14 118 12 [1,7,0,0,4,0,9,10,11,6,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46351 : Forces 14 118 12 [1,7,0,0,4,0,9,10,0,6,11,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step24977 : Forces 14 118 11 [1,7,0,0,4,0,9,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46347⟩, step46348⟩, True.intro⟩, step46349⟩, True.intro⟩, True.intro⟩, step46350⟩, True.intro⟩, step46351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24978 : Forces 14 118 11 [1,7,0,0,4,0,9,0,10,6,0,2,3] [] Required := by
  refine priced 10000 [(465,p 0x6cd5a86ad25ca41c992628f34518828c2),(233,p 0x6cd5a86ad254a41c990628f2c518828c2),(232,p 0x6cd5a86ad254a41c990628d2c518828c2),(233,p 0x3662d44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step24979 : Forces 14 118 11 [1,7,0,0,4,0,9,0,0,6,10,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13245 : Forces 14 118 10 [1,7,0,0,4,0,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step24973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24974⟩, step24975⟩, True.intro⟩, step24976⟩, True.intro⟩, step24977⟩, step24978⟩, True.intro⟩, step24979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24980 : Forces 14 118 11 [1,7,0,0,4,0,0,9,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step46352 : Forces 14 118 12 [1,7,10,0,4,0,0,9,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step46353 : Forces 14 118 12 [1,7,10,11,4,0,0,9,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step84911 : Forces 14 118 13 [1,7,10,0,4,11,0,9,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84912 : Forces 14 118 13 [1,7,10,12,4,11,0,9,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132015 : Forces 14 118 14 [1,7,10,0,4,11,12,9,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132016 : Forces 14 118 14 [1,7,10,13,4,11,12,9,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step132017 : Forces 14 118 14 [1,7,10,0,4,11,12,9,13,6,0,2,3] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step132018 : Forces 14 118 14 [1,7,10,0,4,11,12,9,0,6,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84913 : Forces 14 118 13 [1,7,10,0,4,11,12,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step132015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132017⟩, True.intro⟩, step132018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84914 : Forces 14 118 13 [1,7,10,0,4,11,0,9,12,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step84915 : Forces 14 118 13 [1,7,10,0,4,11,0,9,0,6,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46354 : Forces 14 118 12 [1,7,10,0,4,11,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84912⟩, True.intro⟩, True.intro⟩, step84913⟩, True.intro⟩, step84914⟩, True.intro⟩, step84915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84916 : Forces 14 118 13 [1,7,10,0,4,0,11,9,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84917 : Forces 14 118 13 [1,7,10,12,4,0,11,9,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step132019 : Forces 14 118 14 [1,7,10,0,4,12,11,9,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132020 : Forces 14 118 14 [1,7,10,13,4,12,11,9,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step132021 : Forces 14 118 14 [1,7,10,0,4,12,11,9,13,6,0,2,3] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step132022 : Forces 14 118 14 [1,7,10,0,4,12,11,9,0,6,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84918 : Forces 14 118 13 [1,7,10,0,4,12,11,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step132019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132021⟩, True.intro⟩, step132022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84919 : Forces 14 118 13 [1,7,10,0,4,0,11,9,12,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step84920 : Forces 14 118 13 [1,7,10,0,4,0,11,9,0,6,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46355 : Forces 14 118 12 [1,7,10,0,4,0,11,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84917⟩, True.intro⟩, step84918⟩, True.intro⟩, True.intro⟩, step84919⟩, True.intro⟩, step84920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46356 : Forces 14 118 12 [1,7,10,0,4,0,0,9,11,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step46357 : Forces 14 118 12 [1,7,10,0,4,0,0,9,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step24981 : Forces 14 118 11 [1,7,10,0,4,0,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46353⟩, True.intro⟩, step46354⟩, step46355⟩, True.intro⟩, step46356⟩, True.intro⟩, step46357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24982 : Forces 14 118 11 [1,7,0,10,4,0,0,9,0,6,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d9694154c8314398834518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(128,p 0xd5ac79a318a)] ?_
  decide +kernel

theorem step46358 : Forces 14 118 12 [1,7,0,0,4,10,0,9,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step84921 : Forces 14 118 13 [1,7,11,0,4,10,0,9,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84922 : Forces 14 118 13 [1,7,11,12,4,10,0,9,0,6,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132023 : Forces 14 118 14 [1,7,11,0,4,10,12,9,0,6,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132024 : Forces 14 118 14 [1,7,11,13,4,10,12,9,0,6,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step132025 : Forces 14 118 14 [1,7,11,0,4,10,12,9,13,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step132026 : Forces 14 118 14 [1,7,11,0,4,10,12,9,0,6,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step84923 : Forces 14 118 13 [1,7,11,0,4,10,12,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step132023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132025⟩, True.intro⟩, step132026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84924 : Forces 14 118 13 [1,7,11,0,4,10,0,9,12,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step84925 : Forces 14 118 13 [1,7,11,0,4,10,0,9,0,6,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46359 : Forces 14 118 12 [1,7,11,0,4,10,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84922⟩, True.intro⟩, True.intro⟩, step84923⟩, True.intro⟩, step84924⟩, True.intro⟩, step84925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46360 : Forces 14 118 12 [1,7,0,11,4,10,0,9,0,6,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46361 : Forces 14 118 12 [1,7,0,0,4,10,11,9,0,6,0,2,3] [] Required := by
  refine priced 10005 [(439,p 0x366ad46cd4a0524e29261492913c618830c2),(614,p 0x6cd5a8a94940d2c318818c2),(175,p 0x6cd5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step46362 : Forces 14 118 12 [1,7,0,0,4,10,0,9,11,6,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step46363 : Forces 14 118 12 [1,7,0,0,4,10,0,9,0,6,11,2,3] [] Required := by
  refine priced 20 [(1,p 0xd9a941524e612728f34618830c2),(1,p 0xa92941120e60e728d2c318818c2),(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step24983 : Forces 14 118 11 [1,7,0,0,4,10,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46359⟩, step46360⟩, True.intro⟩, True.intro⟩, step46361⟩, True.intro⟩, step46362⟩, True.intro⟩, step46363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46364 : Forces 14 118 12 [1,7,0,0,4,0,10,9,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step46365 : Forces 14 118 12 [1,7,11,0,4,0,10,9,0,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step46366 : Forces 14 118 12 [1,7,0,11,4,0,10,9,0,6,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step84926 : Forces 14 118 13 [1,7,0,0,4,11,10,9,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84927 : Forces 14 118 13 [1,7,12,0,4,11,10,9,0,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step84928 : Forces 14 118 13 [1,7,0,12,4,11,10,9,0,6,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step84929 : Forces 14 118 13 [1,7,0,0,4,11,10,9,12,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step84930 : Forces 14 118 13 [1,7,0,0,4,11,10,9,0,6,12,2,3] [] Required := by
  refine priced 10002 [(370,p 0x1b2d2814938f2c518828c2),(371,p 0x1b292812938d2c518828c2),(1111,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step46367 : Forces 14 118 12 [1,7,0,0,4,11,10,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step84926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84927⟩, step84928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84929⟩, True.intro⟩, step84930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46368 : Forces 14 118 12 [1,7,0,0,4,0,10,9,11,6,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46369 : Forces 14 118 12 [1,7,0,0,4,0,10,9,0,6,11,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step24984 : Forces 14 118 11 [1,7,0,0,4,0,10,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step46364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46365⟩, step46366⟩, True.intro⟩, step46367⟩, True.intro⟩, True.intro⟩, step46368⟩, True.intro⟩, step46369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24985 : Forces 14 118 11 [1,7,0,0,4,0,0,9,10,6,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step24986 : Forces 14 118 11 [1,7,0,0,4,0,0,9,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13246 : Forces 14 118 10 [1,7,0,0,4,0,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step24980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24981⟩, step24982⟩, True.intro⟩, step24983⟩, step24984⟩, True.intro⟩, step24985⟩, True.intro⟩, step24986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13247 : Forces 14 118 10 [1,7,0,0,4,0,0,0,9,6,0,2,3] [] Required := by
  refine priced 10001 [(427,p 0xd9ab50d5a4caa992628f34518828c2),(257,p 0xd9ab50d5a4baa990628f34518828c2),(256,p 0xd9ab50d5a4aaa890628d2c518828c2),(86,p 0x6cc5a89a278e628b1c318818c2),(342,p 0x3c631818c6),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step13248 : Forces 14 118 10 [1,7,0,0,4,0,0,0,0,6,9,2,3] [] Required := by
  refine priced 10004 [(217,p 0x36daa990628f2c518828c2),(653,p 0x36aa6890628f2c518828c2),(652,p 0x2a9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step6287 : Forces 14 118 9 [1,7,0,0,4,0,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step13241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13242⟩, step13243⟩, True.intro⟩, step13244⟩, step13245⟩, step13246⟩, step13247⟩, True.intro⟩, step13248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2684 : Forces 14 118 8 [1,7,0,0,4,0,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6287
  decide +kernel

theorem step2685 : Forces 14 118 8 [1,0,7,0,4,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b356a36aaa990628d1883162882),(222,p 0x1b356a36aaa890628d1883162882),(111,p 0x1b356a2aaa288e628b14830e1882),(222,p 0x1b356a2aaa278e628b10830e1882),(778,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step2686 : Forces 14 118 8 [1,0,0,7,4,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b356a36daa992628831079a3082),(233,p 0x1b356a36baa99062883106962882),(407,p 0x1b356a36baa99062873106962882),(73,p 0x1b356a36aa689062873106962882),(160,p 0x1b356a2eaa689062873105962882),(73,p 0x1b356a2eaa688e62873105962882),(102,p 0x6ad64d344631848a1082),(58,p 0x1ab59345118c60a1082),(102,p 0x1ab59344f18c60a1082)] ?_
  decide +kernel

theorem step2687 : Forces 14 118 8 [1,0,0,0,4,7,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(826,p 0x1b356a36baa49cc20e51e6962882),(29,p 0x1b356a2eaa241cc20e51a6962882),(114,p 0x1b356a2a9a241cc20e51648e1882),(142,p 0xd9ab5154d11ce61638e1882),(456,p 0x44739c38a1082),(114,p 0x842038a1082)] ?_
  decide +kernel

end Pure14L118
