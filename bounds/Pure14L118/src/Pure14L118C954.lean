import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21929 : Forces 14 118 10 [1,7,0,0,6,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step40988 : Forces 14 118 11 [1,7,9,0,6,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step40989 : Forces 14 118 11 [1,7,9,10,6,0,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step40990 : Forces 14 118 11 [1,7,9,0,6,10,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step78954 : Forces 14 118 12 [1,7,9,0,6,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78955 : Forces 14 118 12 [1,7,9,11,6,0,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step78956 : Forces 14 118 12 [1,7,9,0,6,11,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step127302 : Forces 14 118 13 [1,7,9,0,6,0,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127303 : Forces 14 118 13 [1,7,9,12,6,0,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step158053 : Forces 14 118 14 [1,7,9,0,6,12,10,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158054 : Forces 14 118 14 [1,7,9,13,6,12,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step158055 : Forces 14 118 14 [1,7,9,0,6,12,10,11,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158056 : Forces 14 118 14 [1,7,9,0,6,12,10,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127304 : Forces 14 118 13 [1,7,9,0,6,12,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158055⟩, True.intro⟩, step158056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127305 : Forces 14 118 13 [1,7,9,0,6,0,10,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127306 : Forces 14 118 13 [1,7,9,0,6,0,10,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78957 : Forces 14 118 12 [1,7,9,0,6,0,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127303⟩, True.intro⟩, step127304⟩, True.intro⟩, True.intro⟩, step127305⟩, True.intro⟩, step127306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78958 : Forces 14 118 12 [1,7,9,0,6,0,10,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step78959 : Forces 14 118 12 [1,7,9,0,6,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40991 : Forces 14 118 11 [1,7,9,0,6,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78955⟩, True.intro⟩, step78956⟩, True.intro⟩, step78957⟩, step78958⟩, True.intro⟩, step78959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78960 : Forces 14 118 12 [1,7,9,0,6,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78961 : Forces 14 118 12 [1,7,9,11,6,0,0,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step78962 : Forces 14 118 12 [1,7,9,0,6,11,0,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step127307 : Forces 14 118 13 [1,7,9,0,6,0,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127308 : Forces 14 118 13 [1,7,9,12,6,0,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step158057 : Forces 14 118 14 [1,7,9,0,6,12,11,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158058 : Forces 14 118 14 [1,7,9,13,6,12,11,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step158059 : Forces 14 118 14 [1,7,9,0,6,12,11,10,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158060 : Forces 14 118 14 [1,7,9,0,6,12,11,10,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127309 : Forces 14 118 13 [1,7,9,0,6,12,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158059⟩, True.intro⟩, step158060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127310 : Forces 14 118 13 [1,7,9,0,6,0,11,10,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127311 : Forces 14 118 13 [1,7,9,0,6,0,11,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step78963 : Forces 14 118 12 [1,7,9,0,6,0,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127308⟩, True.intro⟩, step127309⟩, True.intro⟩, True.intro⟩, step127310⟩, True.intro⟩, step127311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78964 : Forces 14 118 12 [1,7,9,0,6,0,0,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41554831478c41852082902),(454,p 0x366ad4356916b4154c831478c41852082902),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step78965 : Forces 14 118 12 [1,7,9,0,6,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40992 : Forces 14 118 11 [1,7,9,0,6,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78961⟩, True.intro⟩, step78962⟩, step78963⟩, True.intro⟩, step78964⟩, True.intro⟩, step78965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40993 : Forces 14 118 11 [1,7,9,0,6,0,0,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255544831468a41852082902),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step40994 : Forces 14 118 11 [1,7,9,0,6,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step21930 : Forces 14 118 10 [1,7,9,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40989⟩, True.intro⟩, step40990⟩, step40991⟩, step40992⟩, step40993⟩, True.intro⟩, step40994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21931 : Forces 14 118 10 [1,7,0,9,6,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831439882c518828c2)] ?_
  decide +kernel

theorem step40995 : Forces 14 118 11 [1,7,0,0,6,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step78966 : Forces 14 118 12 [1,7,10,0,6,9,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78967 : Forces 14 118 12 [1,7,10,11,6,9,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step127312 : Forces 14 118 13 [1,7,10,0,6,9,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127313 : Forces 14 118 13 [1,7,10,12,6,9,11,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step158061 : Forces 14 118 14 [1,7,10,0,6,9,11,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158062 : Forces 14 118 14 [1,7,10,13,6,9,11,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step158063 : Forces 14 118 14 [1,7,10,0,6,9,11,12,13,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step158064 : Forces 14 118 14 [1,7,10,0,6,9,11,12,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step127314 : Forces 14 118 13 [1,7,10,0,6,9,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158063⟩, True.intro⟩, step158064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158065 : Forces 14 118 14 [1,7,10,0,6,9,11,0,12,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step158066 : Forces 14 118 14 [1,7,10,13,6,9,11,0,12,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step172376 : Forces 14 118 15 [1,7,10,0,6,9,11,13,12,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172377 : Forces 14 118 15 [1,7,10,14,6,9,11,13,12,4,0,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step172378 : Forces 14 118 15 [1,7,10,0,6,9,11,13,12,4,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step158067 : Forces 14 118 14 [1,7,10,0,6,9,11,13,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step172376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158068 : Forces 14 118 14 [1,7,10,0,6,9,11,0,12,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step127315 : Forces 14 118 13 [1,7,10,0,6,9,11,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step158065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158067⟩, True.intro⟩, True.intro⟩, step158068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127316 : Forces 14 118 13 [1,7,10,0,6,9,11,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78968 : Forces 14 118 12 [1,7,10,0,6,9,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127314⟩, step127315⟩, True.intro⟩, step127316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127317 : Forces 14 118 13 [1,7,10,0,6,9,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127318 : Forces 14 118 13 [1,7,10,12,6,9,0,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step158069 : Forces 14 118 14 [1,7,10,0,6,9,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158070 : Forces 14 118 14 [1,7,10,13,6,9,12,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step158071 : Forces 14 118 14 [1,7,10,0,6,9,12,11,13,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step158072 : Forces 14 118 14 [1,7,10,0,6,9,12,11,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step127319 : Forces 14 118 13 [1,7,10,0,6,9,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158071⟩, True.intro⟩, step158072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127320 : Forces 14 118 13 [1,7,10,0,6,9,0,11,12,4,0,3,2] [] Required := by
  refine priced 5001 [(373,p 0x1b356a1ab48d5a0a94730939478c41862083102),(75,p 0xd9ab50b5a488e73073942908)] ?_
  decide +kernel

theorem step127321 : Forces 14 118 13 [1,7,10,0,6,9,0,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78969 : Forces 14 118 12 [1,7,10,0,6,9,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127318⟩, True.intro⟩, True.intro⟩, step127319⟩, True.intro⟩, step127320⟩, True.intro⟩, step127321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78970 : Forces 14 118 12 [1,7,10,0,6,9,0,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step78971 : Forces 14 118 12 [1,7,10,0,6,9,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step40996 : Forces 14 118 11 [1,7,10,0,6,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78967⟩, True.intro⟩, True.intro⟩, step78968⟩, step78969⟩, step78970⟩, True.intro⟩, step78971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40997 : Forces 14 118 11 [1,7,0,10,6,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step78972 : Forces 14 118 12 [1,7,0,0,6,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step78973 : Forces 14 118 12 [1,7,11,0,6,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step78974 : Forces 14 118 12 [1,7,0,11,6,9,10,0,0,4,0,3,2] [] Required := by
  refine priced 40 [(3,p 0x1b356a36b948389418420a34518828c2),(1,p 0x1b356a36a908388418420a34518828c2)] ?_
  decide +kernel

theorem step127322 : Forces 14 118 13 [1,7,0,0,6,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127323 : Forces 14 118 13 [1,7,12,0,6,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step127324 : Forces 14 118 13 [1,7,0,12,6,9,10,11,0,4,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step127325 : Forces 14 118 13 [1,7,0,0,6,9,10,11,12,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad4356916b40f34518828c2),(172,p 0x1b356a1ab48d2c418820c2)] ?_
  decide +kernel

theorem step127326 : Forces 14 118 13 [1,7,0,0,6,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step78975 : Forces 14 118 12 [1,7,0,0,6,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127323⟩, step127324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127325⟩, True.intro⟩, step127326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78976 : Forces 14 118 12 [1,7,0,0,6,9,10,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step78977 : Forces 14 118 12 [1,7,0,0,6,9,10,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step40998 : Forces 14 118 11 [1,7,0,0,6,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78973⟩, step78974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78975⟩, step78976⟩, True.intro⟩, step78977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78978 : Forces 14 118 12 [1,7,0,0,6,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step127327 : Forces 14 118 13 [1,7,11,0,6,9,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127328 : Forces 14 118 13 [1,7,11,12,6,9,0,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step158073 : Forces 14 118 14 [1,7,11,0,6,9,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158074 : Forces 14 118 14 [1,7,11,13,6,9,12,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step158075 : Forces 14 118 14 [1,7,11,0,6,9,12,10,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step158076 : Forces 14 118 14 [1,7,11,0,6,9,12,10,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step127329 : Forces 14 118 13 [1,7,11,0,6,9,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158075⟩, True.intro⟩, step158076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127330 : Forces 14 118 13 [1,7,11,0,6,9,0,10,12,4,0,3,2] [] Required := by
  refine priced 5001 [(373,p 0x1b356a1ab48d5a0a94730939478c41862083102),(75,p 0xd9ab50b5a488e73073942908)] ?_
  decide +kernel

theorem step127331 : Forces 14 118 13 [1,7,11,0,6,9,0,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step78979 : Forces 14 118 12 [1,7,11,0,6,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127328⟩, True.intro⟩, True.intro⟩, step127329⟩, True.intro⟩, step127330⟩, True.intro⟩, step127331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78980 : Forces 14 118 12 [1,7,0,11,6,9,0,10,0,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad46cb4a0a90730839439c834518828c2)] ?_
  decide +kernel

theorem step127332 : Forces 14 118 13 [1,7,0,0,6,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127333 : Forces 14 118 13 [1,7,12,0,6,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step127334 : Forces 14 118 13 [1,7,0,12,6,9,11,10,0,4,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step127335 : Forces 14 118 13 [1,7,0,0,6,9,11,10,12,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step127336 : Forces 14 118 13 [1,7,0,0,6,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step78981 : Forces 14 118 12 [1,7,0,0,6,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127333⟩, step127334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127335⟩, True.intro⟩, step127336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78982 : Forces 14 118 12 [1,7,0,0,6,9,0,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step78983 : Forces 14 118 12 [1,7,0,0,6,9,0,10,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step40999 : Forces 14 118 11 [1,7,0,0,6,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78979⟩, step78980⟩, True.intro⟩, True.intro⟩, step78981⟩, True.intro⟩, step78982⟩, True.intro⟩, step78983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41000 : Forces 14 118 11 [1,7,0,0,6,9,0,0,10,4,0,3,2] [] Required := by
  refine priced 9997 [(265,p 0x6cd5a86ad26d528e610728f34518828c2),(634,p 0x6cd5a86ad25d524e610728f34518828c2),(53,p 0x6cd5a86ad25511ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step41001 : Forces 14 118 11 [1,7,0,0,6,9,0,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step21932 : Forces 14 118 10 [1,7,0,0,6,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40996⟩, step40997⟩, True.intro⟩, True.intro⟩, step40998⟩, step40999⟩, step41000⟩, True.intro⟩, step41001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41002 : Forces 14 118 11 [1,7,0,0,6,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step78984 : Forces 14 118 12 [1,7,10,0,6,0,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78985 : Forces 14 118 12 [1,7,10,11,6,0,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step78986 : Forces 14 118 12 [1,7,10,0,6,11,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step127337 : Forces 14 118 13 [1,7,10,0,6,0,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127338 : Forces 14 118 13 [1,7,10,12,6,0,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step127339 : Forces 14 118 13 [1,7,10,0,6,12,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step127340 : Forces 14 118 13 [1,7,10,0,6,0,9,11,12,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902)] ?_
  decide +kernel

theorem step127341 : Forces 14 118 13 [1,7,10,0,6,0,9,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78987 : Forces 14 118 12 [1,7,10,0,6,0,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127338⟩, True.intro⟩, step127339⟩, True.intro⟩, True.intro⟩, step127340⟩, True.intro⟩, step127341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78988 : Forces 14 118 12 [1,7,10,0,6,0,9,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step78989 : Forces 14 118 12 [1,7,10,0,6,0,9,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41003 : Forces 14 118 11 [1,7,10,0,6,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78985⟩, True.intro⟩, step78986⟩, True.intro⟩, step78987⟩, step78988⟩, True.intro⟩, step78989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41004 : Forces 14 118 11 [1,7,0,10,6,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8dae520e448314418834518828c2)] ?_
  decide +kernel

theorem step78990 : Forces 14 118 12 [1,7,0,0,6,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step78991 : Forces 14 118 12 [1,7,11,0,6,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step78992 : Forces 14 118 12 [1,7,0,11,6,10,9,0,0,4,0,3,2] [] Required := by
  refine priced 10004 [(769,p 0x1b356a36b948389418420a34518828c2),(193,p 0x1b356a36a908388418420a34518828c2),(96,p 0xd9ab51544841c420c24318818c2)] ?_
  decide +kernel

theorem step127342 : Forces 14 118 13 [1,7,0,0,6,10,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127343 : Forces 14 118 13 [1,7,12,0,6,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step127344 : Forces 14 118 13 [1,7,0,12,6,10,9,11,0,4,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step127345 : Forces 14 118 13 [1,7,0,0,6,10,9,11,12,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127346 : Forces 14 118 13 [1,7,0,0,6,10,9,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78993 : Forces 14 118 12 [1,7,0,0,6,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127343⟩, step127344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127345⟩, True.intro⟩, step127346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78994 : Forces 14 118 12 [1,7,0,0,6,10,9,0,11,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e290610828f34518828c2),(172,p 0x1b356a1ab495290710830d2c418820c2)] ?_
  decide +kernel

theorem step78995 : Forces 14 118 12 [1,7,0,0,6,10,9,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step41005 : Forces 14 118 11 [1,7,0,0,6,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78991⟩, step78992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78993⟩, step78994⟩, True.intro⟩, step78995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78996 : Forces 14 118 12 [1,7,0,0,6,0,9,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step78997 : Forces 14 118 12 [1,7,11,0,6,0,9,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step78998 : Forces 14 118 12 [1,7,0,11,6,0,9,10,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step127347 : Forces 14 118 13 [1,7,0,0,6,11,9,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127348 : Forces 14 118 13 [1,7,12,0,6,11,9,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step127349 : Forces 14 118 13 [1,7,0,12,6,11,9,10,0,4,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step127350 : Forces 14 118 13 [1,7,0,0,6,11,9,10,12,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step127351 : Forces 14 118 13 [1,7,0,0,6,11,9,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78999 : Forces 14 118 12 [1,7,0,0,6,11,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127348⟩, step127349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127350⟩, True.intro⟩, step127351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79000 : Forces 14 118 12 [1,7,0,0,6,0,9,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step79001 : Forces 14 118 12 [1,7,0,0,6,0,9,10,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c88e628d2c518828c2),(1250,p 0x5494a078c628b24318818c2),(1250,p 0x14948f18c51618c6)] ?_
  decide +kernel

theorem step41006 : Forces 14 118 11 [1,7,0,0,6,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78997⟩, step78998⟩, True.intro⟩, step78999⟩, True.intro⟩, True.intro⟩, step79000⟩, True.intro⟩, step79001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41007 : Forces 14 118 11 [1,7,0,0,6,0,9,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41ca90628f34518828c2),(263,p 0x6cd5a86ad254a41c990628d2c518828c2),(264,p 0x6cd5a86ad254a41c88e628d2c418820c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step41008 : Forces 14 118 11 [1,7,0,0,6,0,9,0,0,4,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21933 : Forces 14 118 10 [1,7,0,0,6,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41003⟩, step41004⟩, True.intro⟩, step41005⟩, True.intro⟩, step41006⟩, step41007⟩, True.intro⟩, step41008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41009 : Forces 14 118 11 [1,7,0,0,6,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step79002 : Forces 14 118 12 [1,7,10,0,6,0,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79003 : Forces 14 118 12 [1,7,10,11,6,0,0,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step79004 : Forces 14 118 12 [1,7,10,0,6,11,0,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step127352 : Forces 14 118 13 [1,7,10,0,6,0,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127353 : Forces 14 118 13 [1,7,10,12,6,0,11,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step127354 : Forces 14 118 13 [1,7,10,0,6,12,11,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step127355 : Forces 14 118 13 [1,7,10,0,6,0,11,9,12,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad054931478c41852082902),(454,p 0xd9ab50d5a45ad04c831478c41852082902)] ?_
  decide +kernel

theorem step127356 : Forces 14 118 13 [1,7,10,0,6,0,11,9,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step79005 : Forces 14 118 12 [1,7,10,0,6,0,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127353⟩, True.intro⟩, step127354⟩, True.intro⟩, True.intro⟩, step127355⟩, True.intro⟩, step127356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79006 : Forces 14 118 12 [1,7,10,0,6,0,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41554831478c41852082902),(454,p 0x366ad4356916b4154c831478c41852082902),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step79007 : Forces 14 118 12 [1,7,10,0,6,0,0,9,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41010 : Forces 14 118 11 [1,7,10,0,6,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79003⟩, True.intro⟩, step79004⟩, step79005⟩, True.intro⟩, step79006⟩, True.intro⟩, step79007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41011 : Forces 14 118 11 [1,7,0,10,6,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d969415448314398834518828c2),(527,p 0x6cd5a8d94941544831439882c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step79008 : Forces 14 118 12 [1,7,0,0,6,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step127357 : Forces 14 118 13 [1,7,11,0,6,10,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127358 : Forces 14 118 13 [1,7,11,12,6,10,0,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step158077 : Forces 14 118 14 [1,7,11,0,6,10,12,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158078 : Forces 14 118 14 [1,7,11,13,6,10,12,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step158079 : Forces 14 118 14 [1,7,11,0,6,10,12,9,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step158080 : Forces 14 118 14 [1,7,11,0,6,10,12,9,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step127359 : Forces 14 118 13 [1,7,11,0,6,10,12,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158079⟩, True.intro⟩, step158080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127360 : Forces 14 118 13 [1,7,11,0,6,10,0,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127361 : Forces 14 118 13 [1,7,11,0,6,10,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step79009 : Forces 14 118 12 [1,7,11,0,6,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127358⟩, True.intro⟩, True.intro⟩, step127359⟩, True.intro⟩, step127360⟩, True.intro⟩, step127361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79010 : Forces 14 118 12 [1,7,0,11,6,10,0,9,0,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad46cb4a0a90730839439c834518828c2)] ?_
  decide +kernel

theorem step127362 : Forces 14 118 13 [1,7,0,0,6,10,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127363 : Forces 14 118 13 [1,7,12,0,6,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step127364 : Forces 14 118 13 [1,7,0,12,6,10,11,9,0,4,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step127365 : Forces 14 118 13 [1,7,0,0,6,10,11,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127366 : Forces 14 118 13 [1,7,0,0,6,10,11,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step79011 : Forces 14 118 12 [1,7,0,0,6,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127363⟩, step127364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127365⟩, True.intro⟩, step127366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79012 : Forces 14 118 12 [1,7,0,0,6,10,0,9,11,4,0,3,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step79013 : Forces 14 118 12 [1,7,0,0,6,10,0,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step41012 : Forces 14 118 11 [1,7,0,0,6,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79009⟩, step79010⟩, True.intro⟩, True.intro⟩, step79011⟩, True.intro⟩, step79012⟩, True.intro⟩, step79013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79014 : Forces 14 118 12 [1,7,0,0,6,0,10,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step79015 : Forces 14 118 12 [1,7,11,0,6,0,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step79016 : Forces 14 118 12 [1,7,0,11,6,0,10,9,0,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad46cb4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step127367 : Forces 14 118 13 [1,7,0,0,6,11,10,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127368 : Forces 14 118 13 [1,7,12,0,6,11,10,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step127369 : Forces 14 118 13 [1,7,0,12,6,11,10,9,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step127370 : Forces 14 118 13 [1,7,0,0,6,11,10,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step127371 : Forces 14 118 13 [1,7,0,0,6,11,10,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79017 : Forces 14 118 12 [1,7,0,0,6,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127368⟩, step127369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127370⟩, True.intro⟩, step127371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79018 : Forces 14 118 12 [1,7,0,0,6,0,10,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step79019 : Forces 14 118 12 [1,7,0,0,6,0,10,9,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c88e628d2c518828c2),(1250,p 0x5494a078c628b24318818c2),(1250,p 0x14948f18c51618c6)] ?_
  decide +kernel

theorem step41013 : Forces 14 118 11 [1,7,0,0,6,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79015⟩, step79016⟩, True.intro⟩, step79017⟩, True.intro⟩, True.intro⟩, step79018⟩, True.intro⟩, step79019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41014 : Forces 14 118 11 [1,7,0,0,6,0,0,9,10,4,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step41015 : Forces 14 118 11 [1,7,0,0,6,0,0,9,0,4,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21934 : Forces 14 118 10 [1,7,0,0,6,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41010⟩, step41011⟩, True.intro⟩, step41012⟩, step41013⟩, True.intro⟩, step41014⟩, True.intro⟩, step41015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21935 : Forces 14 118 10 [1,7,0,0,6,0,0,0,9,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0xd9ab50d5a4baa990628f34518828c2),(172,p 0xd9ab50d5a4aaa88e628d2c418820c2),(345,p 0x113c631818c6)] ?_
  decide +kernel

theorem step21936 : Forces 14 118 10 [1,7,0,0,6,0,0,0,0,4,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11780 : Forces 14 118 9 [1,7,0,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21930⟩, step21931⟩, True.intro⟩, step21932⟩, step21933⟩, step21934⟩, step21935⟩, True.intro⟩, step21936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4958 : Forces 14 118 8 [1,7,0,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11780
  decide +kernel

end Pure14L118
