import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13681 : Forces 14 118 10 [1,6,0,0,8,0,0,0,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step26452 : Forces 14 118 11 [1,6,9,0,8,0,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step26453 : Forces 14 118 11 [1,6,9,10,8,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step48851 : Forces 14 118 12 [1,6,9,0,8,10,0,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step48852 : Forces 14 118 12 [1,6,9,11,8,10,0,0,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step86940 : Forces 14 118 13 [1,6,9,0,8,10,11,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86941 : Forces 14 118 13 [1,6,9,12,8,10,11,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step132926 : Forces 14 118 14 [1,6,9,0,8,10,11,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132927 : Forces 14 118 14 [1,6,9,13,8,10,11,12,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step132928 : Forces 14 118 14 [1,6,9,0,8,10,11,12,13,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step132929 : Forces 14 118 14 [1,6,9,0,8,10,11,12,0,4,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step86942 : Forces 14 118 13 [1,6,9,0,8,10,11,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132928⟩, True.intro⟩, step132929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86943 : Forces 14 118 13 [1,6,9,0,8,10,11,0,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86944 : Forces 14 118 13 [1,6,9,0,8,10,11,0,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step48853 : Forces 14 118 12 [1,6,9,0,8,10,11,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86942⟩, step86943⟩, True.intro⟩, step86944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86945 : Forces 14 118 13 [1,6,9,0,8,10,0,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86946 : Forces 14 118 13 [1,6,9,12,8,10,0,11,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132930 : Forces 14 118 14 [1,6,9,0,8,10,12,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132931 : Forces 14 118 14 [1,6,9,13,8,10,12,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step160665 : Forces 14 118 15 [1,6,9,0,8,10,12,11,13,4,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160666 : Forces 14 118 15 [1,6,9,14,8,10,12,11,13,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step160667 : Forces 14 118 15 [1,6,9,0,8,10,12,11,13,4,14,2,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step132932 : Forces 14 118 14 [1,6,9,0,8,10,12,11,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step160665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132933 : Forces 14 118 14 [1,6,9,0,8,10,12,11,0,4,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step86947 : Forces 14 118 13 [1,6,9,0,8,10,12,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132932⟩, True.intro⟩, step132933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86948 : Forces 14 118 13 [1,6,9,0,8,10,0,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step86949 : Forces 14 118 13 [1,6,9,0,8,10,0,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step48854 : Forces 14 118 12 [1,6,9,0,8,10,0,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86946⟩, True.intro⟩, True.intro⟩, step86947⟩, True.intro⟩, step86948⟩, True.intro⟩, step86949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48855 : Forces 14 118 12 [1,6,9,0,8,10,0,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48856 : Forces 14 118 12 [1,6,9,0,8,10,0,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26454 : Forces 14 118 11 [1,6,9,0,8,10,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48852⟩, True.intro⟩, True.intro⟩, step48853⟩, step48854⟩, step48855⟩, True.intro⟩, step48856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26455 : Forces 14 118 11 [1,6,9,0,8,0,10,0,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step26456 : Forces 14 118 11 [1,6,9,0,8,0,0,10,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8d94941544831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step26457 : Forces 14 118 11 [1,6,9,0,8,0,0,0,10,4,0,2,3] [] Required := by
  refine priced 5001 [(121,p 0x6cd5a86ad26d554931478c41852082902),(282,p 0x6cd5a86ad25d54c831478c41852082902),(81,p 0x6cd5a86ad255344731468a41842082102),(242,p 0x1e318c)] ?_
  decide +kernel

theorem step26458 : Forces 14 118 11 [1,6,9,0,8,0,0,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13682 : Forces 14 118 10 [1,6,9,0,8,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26453⟩, True.intro⟩, step26454⟩, step26455⟩, step26456⟩, step26457⟩, True.intro⟩, step26458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13683 : Forces 14 118 10 [1,6,0,9,8,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0xd9ab51b5d54c8314418834518828c2),(334,p 0xd9ab51b5d54c8314398834518828c2),(333,p 0xd9ab51b553448314398834518828c2)] ?_
  decide +kernel

theorem step26459 : Forces 14 118 11 [1,6,0,0,8,9,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step26460 : Forces 14 118 11 [1,6,10,0,8,9,0,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step26461 : Forces 14 118 11 [1,6,0,10,8,9,0,0,0,4,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8daea90730839439c834518828c2)] ?_
  decide +kernel

theorem step48857 : Forces 14 118 12 [1,6,0,0,8,9,10,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step48858 : Forces 14 118 12 [1,6,11,0,8,9,10,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48859 : Forces 14 118 12 [1,6,0,11,8,9,10,0,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step86950 : Forces 14 118 13 [1,6,0,0,8,9,10,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step86951 : Forces 14 118 13 [1,6,12,0,8,9,10,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step86952 : Forces 14 118 13 [1,6,0,12,8,9,10,11,0,4,0,2,3] [] Required := by
  refine priced 9999 [(682,p 0x6cd5a8d96940a49c4a4c34518828c2),(227,p 0x366ad464a4a0524e34518828c2),(227,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step86953 : Forces 14 118 13 [1,6,0,0,8,9,10,11,12,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step86954 : Forces 14 118 13 [1,6,0,0,8,9,10,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step48860 : Forces 14 118 12 [1,6,0,0,8,9,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86951⟩, step86952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86953⟩, True.intro⟩, step86954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48861 : Forces 14 118 12 [1,6,0,0,8,9,10,0,11,4,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step48862 : Forces 14 118 12 [1,6,0,0,8,9,10,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step26462 : Forces 14 118 11 [1,6,0,0,8,9,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48858⟩, step48859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48860⟩, step48861⟩, True.intro⟩, step48862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48863 : Forces 14 118 12 [1,6,0,0,8,9,0,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step48864 : Forces 14 118 12 [1,6,11,0,8,9,0,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48865 : Forces 14 118 12 [1,6,0,11,8,9,0,10,0,4,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x366ad46cb4a0a92730839439c834518828c2),(527,p 0x366ad46ca4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step86955 : Forces 14 118 13 [1,6,0,0,8,9,11,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step132934 : Forces 14 118 14 [1,6,12,0,8,9,11,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132935 : Forces 14 118 14 [1,6,12,13,8,9,11,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step132936 : Forces 14 118 14 [1,6,12,0,8,9,11,10,13,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step132937 : Forces 14 118 14 [1,6,12,0,8,9,11,10,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step86956 : Forces 14 118 13 [1,6,12,0,8,9,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132936⟩, True.intro⟩, step132937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86957 : Forces 14 118 13 [1,6,0,12,8,9,11,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step86958 : Forces 14 118 13 [1,6,0,0,8,9,11,10,12,4,0,2,3] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad2356818b38f34518828c2),(682,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step86959 : Forces 14 118 13 [1,6,0,0,8,9,11,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step48866 : Forces 14 118 12 [1,6,0,0,8,9,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86956⟩, step86957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86958⟩, True.intro⟩, step86959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48867 : Forces 14 118 12 [1,6,0,0,8,9,0,10,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step48868 : Forces 14 118 12 [1,6,0,0,8,9,0,10,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step26463 : Forces 14 118 11 [1,6,0,0,8,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48864⟩, step48865⟩, True.intro⟩, True.intro⟩, step48866⟩, True.intro⟩, step48867⟩, True.intro⟩, step48868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26464 : Forces 14 118 11 [1,6,0,0,8,9,0,0,10,4,0,2,3] [] Required := by
  refine priced 80 [(1,p 0x6cd5a86ad26d528e612728f34518828c2),(5,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x6cd5a86ad255524e60e728d2c418820c2),(2,p 0x739c18c6)] ?_
  decide +kernel

theorem step26465 : Forces 14 118 11 [1,6,0,0,8,9,0,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(517,p 0x1b5d524e610728f34518828c2),(62,p 0x1755320e610728f2c518828c2),(27,p 0x1755320e60e728d2c518828c2),(418,p 0x1755320e60e728d24418820c2),(27,p 0x174d31ce60e728d24418820c2),(10,p 0x9a688e730d1c318818c2),(99,p 0x9a688e730b1c318818c2),(275,p 0x9a688e73091c318818c2),(10,p 0x2699073891c318818c2),(79,p 0x134c839c48e18c4),(10,p 0x1344839c48e18c4),(179,p 0x1344739c2108)] ?_
  decide +kernel

theorem step13684 : Forces 14 118 10 [1,6,0,0,8,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26460⟩, step26461⟩, True.intro⟩, True.intro⟩, step26462⟩, step26463⟩, step26464⟩, True.intro⟩, step26465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26466 : Forces 14 118 11 [1,6,0,0,8,0,9,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step48869 : Forces 14 118 12 [1,6,10,0,8,0,9,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step48870 : Forces 14 118 12 [1,6,10,11,8,0,9,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step86960 : Forces 14 118 13 [1,6,10,0,8,11,9,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86961 : Forces 14 118 13 [1,6,10,12,8,11,9,0,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step132938 : Forces 14 118 14 [1,6,10,0,8,11,9,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132939 : Forces 14 118 14 [1,6,10,13,8,11,9,12,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step132940 : Forces 14 118 14 [1,6,10,0,8,11,9,12,13,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step132941 : Forces 14 118 14 [1,6,10,0,8,11,9,12,0,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step86962 : Forces 14 118 13 [1,6,10,0,8,11,9,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132940⟩, True.intro⟩, step132941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86963 : Forces 14 118 13 [1,6,10,0,8,11,9,0,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step86964 : Forces 14 118 13 [1,6,10,0,8,11,9,0,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48871 : Forces 14 118 12 [1,6,10,0,8,11,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86962⟩, step86963⟩, True.intro⟩, step86964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48872 : Forces 14 118 12 [1,6,10,0,8,0,9,11,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step48873 : Forces 14 118 12 [1,6,10,0,8,0,9,0,11,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step48874 : Forces 14 118 12 [1,6,10,0,8,0,9,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26467 : Forces 14 118 11 [1,6,10,0,8,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48870⟩, True.intro⟩, step48871⟩, True.intro⟩, step48872⟩, step48873⟩, True.intro⟩, step48874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26468 : Forces 14 118 11 [1,6,0,10,8,0,9,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(35,p 0x6cd5a8db66a0e54a314498844718838c2),(249,p 0x6cd5a8daa520e4c8314418834518828c2),(709,p 0x6cd5a8daa520e44831439882c518828c2),(142,p 0x6cd5a8aa6420e447314318824318818c2)] ?_
  decide +kernel

theorem step48875 : Forces 14 118 12 [1,6,0,0,8,10,9,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step48876 : Forces 14 118 12 [1,6,11,0,8,10,9,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step48877 : Forces 14 118 12 [1,6,0,11,8,10,9,0,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step86965 : Forces 14 118 13 [1,6,0,0,8,10,9,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step86966 : Forces 14 118 13 [1,6,12,0,8,10,9,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step86967 : Forces 14 118 13 [1,6,0,12,8,10,9,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step86968 : Forces 14 118 13 [1,6,0,0,8,10,9,11,12,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step86969 : Forces 14 118 13 [1,6,0,0,8,10,9,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step48878 : Forces 14 118 12 [1,6,0,0,8,10,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86966⟩, step86967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86968⟩, True.intro⟩, step86969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48879 : Forces 14 118 12 [1,6,0,0,8,10,9,0,11,4,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step48880 : Forces 14 118 12 [1,6,0,0,8,10,9,0,0,4,11,2,3] [] Required := by
  refine priced 10001 [(517,p 0xdae520e250610828f34518828c2),(62,p 0xbaa4a0e210610828f2c518828c2),(27,p 0x5d5250710830d2c518828c2),(418,p 0x5d5250710830d24418820c2),(27,p 0x2e992838d24418820c2),(10,p 0x26990838d1c318818c2),(99,p 0x26990838b1c318818c2),(285,p 0x2699083891c318818c2),(79,p 0x134c841c48e18c4),(10,p 0x1344841c48e18c4),(179,p 0x4c84202108)] ?_
  decide +kernel

theorem step26469 : Forces 14 118 11 [1,6,0,0,8,10,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48876⟩, step48877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48878⟩, step48879⟩, True.intro⟩, step48880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48881 : Forces 14 118 12 [1,6,0,0,8,0,9,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step86970 : Forces 14 118 13 [1,6,11,0,8,0,9,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86971 : Forces 14 118 13 [1,6,11,12,8,0,9,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a0524e4483143188),(556,p 0x1b356a2a5250292722318a)] ?_
  decide +kernel

theorem step132942 : Forces 14 118 14 [1,6,11,0,8,12,9,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132943 : Forces 14 118 14 [1,6,11,13,8,12,9,10,0,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step132944 : Forces 14 118 14 [1,6,11,0,8,12,9,10,13,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step132945 : Forces 14 118 14 [1,6,11,0,8,12,9,10,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step86972 : Forces 14 118 13 [1,6,11,0,8,12,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132944⟩, True.intro⟩, step132945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86973 : Forces 14 118 13 [1,6,11,0,8,0,9,10,12,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step86974 : Forces 14 118 13 [1,6,11,0,8,0,9,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48882 : Forces 14 118 12 [1,6,11,0,8,0,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86971⟩, True.intro⟩, step86972⟩, True.intro⟩, True.intro⟩, step86973⟩, True.intro⟩, step86974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48883 : Forces 14 118 12 [1,6,0,11,8,0,9,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step48884 : Forces 14 118 12 [1,6,0,0,8,11,9,10,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48885 : Forces 14 118 12 [1,6,0,0,8,0,9,10,11,4,0,2,3] [] Required := by
  refine priced 10001 [(185,p 0x366ad435691ab40c59ca92628f34518828c2),(556,p 0x1b356a1ab48b5a0990628f34518828c2),(185,p 0x1b356a1ab48b5a0990628f2c518828c2),(555,p 0x631818c6)] ?_
  decide +kernel

theorem step48886 : Forces 14 118 12 [1,6,0,0,8,0,9,10,0,4,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step26470 : Forces 14 118 11 [1,6,0,0,8,0,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48882⟩, step48883⟩, True.intro⟩, step48884⟩, True.intro⟩, True.intro⟩, step48885⟩, True.intro⟩, step48886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26471 : Forces 14 118 11 [1,6,0,0,8,0,9,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step26472 : Forces 14 118 11 [1,6,0,0,8,0,9,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(517,p 0x1b5ca41c990628f34518828c2),(62,p 0x1754941c890628f2c518828c2),(27,p 0x1754941c88e628d2c518828c2),(418,p 0x1754941c88e628d24418820c2),(27,p 0x174c941c78e628d24418820c2),(10,p 0x134c841c78c628d1c318818c2),(99,p 0x134c841c78c628b1c318818c2),(275,p 0x134c841c78c62891c318818c2),(10,p 0x134c841c68c62891c318818c2),(79,p 0x9a6420e34631448e18c4),(10,p 0x26890838631848e18c4),(179,p 0x99084063182108)] ?_
  decide +kernel

theorem step13685 : Forces 14 118 10 [1,6,0,0,8,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26467⟩, step26468⟩, True.intro⟩, step26469⟩, True.intro⟩, step26470⟩, step26471⟩, True.intro⟩, step26472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26473 : Forces 14 118 11 [1,6,0,0,8,0,0,9,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step48887 : Forces 14 118 12 [1,6,10,0,8,0,0,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48888 : Forces 14 118 12 [1,6,10,11,8,0,0,9,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step86975 : Forces 14 118 13 [1,6,10,0,8,11,0,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86976 : Forces 14 118 13 [1,6,10,12,8,11,0,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step132946 : Forces 14 118 14 [1,6,10,0,8,11,12,9,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132947 : Forces 14 118 14 [1,6,10,13,8,11,12,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step132948 : Forces 14 118 14 [1,6,10,0,8,11,12,9,13,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step132949 : Forces 14 118 14 [1,6,10,0,8,11,12,9,0,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step86977 : Forces 14 118 13 [1,6,10,0,8,11,12,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132948⟩, True.intro⟩, step132949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86978 : Forces 14 118 13 [1,6,10,0,8,11,0,9,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step86979 : Forces 14 118 13 [1,6,10,0,8,11,0,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48889 : Forces 14 118 12 [1,6,10,0,8,11,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86976⟩, True.intro⟩, True.intro⟩, step86977⟩, True.intro⟩, step86978⟩, True.intro⟩, step86979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48890 : Forces 14 118 12 [1,6,10,0,8,0,11,9,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step48891 : Forces 14 118 12 [1,6,10,0,8,0,0,9,11,4,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step48892 : Forces 14 118 12 [1,6,10,0,8,0,0,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26474 : Forces 14 118 11 [1,6,10,0,8,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48888⟩, True.intro⟩, step48889⟩, step48890⟩, True.intro⟩, step48891⟩, True.intro⟩, step48892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26475 : Forces 14 118 11 [1,6,0,10,8,0,0,9,0,4,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step48893 : Forces 14 118 12 [1,6,0,0,8,10,0,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step48894 : Forces 14 118 12 [1,6,11,0,8,10,0,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step48895 : Forces 14 118 12 [1,6,0,11,8,10,0,9,0,4,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x366ad46cb4a0a92730839439c834518828c2),(527,p 0x366ad46ca4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step86980 : Forces 14 118 13 [1,6,0,0,8,10,11,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step86981 : Forces 14 118 13 [1,6,12,0,8,10,11,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step86982 : Forces 14 118 13 [1,6,0,12,8,10,11,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step86983 : Forces 14 118 13 [1,6,0,0,8,10,11,9,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step86984 : Forces 14 118 13 [1,6,0,0,8,10,11,9,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step48896 : Forces 14 118 12 [1,6,0,0,8,10,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86981⟩, step86982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86983⟩, True.intro⟩, step86984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48897 : Forces 14 118 12 [1,6,0,0,8,10,0,9,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step48898 : Forces 14 118 12 [1,6,0,0,8,10,0,9,0,4,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step26476 : Forces 14 118 11 [1,6,0,0,8,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48894⟩, step48895⟩, True.intro⟩, True.intro⟩, step48896⟩, True.intro⟩, step48897⟩, True.intro⟩, step48898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48899 : Forces 14 118 12 [1,6,0,0,8,0,10,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step86985 : Forces 14 118 13 [1,6,11,0,8,0,10,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86986 : Forces 14 118 13 [1,6,11,12,8,0,10,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a0524e4483143188),(556,p 0x1b356a2a5250292722318a)] ?_
  decide +kernel

theorem step132950 : Forces 14 118 14 [1,6,11,0,8,12,10,9,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132951 : Forces 14 118 14 [1,6,11,13,8,12,10,9,0,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step132952 : Forces 14 118 14 [1,6,11,0,8,12,10,9,13,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step132953 : Forces 14 118 14 [1,6,11,0,8,12,10,9,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step86987 : Forces 14 118 13 [1,6,11,0,8,12,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132952⟩, True.intro⟩, step132953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86988 : Forces 14 118 13 [1,6,11,0,8,0,10,9,12,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step86989 : Forces 14 118 13 [1,6,11,0,8,0,10,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48900 : Forces 14 118 12 [1,6,11,0,8,0,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86986⟩, True.intro⟩, step86987⟩, True.intro⟩, True.intro⟩, step86988⟩, True.intro⟩, step86989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48901 : Forces 14 118 12 [1,6,0,11,8,0,10,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step48902 : Forces 14 118 12 [1,6,0,0,8,11,10,9,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48903 : Forces 14 118 12 [1,6,0,0,8,0,10,9,11,4,0,2,3] [] Required := by
  refine priced 10001 [(185,p 0x366ad435691ab40c59ca92628f34518828c2),(556,p 0x1b356a1ab48b5a0990628f34518828c2),(185,p 0x1b356a1ab48b5a0990628f2c518828c2),(555,p 0x631818c6)] ?_
  decide +kernel

theorem step48904 : Forces 14 118 12 [1,6,0,0,8,0,10,9,0,4,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step26477 : Forces 14 118 11 [1,6,0,0,8,0,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48900⟩, step48901⟩, True.intro⟩, step48902⟩, True.intro⟩, True.intro⟩, step48903⟩, True.intro⟩, step48904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26478 : Forces 14 118 11 [1,6,0,0,8,0,0,9,10,4,0,2,3] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34518828c2),(2,p 0x6cd5a86ad22d682a990628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step26479 : Forces 14 118 11 [1,6,0,0,8,0,0,9,0,4,10,2,3] [] Required := by
  refine priced 10001 [(517,p 0x1b2d282a990628f34518828c2),(62,p 0x17292826890628f2c518828c2),(27,p 0x1729282688e628d2c518828c2),(418,p 0x1729282688e628d24418820c2),(27,p 0x1725282678e628d24418820c2),(10,p 0x1325282278c628d1c318818c2),(99,p 0x1325282278c628b1c318818c2),(275,p 0x1325282278c62891c318818c2),(10,p 0x1325282268c62891c318818c2),(79,p 0x992941134631448e18c4),(10,p 0x4a5244631848e18c4),(179,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step13686 : Forces 14 118 10 [1,6,0,0,8,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26474⟩, step26475⟩, True.intro⟩, step26476⟩, step26477⟩, True.intro⟩, step26478⟩, True.intro⟩, step26479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13687 : Forces 14 118 10 [1,6,0,0,8,0,0,0,9,4,0,2,3] [] Required := by
  refine priced 10001 [(427,p 0xd9ab50d5a4caa992628f34518828c2),(257,p 0xd9ab50d5a4baa990628f34518828c2),(256,p 0xd9ab50d5a4aaa890628d2c518828c2),(86,p 0x6cc5a89a278e628b1c318818c2),(342,p 0x3c631818c6),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step13688 : Forces 14 118 10 [1,6,0,0,8,0,0,0,0,4,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f34518828c2),(2,p 0x2aaa688e628d24418820c2),(2,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step6486 : Forces 14 118 9 [1,6,0,0,8,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13682⟩, step13683⟩, True.intro⟩, step13684⟩, step13685⟩, step13686⟩, step13687⟩, True.intro⟩, step13688⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
