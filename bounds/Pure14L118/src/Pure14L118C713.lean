import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36667 : Forces 14 118 11 [1,4,9,0,7,0,0,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step36668 : Forces 14 118 11 [1,4,9,10,7,0,0,0,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step69523 : Forces 14 118 12 [1,4,9,0,7,10,0,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69524 : Forces 14 118 12 [1,4,9,11,7,10,0,0,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step115861 : Forces 14 118 13 [1,4,9,0,7,10,11,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115862 : Forces 14 118 13 [1,4,9,12,7,10,11,0,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step177961 : Forces 14 118 16 [1,4,9,0,7,10,11,12,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177962 : Forces 14 118 16 [1,4,9,15,7,10,11,12,0,3,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step183569 : Forces 14 118 17 [1,4,9,0,7,10,11,12,15,3,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183570 : Forces 14 118 17 [1,4,9,16,7,10,11,12,15,3,0,6,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183571 : Forces 14 118 17 [1,4,9,0,7,10,11,12,15,3,16,6,2] [] Required := by
  refine collision 7 9 9 13 27 ?_
  decide +kernel

theorem step177963 : Forces 14 118 16 [1,4,9,0,7,10,11,12,15,3,0,6,2] [] Required := by
  refine splitGap ?_ step183569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177964 : Forces 14 118 16 [1,4,9,0,7,10,11,12,0,3,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step169028 : Forces 14 118 15 [1,4,9,0,7,10,11,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177963⟩, True.intro⟩, step177964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151593 : Forces 14 118 14 [1,4,9,0,7,10,11,12,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169028
  decide +kernel

theorem step115863 : Forces 14 118 13 [1,4,9,0,7,10,11,12,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151593
  decide +kernel

theorem step115864 : Forces 14 118 13 [1,4,9,0,7,10,11,0,12,3,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab497290712830841478c41852082902),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step115865 : Forces 14 118 13 [1,4,9,0,7,10,11,0,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step69525 : Forces 14 118 12 [1,4,9,0,7,10,11,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115863⟩, step115864⟩, True.intro⟩, step115865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115866 : Forces 14 118 13 [1,4,9,0,7,10,0,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115867 : Forces 14 118 13 [1,4,9,12,7,10,0,11,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177965 : Forces 14 118 16 [1,4,9,0,7,10,12,11,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177966 : Forces 14 118 16 [1,4,9,15,7,10,12,11,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step177967 : Forces 14 118 16 [1,4,9,0,7,10,12,11,15,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step177968 : Forces 14 118 16 [1,4,9,0,7,10,12,11,0,3,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step169029 : Forces 14 118 15 [1,4,9,0,7,10,12,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177967⟩, True.intro⟩, step177968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151594 : Forces 14 118 14 [1,4,9,0,7,10,12,11,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169029
  decide +kernel

theorem step115868 : Forces 14 118 13 [1,4,9,0,7,10,12,11,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151594
  decide +kernel

theorem step115869 : Forces 14 118 13 [1,4,9,0,7,10,0,11,12,3,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step115870 : Forces 14 118 13 [1,4,9,0,7,10,0,11,0,3,12,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step69526 : Forces 14 118 12 [1,4,9,0,7,10,0,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115867⟩, True.intro⟩, True.intro⟩, step115868⟩, True.intro⟩, step115869⟩, True.intro⟩, step115870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69527 : Forces 14 118 12 [1,4,9,0,7,10,0,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69528 : Forces 14 118 12 [1,4,9,0,7,10,0,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step36669 : Forces 14 118 11 [1,4,9,0,7,10,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69524⟩, True.intro⟩, True.intro⟩, step69525⟩, step69526⟩, step69527⟩, True.intro⟩, step69528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69529 : Forces 14 118 12 [1,4,9,0,7,0,10,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step69530 : Forces 14 118 12 [1,4,9,11,7,0,10,0,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step115871 : Forces 14 118 13 [1,4,9,0,7,11,10,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115872 : Forces 14 118 13 [1,4,9,12,7,11,10,0,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step177969 : Forces 14 118 16 [1,4,9,0,7,11,10,12,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177970 : Forces 14 118 16 [1,4,9,15,7,11,10,12,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step177971 : Forces 14 118 16 [1,4,9,0,7,11,10,12,15,3,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step177972 : Forces 14 118 16 [1,4,9,0,7,11,10,12,0,3,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step169030 : Forces 14 118 15 [1,4,9,0,7,11,10,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177971⟩, True.intro⟩, step177972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151595 : Forces 14 118 14 [1,4,9,0,7,11,10,12,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169030
  decide +kernel

theorem step115873 : Forces 14 118 13 [1,4,9,0,7,11,10,12,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151595
  decide +kernel

theorem step115874 : Forces 14 118 13 [1,4,9,0,7,11,10,0,12,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290710830841468a41852082902),(1,p 0x4210)] ?_
  decide +kernel

theorem step115875 : Forces 14 118 13 [1,4,9,0,7,11,10,0,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69531 : Forces 14 118 12 [1,4,9,0,7,11,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115873⟩, step115874⟩, True.intro⟩, step115875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69532 : Forces 14 118 12 [1,4,9,0,7,0,10,11,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step69533 : Forces 14 118 12 [1,4,9,0,7,0,10,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69534 : Forces 14 118 12 [1,4,9,0,7,0,10,0,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36670 : Forces 14 118 11 [1,4,9,0,7,0,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69530⟩, True.intro⟩, step69531⟩, True.intro⟩, step69532⟩, step69533⟩, True.intro⟩, step69534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69535 : Forces 14 118 12 [1,4,9,0,7,0,0,10,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step69536 : Forces 14 118 12 [1,4,9,11,7,0,0,10,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step115876 : Forces 14 118 13 [1,4,9,0,7,11,0,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115877 : Forces 14 118 13 [1,4,9,12,7,11,0,10,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177973 : Forces 14 118 16 [1,4,9,0,7,11,12,10,0,3,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177974 : Forces 14 118 16 [1,4,9,15,7,11,12,10,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step177975 : Forces 14 118 16 [1,4,9,0,7,11,12,10,15,3,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step177976 : Forces 14 118 16 [1,4,9,0,7,11,12,10,0,3,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step169031 : Forces 14 118 15 [1,4,9,0,7,11,12,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step177973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177975⟩, True.intro⟩, step177976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151596 : Forces 14 118 14 [1,4,9,0,7,11,12,10,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step169031
  decide +kernel

theorem step115878 : Forces 14 118 13 [1,4,9,0,7,11,12,10,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151596
  decide +kernel

theorem step115879 : Forces 14 118 13 [1,4,9,0,7,11,0,10,12,3,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step115880 : Forces 14 118 13 [1,4,9,0,7,11,0,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69537 : Forces 14 118 12 [1,4,9,0,7,11,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115877⟩, True.intro⟩, True.intro⟩, step115878⟩, True.intro⟩, step115879⟩, True.intro⟩, step115880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69538 : Forces 14 118 12 [1,4,9,0,7,0,11,10,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step69539 : Forces 14 118 12 [1,4,9,0,7,0,0,10,11,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69540 : Forces 14 118 12 [1,4,9,0,7,0,0,10,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36671 : Forces 14 118 11 [1,4,9,0,7,0,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69536⟩, True.intro⟩, step69537⟩, step69538⟩, True.intro⟩, step69539⟩, True.intro⟩, step69540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36672 : Forces 14 118 11 [1,4,9,0,7,0,0,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step36673 : Forces 14 118 11 [1,4,9,0,7,0,0,0,0,3,10,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step19418 : Forces 14 118 10 [1,4,9,0,7,0,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36668⟩, True.intro⟩, step36669⟩, step36670⟩, step36671⟩, step36672⟩, True.intro⟩, step36673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19419 : Forces 14 118 10 [1,4,0,9,7,0,0,0,0,3,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0xd9ab51b5d54c8314398834518828c2),(257,p 0xd9ab51955144831439882c518828c2),(128,p 0x5cb5a889e318c)] ?_
  decide +kernel

theorem step36674 : Forces 14 118 11 [1,4,0,0,7,9,0,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step69541 : Forces 14 118 12 [1,4,10,0,7,9,0,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69542 : Forces 14 118 12 [1,4,10,11,7,9,0,0,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step115881 : Forces 14 118 13 [1,4,10,0,7,9,11,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115882 : Forces 14 118 13 [1,4,10,12,7,9,11,0,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step151597 : Forces 14 118 14 [1,4,10,0,7,9,11,12,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151598 : Forces 14 118 14 [1,4,10,13,7,9,11,12,0,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step151599 : Forces 14 118 14 [1,4,10,0,7,9,11,12,13,3,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step151600 : Forces 14 118 14 [1,4,10,0,7,9,11,12,0,3,13,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step115883 : Forces 14 118 13 [1,4,10,0,7,9,11,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151599⟩, True.intro⟩, step151600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115884 : Forces 14 118 13 [1,4,10,0,7,9,11,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115885 : Forces 14 118 13 [1,4,10,0,7,9,11,0,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step69543 : Forces 14 118 12 [1,4,10,0,7,9,11,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115883⟩, step115884⟩, True.intro⟩, step115885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115886 : Forces 14 118 13 [1,4,10,0,7,9,0,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115887 : Forces 14 118 13 [1,4,10,12,7,9,0,11,0,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151601 : Forces 14 118 14 [1,4,10,0,7,9,12,11,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151602 : Forces 14 118 14 [1,4,10,13,7,9,12,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step151603 : Forces 14 118 14 [1,4,10,0,7,9,12,11,13,3,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step151604 : Forces 14 118 14 [1,4,10,0,7,9,12,11,0,3,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step115888 : Forces 14 118 13 [1,4,10,0,7,9,12,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151603⟩, True.intro⟩, step151604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115889 : Forces 14 118 13 [1,4,10,0,7,9,0,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115890 : Forces 14 118 13 [1,4,10,0,7,9,0,11,0,3,12,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step69544 : Forces 14 118 12 [1,4,10,0,7,9,0,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115887⟩, True.intro⟩, True.intro⟩, step115888⟩, True.intro⟩, step115889⟩, True.intro⟩, step115890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69545 : Forces 14 118 12 [1,4,10,0,7,9,0,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69546 : Forces 14 118 12 [1,4,10,0,7,9,0,0,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36675 : Forces 14 118 11 [1,4,10,0,7,9,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69542⟩, True.intro⟩, True.intro⟩, step69543⟩, step69544⟩, step69545⟩, True.intro⟩, step69546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36676 : Forces 14 118 11 [1,4,0,10,7,9,0,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8daea92730839439c834518828c2),(370,p 0x6cd5a8baa890730839439c82c418820c2)] ?_
  decide +kernel

theorem step69547 : Forces 14 118 12 [1,4,0,0,7,9,10,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step69548 : Forces 14 118 12 [1,4,11,0,7,9,10,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69549 : Forces 14 118 12 [1,4,0,11,7,9,10,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x1b356a36b948389418420a34518828c2),(370,p 0x1b356a2ea908388418420a2c418820c2)] ?_
  decide +kernel

theorem step115891 : Forces 14 118 13 [1,4,0,0,7,9,10,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115892 : Forces 14 118 13 [1,4,12,0,7,9,10,11,0,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step115893 : Forces 14 118 13 [1,4,0,12,7,9,10,11,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step115894 : Forces 14 118 13 [1,4,0,0,7,9,10,11,12,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step115895 : Forces 14 118 13 [1,4,0,0,7,9,10,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step69550 : Forces 14 118 12 [1,4,0,0,7,9,10,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115892⟩, step115893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115894⟩, True.intro⟩, step115895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69551 : Forces 14 118 12 [1,4,0,0,7,9,10,0,11,3,0,6,2] [] Required := by
  refine priced 10002 [(526,p 0x366ad435692e520e290610828f34518828c2),(351,p 0x366ad435692e520e250610828f34518828c2),(176,p 0xd9ab50b5a4a90838b1c318818c2)] ?_
  decide +kernel

theorem step69552 : Forces 14 118 12 [1,4,0,0,7,9,10,0,0,3,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step36677 : Forces 14 118 11 [1,4,0,0,7,9,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69548⟩, step69549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69550⟩, step69551⟩, True.intro⟩, step69552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69553 : Forces 14 118 12 [1,4,0,0,7,9,0,10,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step69554 : Forces 14 118 12 [1,4,11,0,7,9,0,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69555 : Forces 14 118 12 [1,4,0,11,7,9,0,10,0,3,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step115896 : Forces 14 118 13 [1,4,0,0,7,9,11,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115897 : Forces 14 118 13 [1,4,12,0,7,9,11,10,0,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step115898 : Forces 14 118 13 [1,4,0,12,7,9,11,10,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step115899 : Forces 14 118 13 [1,4,0,0,7,9,11,10,12,3,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step115900 : Forces 14 118 13 [1,4,0,0,7,9,11,10,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step69556 : Forces 14 118 12 [1,4,0,0,7,9,11,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115897⟩, step115898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115899⟩, True.intro⟩, step115900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69557 : Forces 14 118 12 [1,4,0,0,7,9,0,10,11,3,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41528e610728f34518828c2),(2,p 0x366ad4356916b41524e610728f34518828c2),(1,p 0x366ad4356916b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step69558 : Forces 14 118 12 [1,4,0,0,7,9,0,10,0,3,11,6,2] [] Required := by
  refine priced 80 [(4,p 0xd96941524e610728f34518828c2),(1,p 0xd96941520e610728d34518828c2),(2,p 0xb94941120e610728d2c418820c2),(4,p 0xa94941120e60e728b24318818c2)] ?_
  decide +kernel

theorem step36678 : Forces 14 118 11 [1,4,0,0,7,9,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69554⟩, step69555⟩, True.intro⟩, True.intro⟩, step69556⟩, True.intro⟩, step69557⟩, True.intro⟩, step69558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36679 : Forces 14 118 11 [1,4,0,0,7,9,0,0,10,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25d524e610728f34518828c2),(1,p 0x6cd5a86ad25d524e610728d2c518828c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step36680 : Forces 14 118 11 [1,4,0,0,7,9,0,0,0,3,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step19420 : Forces 14 118 10 [1,4,0,0,7,9,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36675⟩, step36676⟩, True.intro⟩, True.intro⟩, step36677⟩, step36678⟩, step36679⟩, True.intro⟩, step36680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36681 : Forces 14 118 11 [1,4,0,0,7,0,9,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69559 : Forces 14 118 12 [1,4,10,0,7,0,9,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step69560 : Forces 14 118 12 [1,4,10,11,7,0,9,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step115901 : Forces 14 118 13 [1,4,10,0,7,11,9,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115902 : Forces 14 118 13 [1,4,10,12,7,11,9,0,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step151605 : Forces 14 118 14 [1,4,10,0,7,11,9,12,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151606 : Forces 14 118 14 [1,4,10,13,7,11,9,12,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step185765 : Forces 14 118 18 [1,4,10,0,7,11,9,12,13,3,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185766 : Forces 14 118 18 [1,4,10,17,7,11,9,12,13,3,0,6,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step185767 : Forces 14 118 18 [1,4,10,0,7,11,9,12,13,3,17,6,2] [] Required := by
  refine collision 7 9 10 13 25 ?_
  decide +kernel

theorem step183572 : Forces 14 118 17 [1,4,10,0,7,11,9,12,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step185765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177977 : Forces 14 118 16 [1,4,10,0,7,11,9,12,13,3,0,6,2] [] Required := by
  refine advance 8 10 ?_ step183572
  decide +kernel

theorem step169032 : Forces 14 118 15 [1,4,10,0,7,11,9,12,13,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step177977
  decide +kernel

theorem step151607 : Forces 14 118 14 [1,4,10,0,7,11,9,12,13,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step169032
  decide +kernel

theorem step151608 : Forces 14 118 14 [1,4,10,0,7,11,9,12,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step115903 : Forces 14 118 13 [1,4,10,0,7,11,9,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151607⟩, True.intro⟩, step151608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115904 : Forces 14 118 13 [1,4,10,0,7,11,9,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115905 : Forces 14 118 13 [1,4,10,0,7,11,9,0,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step69561 : Forces 14 118 12 [1,4,10,0,7,11,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115903⟩, step115904⟩, True.intro⟩, step115905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115906 : Forces 14 118 13 [1,4,10,0,7,0,9,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step115907 : Forces 14 118 13 [1,4,10,12,7,0,9,11,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step151609 : Forces 14 118 14 [1,4,10,0,7,12,9,11,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151610 : Forces 14 118 14 [1,4,10,13,7,12,9,11,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step185768 : Forces 14 118 18 [1,4,10,0,7,12,9,11,13,3,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185769 : Forces 14 118 18 [1,4,10,17,7,12,9,11,13,3,0,6,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step185770 : Forces 14 118 18 [1,4,10,0,7,12,9,11,13,3,17,6,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step183573 : Forces 14 118 17 [1,4,10,0,7,12,9,11,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step185768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177978 : Forces 14 118 16 [1,4,10,0,7,12,9,11,13,3,0,6,2] [] Required := by
  refine advance 8 10 ?_ step183573
  decide +kernel

theorem step169033 : Forces 14 118 15 [1,4,10,0,7,12,9,11,13,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step177978
  decide +kernel

theorem step151611 : Forces 14 118 14 [1,4,10,0,7,12,9,11,13,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step169033
  decide +kernel

theorem step151612 : Forces 14 118 14 [1,4,10,0,7,12,9,11,0,3,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step115908 : Forces 14 118 13 [1,4,10,0,7,12,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151611⟩, True.intro⟩, step151612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115909 : Forces 14 118 13 [1,4,10,0,7,0,9,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115910 : Forces 14 118 13 [1,4,10,0,7,0,9,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step69562 : Forces 14 118 12 [1,4,10,0,7,0,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115907⟩, True.intro⟩, step115908⟩, True.intro⟩, True.intro⟩, step115909⟩, True.intro⟩, step115910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69563 : Forces 14 118 12 [1,4,10,0,7,0,9,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69564 : Forces 14 118 12 [1,4,10,0,7,0,9,0,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36682 : Forces 14 118 11 [1,4,10,0,7,0,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69560⟩, True.intro⟩, step69561⟩, True.intro⟩, step69562⟩, step69563⟩, True.intro⟩, step69564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36683 : Forces 14 118 11 [1,4,0,10,7,0,9,0,0,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8daa520e448314398834518828c2)] ?_
  decide +kernel

theorem step69565 : Forces 14 118 12 [1,4,0,0,7,10,9,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step115911 : Forces 14 118 13 [1,4,11,0,7,10,9,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115912 : Forces 14 118 13 [1,4,11,12,7,10,9,0,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step151613 : Forces 14 118 14 [1,4,11,0,7,10,9,12,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151614 : Forces 14 118 14 [1,4,11,13,7,10,9,12,0,3,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step151615 : Forces 14 118 14 [1,4,11,0,7,10,9,12,13,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151616 : Forces 14 118 14 [1,4,11,0,7,10,9,12,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step115913 : Forces 14 118 13 [1,4,11,0,7,10,9,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151615⟩, True.intro⟩, step151616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115914 : Forces 14 118 13 [1,4,11,0,7,10,9,0,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115915 : Forces 14 118 13 [1,4,11,0,7,10,9,0,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69566 : Forces 14 118 12 [1,4,11,0,7,10,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115913⟩, step115914⟩, True.intro⟩, step115915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69567 : Forces 14 118 12 [1,4,0,11,7,10,9,0,0,3,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x1b356a36b948389418420a34518828c2),(370,p 0x1b356a2ea908388418420a2c418820c2)] ?_
  decide +kernel

theorem step115916 : Forces 14 118 13 [1,4,0,0,7,10,9,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115917 : Forces 14 118 13 [1,4,12,0,7,10,9,11,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step115918 : Forces 14 118 13 [1,4,0,12,7,10,9,11,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step115919 : Forces 14 118 13 [1,4,0,0,7,10,9,11,12,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step115920 : Forces 14 118 13 [1,4,0,0,7,10,9,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step69568 : Forces 14 118 12 [1,4,0,0,7,10,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115917⟩, step115918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115919⟩, True.intro⟩, step115920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69569 : Forces 14 118 12 [1,4,0,0,7,10,9,0,11,3,0,6,2] [] Required := by
  refine priced 10002 [(526,p 0x366ad435692e520e290610828f34518828c2),(351,p 0x366ad435692e520e250610828f34518828c2),(176,p 0xd9ab50b5a4a90838b1c318818c2)] ?_
  decide +kernel

theorem step69570 : Forces 14 118 12 [1,4,0,0,7,10,9,0,0,3,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step36684 : Forces 14 118 11 [1,4,0,0,7,10,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69566⟩, step69567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69568⟩, step69569⟩, True.intro⟩, step69570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69571 : Forces 14 118 12 [1,4,0,0,7,0,9,10,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step115921 : Forces 14 118 13 [1,4,11,0,7,0,9,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step115922 : Forces 14 118 13 [1,4,11,12,7,0,9,10,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step115923 : Forces 14 118 13 [1,4,11,0,7,12,9,10,0,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step115924 : Forces 14 118 13 [1,4,11,0,7,0,9,10,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115925 : Forces 14 118 13 [1,4,11,0,7,0,9,10,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69572 : Forces 14 118 12 [1,4,11,0,7,0,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115922⟩, True.intro⟩, step115923⟩, True.intro⟩, True.intro⟩, step115924⟩, True.intro⟩, step115925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69573 : Forces 14 118 12 [1,4,0,11,7,0,9,10,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step115926 : Forces 14 118 13 [1,4,0,0,7,11,9,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step151617 : Forces 14 118 14 [1,4,12,0,7,11,9,10,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151618 : Forces 14 118 14 [1,4,12,13,7,11,9,10,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step151619 : Forces 14 118 14 [1,4,12,0,7,11,9,10,13,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step151620 : Forces 14 118 14 [1,4,12,0,7,11,9,10,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step115927 : Forces 14 118 13 [1,4,12,0,7,11,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151619⟩, True.intro⟩, step151620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115928 : Forces 14 118 13 [1,4,0,12,7,11,9,10,0,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step115929 : Forces 14 118 13 [1,4,0,0,7,11,9,10,12,3,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step115930 : Forces 14 118 13 [1,4,0,0,7,11,9,10,0,3,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step69574 : Forces 14 118 12 [1,4,0,0,7,11,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step115926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115927⟩, step115928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115929⟩, True.intro⟩, step115930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69575 : Forces 14 118 12 [1,4,0,0,7,0,9,10,11,3,0,6,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab40b59ca94628f34518828c2),(465,p 0x1b356a1ab48b5a0990628f34518828c2),(232,p 0x1b356a1ab48b5a0990628f2c518828c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step69576 : Forces 14 118 12 [1,4,0,0,7,0,9,10,0,3,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step36685 : Forces 14 118 11 [1,4,0,0,7,0,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69572⟩, step69573⟩, True.intro⟩, step69574⟩, True.intro⟩, True.intro⟩, step69575⟩, True.intro⟩, step69576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36686 : Forces 14 118 11 [1,4,0,0,7,0,9,0,10,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step36687 : Forces 14 118 11 [1,4,0,0,7,0,9,0,0,3,10,6,2] [] Required := by
  refine priced 9999 [(882,p 0x1b5ca41c890628f2c518828c2),(294,p 0x154c841c78c628b24318818c2),(295,p 0x1344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19421 : Forces 14 118 10 [1,4,0,0,7,0,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36682⟩, step36683⟩, True.intro⟩, step36684⟩, True.intro⟩, step36685⟩, step36686⟩, True.intro⟩, step36687⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
