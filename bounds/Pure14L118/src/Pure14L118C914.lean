import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21564 : Forces 14 118 10 [1,7,0,0,0,0,0,4,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step40178 : Forces 14 118 11 [1,7,9,0,0,0,0,4,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step40179 : Forces 14 118 11 [1,7,9,10,0,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(219,p 0x6cd5a8d9a941555320a40c51862883142),(437,p 0x6cd5a8a94941544f18a40a51852882942),(765,p 0x1b356a2a52504d13452902946),(54,p 0x1ab59529282689a2948)] ?_
  decide +kernel

theorem step76967 : Forces 14 118 12 [1,7,9,0,10,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76968 : Forces 14 118 12 [1,7,9,11,10,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873103186),(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step124894 : Forces 14 118 13 [1,7,9,0,10,11,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124895 : Forces 14 118 13 [1,7,9,12,10,11,0,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step124896 : Forces 14 118 13 [1,7,9,0,10,11,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124897 : Forces 14 118 13 [1,7,9,0,10,11,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124898 : Forces 14 118 13 [1,7,9,0,10,11,0,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76969 : Forces 14 118 12 [1,7,9,0,10,11,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124895⟩, True.intro⟩, True.intro⟩, step124896⟩, True.intro⟩, step124897⟩, True.intro⟩, step124898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124899 : Forces 14 118 13 [1,7,9,0,10,0,11,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124900 : Forces 14 118 13 [1,7,9,12,10,0,11,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step156776 : Forces 14 118 14 [1,7,9,0,10,12,11,4,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156777 : Forces 14 118 14 [1,7,9,13,10,12,11,4,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step156778 : Forces 14 118 14 [1,7,9,0,10,12,11,4,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step156779 : Forces 14 118 14 [1,7,9,0,10,12,11,4,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124901 : Forces 14 118 13 [1,7,9,0,10,12,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step156776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156778⟩, True.intro⟩, step156779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124902 : Forces 14 118 13 [1,7,9,0,10,0,11,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124903 : Forces 14 118 13 [1,7,9,0,10,0,11,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76970 : Forces 14 118 12 [1,7,9,0,10,0,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124900⟩, True.intro⟩, step124901⟩, True.intro⟩, True.intro⟩, step124902⟩, True.intro⟩, step124903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76971 : Forces 14 118 12 [1,7,9,0,10,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step76972 : Forces 14 118 12 [1,7,9,0,10,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40180 : Forces 14 118 11 [1,7,9,0,10,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step76967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76968⟩, True.intro⟩, step76969⟩, step76970⟩, True.intro⟩, step76971⟩, True.intro⟩, step76972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76973 : Forces 14 118 12 [1,7,9,0,0,10,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76974 : Forces 14 118 12 [1,7,9,11,0,10,0,4,0,6,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124904 : Forces 14 118 13 [1,7,9,0,11,10,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124905 : Forces 14 118 13 [1,7,9,12,11,10,0,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step124906 : Forces 14 118 13 [1,7,9,0,11,10,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124907 : Forces 14 118 13 [1,7,9,0,11,10,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124908 : Forces 14 118 13 [1,7,9,0,11,10,0,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76975 : Forces 14 118 12 [1,7,9,0,11,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124905⟩, True.intro⟩, True.intro⟩, step124906⟩, True.intro⟩, step124907⟩, True.intro⟩, step124908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124909 : Forces 14 118 13 [1,7,9,0,0,10,11,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step124910 : Forces 14 118 13 [1,7,9,12,0,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step156780 : Forces 14 118 14 [1,7,9,0,12,10,11,4,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156781 : Forces 14 118 14 [1,7,9,13,12,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step156782 : Forces 14 118 14 [1,7,9,0,12,10,11,4,13,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step156783 : Forces 14 118 14 [1,7,9,0,12,10,11,4,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124911 : Forces 14 118 13 [1,7,9,0,12,10,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step156780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156782⟩, True.intro⟩, step156783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124912 : Forces 14 118 13 [1,7,9,0,0,10,11,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124913 : Forces 14 118 13 [1,7,9,0,0,10,11,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76976 : Forces 14 118 12 [1,7,9,0,0,10,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124910⟩, step124911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124912⟩, True.intro⟩, step124913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76977 : Forces 14 118 12 [1,7,9,0,0,10,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step76978 : Forces 14 118 12 [1,7,9,0,0,10,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40181 : Forces 14 118 11 [1,7,9,0,0,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step76973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76974⟩, step76975⟩, True.intro⟩, step76976⟩, True.intro⟩, step76977⟩, True.intro⟩, step76978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40182 : Forces 14 118 11 [1,7,9,0,0,0,10,4,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step40183 : Forces 14 118 11 [1,7,9,0,0,0,0,4,10,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step40184 : Forces 14 118 11 [1,7,9,0,0,0,0,4,0,6,10,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step21565 : Forces 14 118 10 [1,7,9,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step40178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40179⟩, step40180⟩, step40181⟩, step40182⟩, True.intro⟩, step40183⟩, True.intro⟩, step40184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21566 : Forces 14 118 10 [1,7,0,9,0,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step40185 : Forces 14 118 11 [1,7,0,0,9,0,0,4,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step76979 : Forces 14 118 12 [1,7,10,0,9,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76980 : Forces 14 118 12 [1,7,10,11,9,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873103186),(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step124914 : Forces 14 118 13 [1,7,10,0,9,11,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124915 : Forces 14 118 13 [1,7,10,12,9,11,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step156784 : Forces 14 118 14 [1,7,10,0,9,11,12,4,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156785 : Forces 14 118 14 [1,7,10,13,9,11,12,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156786 : Forces 14 118 14 [1,7,10,0,9,11,12,4,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step156787 : Forces 14 118 14 [1,7,10,0,9,11,12,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124916 : Forces 14 118 13 [1,7,10,0,9,11,12,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step156784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156786⟩, True.intro⟩, step156787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124917 : Forces 14 118 13 [1,7,10,0,9,11,0,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step124918 : Forces 14 118 13 [1,7,10,0,9,11,0,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76981 : Forces 14 118 12 [1,7,10,0,9,11,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124915⟩, True.intro⟩, True.intro⟩, step124916⟩, True.intro⟩, step124917⟩, True.intro⟩, step124918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124919 : Forces 14 118 13 [1,7,10,0,9,0,11,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124920 : Forces 14 118 13 [1,7,10,12,9,0,11,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step156788 : Forces 14 118 14 [1,7,10,0,9,12,11,4,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156789 : Forces 14 118 14 [1,7,10,13,9,12,11,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156790 : Forces 14 118 14 [1,7,10,0,9,12,11,4,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step156791 : Forces 14 118 14 [1,7,10,0,9,12,11,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124921 : Forces 14 118 13 [1,7,10,0,9,12,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step156788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156790⟩, True.intro⟩, step156791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124922 : Forces 14 118 13 [1,7,10,0,9,0,11,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step124923 : Forces 14 118 13 [1,7,10,0,9,0,11,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76982 : Forces 14 118 12 [1,7,10,0,9,0,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124920⟩, True.intro⟩, step124921⟩, True.intro⟩, True.intro⟩, step124922⟩, True.intro⟩, step124923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76983 : Forces 14 118 12 [1,7,10,0,9,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step76984 : Forces 14 118 12 [1,7,10,0,9,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step40186 : Forces 14 118 11 [1,7,10,0,9,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step76979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76980⟩, True.intro⟩, step76981⟩, step76982⟩, True.intro⟩, step76983⟩, True.intro⟩, step76984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40187 : Forces 14 118 11 [1,7,0,10,9,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10000 [(377,p 0x6cd5a8d9a94154c8314418834518828c2),(189,p 0x6cd5a8d9894154c8314418834518828c2),(189,p 0x6cd5a8a94941344831431882c518828c2),(188,p 0x6cd5a8a94941344831431882c418820c2),(189,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step76985 : Forces 14 118 12 [1,7,0,0,9,10,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76986 : Forces 14 118 12 [1,7,11,0,9,10,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step76987 : Forces 14 118 12 [1,7,0,11,9,10,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730839441c834618830c2),(313,p 0x366ad46cd4a0a92730839441c834518828c2),(521,p 0x1b356a2a52504c839841ca2c418820c2),(104,p 0xd9ab51529282241cc2c418820c2)] ?_
  decide +kernel

theorem step124924 : Forces 14 118 13 [1,7,0,0,9,10,11,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step124925 : Forces 14 118 13 [1,7,12,0,9,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step124926 : Forces 14 118 13 [1,7,0,12,9,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124927 : Forces 14 118 13 [1,7,0,0,9,10,11,4,12,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step124928 : Forces 14 118 13 [1,7,0,0,9,10,11,4,0,6,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76988 : Forces 14 118 12 [1,7,0,0,9,10,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124925⟩, step124926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124927⟩, True.intro⟩, step124928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76989 : Forces 14 118 12 [1,7,0,0,9,10,0,4,11,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41728e612728f34518828c2)] ?_
  decide +kernel

theorem step76990 : Forces 14 118 12 [1,7,0,0,9,10,0,4,0,6,11,3,2] [] Required := by
  refine priced 9999 [(294,p 0xd9a941524e610729134618830c2),(294,p 0xd9a941524e610729134518828c2),(1177,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step40188 : Forces 14 118 11 [1,7,0,0,9,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step76985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76986⟩, step76987⟩, True.intro⟩, True.intro⟩, step76988⟩, True.intro⟩, step76989⟩, True.intro⟩, step76990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76991 : Forces 14 118 12 [1,7,0,0,9,0,10,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124929 : Forces 14 118 13 [1,7,11,0,9,0,10,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124930 : Forces 14 118 13 [1,7,11,12,9,0,10,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step124931 : Forces 14 118 13 [1,7,11,0,9,12,10,4,0,6,0,3,2] [] Required := by
  refine priced 10001 [(323,p 0xd9ab517292814938949868a41842082102),(967,p 0x6cd5a8a94940a49c68a41842082102),(323,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step124932 : Forces 14 118 13 [1,7,11,0,9,0,10,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step124933 : Forces 14 118 13 [1,7,11,0,9,0,10,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step76992 : Forces 14 118 12 [1,7,11,0,9,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124930⟩, True.intro⟩, step124931⟩, True.intro⟩, True.intro⟩, step124932⟩, True.intro⟩, step124933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76993 : Forces 14 118 12 [1,7,0,11,9,0,10,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0x366ad46cd4a0524e4c8314418834518828c2),(416,p 0x366ad454a4a0524e44831431882c418820c2),(417,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step76994 : Forces 14 118 12 [1,7,0,0,9,11,10,4,0,6,0,3,2] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step76995 : Forces 14 118 12 [1,7,0,0,9,0,10,4,11,6,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76996 : Forces 14 118 12 [1,7,0,0,9,0,10,4,0,6,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step40189 : Forces 14 118 11 [1,7,0,0,9,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step76991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76992⟩, step76993⟩, True.intro⟩, step76994⟩, True.intro⟩, True.intro⟩, step76995⟩, True.intro⟩, step76996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40190 : Forces 14 118 11 [1,7,0,0,9,0,0,4,10,6,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40191 : Forces 14 118 11 [1,7,0,0,9,0,0,4,0,6,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21567 : Forces 14 118 10 [1,7,0,0,9,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step40185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40186⟩, step40187⟩, True.intro⟩, step40188⟩, step40189⟩, True.intro⟩, step40190⟩, True.intro⟩, step40191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40192 : Forces 14 118 11 [1,7,0,0,0,9,0,4,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step76997 : Forces 14 118 12 [1,7,10,0,0,9,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76998 : Forces 14 118 12 [1,7,10,11,0,9,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(379,p 0x366ad46cd4a0a94731120a40c51862883142),(151,p 0xd9ab51529282a41cc4462902946),(455,p 0xd9ab51529282641cc3c62902946),(303,p 0x6cd5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124934 : Forces 14 118 13 [1,7,10,0,11,9,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124935 : Forces 14 118 13 [1,7,10,12,11,9,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step156792 : Forces 14 118 14 [1,7,10,0,11,9,12,4,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156793 : Forces 14 118 14 [1,7,10,13,11,9,12,4,0,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step156794 : Forces 14 118 14 [1,7,10,0,11,9,12,4,13,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step156795 : Forces 14 118 14 [1,7,10,0,11,9,12,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124936 : Forces 14 118 13 [1,7,10,0,11,9,12,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step156792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156794⟩, True.intro⟩, step156795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124937 : Forces 14 118 13 [1,7,10,0,11,9,0,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step124938 : Forces 14 118 13 [1,7,10,0,11,9,0,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76999 : Forces 14 118 12 [1,7,10,0,11,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124935⟩, True.intro⟩, True.intro⟩, step124936⟩, True.intro⟩, step124937⟩, True.intro⟩, step124938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124939 : Forces 14 118 13 [1,7,10,0,0,9,11,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step124940 : Forces 14 118 13 [1,7,10,12,0,9,11,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c4462902946),(834,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step156796 : Forces 14 118 14 [1,7,10,0,12,9,11,4,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156797 : Forces 14 118 14 [1,7,10,13,12,9,11,4,0,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e),(1,p 0x366ad454a4a0524e)] ?_
  decide +kernel

theorem step156798 : Forces 14 118 14 [1,7,10,0,12,9,11,4,13,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step156799 : Forces 14 118 14 [1,7,10,0,12,9,11,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124941 : Forces 14 118 13 [1,7,10,0,12,9,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step156796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156798⟩, True.intro⟩, step156799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124942 : Forces 14 118 13 [1,7,10,0,0,9,11,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step124943 : Forces 14 118 13 [1,7,10,0,0,9,11,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step77000 : Forces 14 118 12 [1,7,10,0,0,9,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124940⟩, step124941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124942⟩, True.intro⟩, step124943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77001 : Forces 14 118 12 [1,7,10,0,0,9,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step77002 : Forces 14 118 12 [1,7,10,0,0,9,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step40193 : Forces 14 118 11 [1,7,10,0,0,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step76997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76998⟩, step76999⟩, True.intro⟩, step77000⟩, True.intro⟩, step77001⟩, True.intro⟩, step77002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40194 : Forces 14 118 11 [1,7,0,10,0,9,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step77003 : Forces 14 118 12 [1,7,0,0,10,9,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step77004 : Forces 14 118 12 [1,7,11,0,10,9,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step77005 : Forces 14 118 12 [1,7,0,11,10,9,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730839441c834618830c2),(313,p 0x366ad46cd4a0a92730839441c834518828c2),(521,p 0x1b356a2a52504c839841ca2c418820c2),(104,p 0xd9ab51529282241cc2c418820c2)] ?_
  decide +kernel

theorem step77006 : Forces 14 118 12 [1,7,0,0,10,9,11,4,0,6,0,3,2] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step77007 : Forces 14 118 12 [1,7,0,0,10,9,0,4,11,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41728e612728f34518828c2)] ?_
  decide +kernel

theorem step77008 : Forces 14 118 12 [1,7,0,0,10,9,0,4,0,6,11,3,2] [] Required := by
  refine priced 9999 [(294,p 0xd9a941524e610729134618830c2),(294,p 0xd9a941524e610729134518828c2),(1177,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step40195 : Forces 14 118 11 [1,7,0,0,10,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77004⟩, step77005⟩, True.intro⟩, True.intro⟩, step77006⟩, True.intro⟩, step77007⟩, True.intro⟩, step77008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40196 : Forces 14 118 11 [1,7,0,0,0,9,10,4,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step40197 : Forces 14 118 11 [1,7,0,0,0,9,0,4,10,6,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40198 : Forces 14 118 11 [1,7,0,0,0,9,0,4,0,6,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21568 : Forces 14 118 10 [1,7,0,0,0,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step40192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40193⟩, step40194⟩, step40195⟩, True.intro⟩, step40196⟩, True.intro⟩, step40197⟩, True.intro⟩, step40198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21569 : Forces 14 118 10 [1,7,0,0,0,0,9,4,0,6,0,3,2] [] Required := by
  refine priced 4999 [(104,p 0xd9ab51b352814939344f2c518828c2),(521,p 0xd9ab515292814939144d2c418820c2),(104,p 0xd9ab515292812939134b24318818c2)] ?_
  decide +kernel

theorem step21570 : Forces 14 118 10 [1,7,0,0,0,0,0,4,9,6,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step21571 : Forces 14 118 10 [1,7,0,0,0,0,0,4,0,6,9,3,2] [] Required := by
  refine priced 10000 [(357,p 0x366a5055144d2c418820c2),(1429,p 0x264a5044f34b1c318818c2),(1428,p 0x4c94a089a59218c6),(1786,p 0x1a59218c6)] ?_
  decide +kernel

theorem step11570 : Forces 14 118 9 [1,7,0,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21565⟩, step21566⟩, step21567⟩, step21568⟩, step21569⟩, True.intro⟩, step21570⟩, True.intro⟩, step21571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4884 : Forces 14 118 8 [1,7,0,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11570
  decide +kernel

end Pure14L118
