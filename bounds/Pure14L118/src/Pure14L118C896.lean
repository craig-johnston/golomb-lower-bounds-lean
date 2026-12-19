import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39840 : Forces 14 118 11 [1,6,9,0,0,0,0,4,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step39841 : Forces 14 118 11 [1,6,9,10,0,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946),(833,p 0x94a4318c)] ?_
  decide +kernel

theorem step76323 : Forces 14 118 12 [1,6,9,0,10,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76324 : Forces 14 118 12 [1,6,9,11,10,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step124118 : Forces 14 118 13 [1,6,9,0,10,11,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124119 : Forces 14 118 13 [1,6,9,12,10,11,0,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step124120 : Forces 14 118 13 [1,6,9,0,10,11,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124121 : Forces 14 118 13 [1,6,9,0,10,11,0,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124122 : Forces 14 118 13 [1,6,9,0,10,11,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76325 : Forces 14 118 12 [1,6,9,0,10,11,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124119⟩, True.intro⟩, True.intro⟩, step124120⟩, True.intro⟩, step124121⟩, True.intro⟩, step124122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76326 : Forces 14 118 12 [1,6,9,0,10,0,11,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76327 : Forces 14 118 12 [1,6,9,0,10,0,0,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76328 : Forces 14 118 12 [1,6,9,0,10,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39842 : Forces 14 118 11 [1,6,9,0,10,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76324⟩, True.intro⟩, step76325⟩, step76326⟩, True.intro⟩, step76327⟩, True.intro⟩, step76328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76329 : Forces 14 118 12 [1,6,9,0,0,10,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step124123 : Forces 14 118 13 [1,6,9,11,0,10,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step124124 : Forces 14 118 13 [1,6,9,11,12,10,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a94730939441c8),(238,p 0x1b356a2a525054939841ca),(953,p 0xd9ab51529282641cc)] ?_
  decide +kernel

theorem step124125 : Forces 14 118 13 [1,6,9,11,0,10,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124126 : Forces 14 118 13 [1,6,9,11,0,10,0,4,12,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step124127 : Forces 14 118 13 [1,6,9,11,0,10,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76330 : Forces 14 118 12 [1,6,9,11,0,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124124⟩, True.intro⟩, step124125⟩, True.intro⟩, step124126⟩, True.intro⟩, step124127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124128 : Forces 14 118 13 [1,6,9,0,11,10,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124129 : Forces 14 118 13 [1,6,9,12,11,10,0,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step124130 : Forces 14 118 13 [1,6,9,0,11,10,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124131 : Forces 14 118 13 [1,6,9,0,11,10,0,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124132 : Forces 14 118 13 [1,6,9,0,11,10,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76331 : Forces 14 118 12 [1,6,9,0,11,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124129⟩, True.intro⟩, True.intro⟩, step124130⟩, True.intro⟩, step124131⟩, True.intro⟩, step124132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76332 : Forces 14 118 12 [1,6,9,0,0,10,11,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76333 : Forces 14 118 12 [1,6,9,0,0,10,0,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76334 : Forces 14 118 12 [1,6,9,0,0,10,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39843 : Forces 14 118 11 [1,6,9,0,0,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76330⟩, step76331⟩, True.intro⟩, step76332⟩, True.intro⟩, step76333⟩, True.intro⟩, step76334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76335 : Forces 14 118 12 [1,6,9,0,0,0,10,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step76336 : Forces 14 118 12 [1,6,9,11,0,0,10,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step124133 : Forces 14 118 13 [1,6,9,0,11,0,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124134 : Forces 14 118 13 [1,6,9,12,11,0,10,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step156400 : Forces 14 118 14 [1,6,9,0,11,12,10,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156401 : Forces 14 118 14 [1,6,9,13,11,12,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step186731 : Forces 14 118 19 [1,6,9,0,11,12,10,4,13,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186732 : Forces 14 118 19 [1,6,9,18,11,12,10,4,13,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step186733 : Forces 14 118 19 [1,6,9,0,11,12,10,4,13,8,18,3,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step186183 : Forces 14 118 18 [1,6,9,0,11,12,10,4,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step186731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184318 : Forces 14 118 17 [1,6,9,0,11,12,10,4,13,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186183
  decide +kernel

theorem step179791 : Forces 14 118 16 [1,6,9,0,11,12,10,4,13,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184318
  decide +kernel

theorem step171694 : Forces 14 118 15 [1,6,9,0,11,12,10,4,13,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179791
  decide +kernel

theorem step156402 : Forces 14 118 14 [1,6,9,0,11,12,10,4,13,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step171694
  decide +kernel

theorem step156403 : Forces 14 118 14 [1,6,9,0,11,12,10,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step124135 : Forces 14 118 13 [1,6,9,0,11,12,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156402⟩, True.intro⟩, step156403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124136 : Forces 14 118 13 [1,6,9,0,11,0,10,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124137 : Forces 14 118 13 [1,6,9,0,11,0,10,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76337 : Forces 14 118 12 [1,6,9,0,11,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124134⟩, True.intro⟩, step124135⟩, True.intro⟩, True.intro⟩, step124136⟩, True.intro⟩, step124137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124138 : Forces 14 118 13 [1,6,9,0,0,11,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step124139 : Forces 14 118 13 [1,6,9,12,0,11,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step156404 : Forces 14 118 14 [1,6,9,0,12,11,10,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156405 : Forces 14 118 14 [1,6,9,13,12,11,10,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step156406 : Forces 14 118 14 [1,6,9,0,12,11,10,4,13,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step156407 : Forces 14 118 14 [1,6,9,0,12,11,10,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step124140 : Forces 14 118 13 [1,6,9,0,12,11,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156406⟩, True.intro⟩, step156407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124141 : Forces 14 118 13 [1,6,9,0,0,11,10,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124142 : Forces 14 118 13 [1,6,9,0,0,11,10,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76338 : Forces 14 118 12 [1,6,9,0,0,11,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124139⟩, step124140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124141⟩, True.intro⟩, step124142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76339 : Forces 14 118 12 [1,6,9,0,0,0,10,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76340 : Forces 14 118 12 [1,6,9,0,0,0,10,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39844 : Forces 14 118 11 [1,6,9,0,0,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76336⟩, step76337⟩, step76338⟩, True.intro⟩, True.intro⟩, step76339⟩, True.intro⟩, step76340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39845 : Forces 14 118 11 [1,6,9,0,0,0,0,4,10,8,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a86ad235682a9a268c41852082902),(769,p 0x2d6b226962108),(1539,p 0x1e6962108)] ?_
  decide +kernel

theorem step39846 : Forces 14 118 11 [1,6,9,0,0,0,0,4,0,8,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21343 : Forces 14 118 10 [1,6,9,0,0,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39841⟩, step39842⟩, step39843⟩, step39844⟩, True.intro⟩, step39845⟩, True.intro⟩, step39846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39847 : Forces 14 118 11 [1,6,0,9,0,0,0,4,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step39848 : Forces 14 118 11 [1,6,10,9,0,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 10003 [(219,p 0x6cd5a8d9a941555320a40c51862883142),(437,p 0x6cd5a8a94941544f18a40a51852882942),(765,p 0x1b356a2a52504d13452902946),(54,p 0x1ab59529282689a2948)] ?_
  decide +kernel

theorem step76341 : Forces 14 118 12 [1,6,0,9,10,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step76342 : Forces 14 118 12 [1,6,11,9,10,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step124143 : Forces 14 118 13 [1,6,0,9,10,11,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124144 : Forces 14 118 13 [1,6,12,9,10,11,0,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step156408 : Forces 14 118 14 [1,6,0,9,10,11,12,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156409 : Forces 14 118 14 [1,6,13,9,10,11,12,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step156410 : Forces 14 118 14 [1,6,0,9,10,11,12,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156411 : Forces 14 118 14 [1,6,0,9,10,11,12,4,0,8,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step124145 : Forces 14 118 13 [1,6,0,9,10,11,12,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156410⟩, True.intro⟩, step156411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124146 : Forces 14 118 13 [1,6,0,9,10,11,0,4,12,8,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step124147 : Forces 14 118 13 [1,6,0,9,10,11,0,4,0,8,12,3,2] [] Required := by
  refine priced 5000 [(263,p 0x6cd4a0a92730839441c834518828c2),(395,p 0x2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step76343 : Forces 14 118 12 [1,6,0,9,10,11,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124145⟩, True.intro⟩, step124146⟩, True.intro⟩, step124147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124148 : Forces 14 118 13 [1,6,0,9,10,0,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124149 : Forces 14 118 13 [1,6,12,9,10,0,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step156412 : Forces 14 118 14 [1,6,0,9,10,12,11,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156413 : Forces 14 118 14 [1,6,13,9,10,12,11,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step156414 : Forces 14 118 14 [1,6,0,9,10,12,11,4,13,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step171695 : Forces 14 118 15 [1,6,0,9,10,12,11,4,0,8,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step171696 : Forces 14 118 15 [1,6,14,9,10,12,11,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step171697 : Forces 14 118 15 [1,6,0,9,10,12,11,4,14,8,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156415 : Forces 14 118 14 [1,6,0,9,10,12,11,4,0,8,13,3,2] [] Required := by
  refine splitGap ?_ step171695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124150 : Forces 14 118 13 [1,6,0,9,10,12,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156414⟩, True.intro⟩, step156415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124151 : Forces 14 118 13 [1,6,0,9,10,0,11,4,12,8,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step124152 : Forces 14 118 13 [1,6,0,9,10,0,11,4,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76344 : Forces 14 118 12 [1,6,0,9,10,0,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124149⟩, True.intro⟩, True.intro⟩, step124150⟩, True.intro⟩, True.intro⟩, step124151⟩, True.intro⟩, step124152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76345 : Forces 14 118 12 [1,6,0,9,10,0,0,4,11,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step76346 : Forces 14 118 12 [1,6,0,9,10,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step39849 : Forces 14 118 11 [1,6,0,9,10,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76342⟩, True.intro⟩, True.intro⟩, step76343⟩, step76344⟩, True.intro⟩, step76345⟩, True.intro⟩, step76346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76347 : Forces 14 118 12 [1,6,0,9,0,10,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76348 : Forces 14 118 12 [1,6,11,9,0,10,0,4,0,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124153 : Forces 14 118 13 [1,6,0,9,11,10,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124154 : Forces 14 118 13 [1,6,12,9,11,10,0,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step156416 : Forces 14 118 14 [1,6,0,9,11,10,12,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156417 : Forces 14 118 14 [1,6,13,9,11,10,12,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step156418 : Forces 14 118 14 [1,6,0,9,11,10,12,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156419 : Forces 14 118 14 [1,6,0,9,11,10,12,4,0,8,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step124155 : Forces 14 118 13 [1,6,0,9,11,10,12,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156418⟩, True.intro⟩, step156419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124156 : Forces 14 118 13 [1,6,0,9,11,10,0,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step124157 : Forces 14 118 13 [1,6,0,9,11,10,0,4,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step76349 : Forces 14 118 12 [1,6,0,9,11,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124155⟩, True.intro⟩, step124156⟩, True.intro⟩, step124157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124158 : Forces 14 118 13 [1,6,0,9,0,10,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step124159 : Forces 14 118 13 [1,6,12,9,0,10,11,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step124160 : Forces 14 118 13 [1,6,0,9,12,10,11,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124161 : Forces 14 118 13 [1,6,0,9,0,10,11,4,12,8,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step124162 : Forces 14 118 13 [1,6,0,9,0,10,11,4,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76350 : Forces 14 118 12 [1,6,0,9,0,10,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124159⟩, True.intro⟩, step124160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124161⟩, True.intro⟩, step124162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76351 : Forces 14 118 12 [1,6,0,9,0,10,0,4,11,8,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76352 : Forces 14 118 12 [1,6,0,9,0,10,0,4,0,8,11,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9a941524e622414834518828c2),(454,p 0xa94941320e61e314824418820c2),(455,p 0xa94941120e61a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step39850 : Forces 14 118 11 [1,6,0,9,0,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76348⟩, True.intro⟩, step76349⟩, True.intro⟩, step76350⟩, True.intro⟩, step76351⟩, True.intro⟩, step76352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76353 : Forces 14 118 12 [1,6,0,9,0,0,10,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step76354 : Forces 14 118 12 [1,6,11,9,0,0,10,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step124163 : Forces 14 118 13 [1,6,0,9,11,0,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124164 : Forces 14 118 13 [1,6,12,9,11,0,10,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step156420 : Forces 14 118 14 [1,6,0,9,11,12,10,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156421 : Forces 14 118 14 [1,6,13,9,11,12,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step156422 : Forces 14 118 14 [1,6,0,9,11,12,10,4,13,8,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156423 : Forces 14 118 14 [1,6,0,9,11,12,10,4,0,8,13,3,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step124165 : Forces 14 118 13 [1,6,0,9,11,12,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156422⟩, True.intro⟩, step156423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124166 : Forces 14 118 13 [1,6,0,9,11,0,10,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step124167 : Forces 14 118 13 [1,6,0,9,11,0,10,4,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step76355 : Forces 14 118 12 [1,6,0,9,11,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124164⟩, True.intro⟩, True.intro⟩, step124165⟩, True.intro⟩, True.intro⟩, step124166⟩, True.intro⟩, step124167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124168 : Forces 14 118 13 [1,6,0,9,0,11,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step124169 : Forces 14 118 13 [1,6,12,9,0,11,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step124170 : Forces 14 118 13 [1,6,0,9,12,11,10,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124171 : Forces 14 118 13 [1,6,0,9,0,11,10,4,12,8,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step124172 : Forces 14 118 13 [1,6,0,9,0,11,10,4,0,8,12,3,2] [] Required := by
  refine collision 5 8 9 13 25 ?_
  decide +kernel

theorem step76356 : Forces 14 118 12 [1,6,0,9,0,11,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124169⟩, True.intro⟩, step124170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124171⟩, True.intro⟩, step124172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76357 : Forces 14 118 12 [1,6,0,9,0,0,10,4,11,8,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76358 : Forces 14 118 12 [1,6,0,9,0,0,10,4,0,8,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39851 : Forces 14 118 11 [1,6,0,9,0,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76354⟩, True.intro⟩, step76355⟩, step76356⟩, True.intro⟩, True.intro⟩, step76357⟩, True.intro⟩, step76358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39852 : Forces 14 118 11 [1,6,0,9,0,0,0,4,10,8,0,3,2] [] Required := by
  refine priced 196 [(5,p 0x6cd5a86ad235682aaa6414834618830c2),(3,p 0x6cd5a86ad235682aaa6414834518828c2),(4,p 0x6cd5a86ad235682a9a2314834518828c2),(6,p 0x1b356a2a89a31482c418820c2),(4,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step39853 : Forces 14 118 11 [1,6,0,9,0,0,0,4,0,8,10,3,2] [] Required := by
  refine priced 10000 [(196,p 0x1b35282e9a241482c518828c2),(980,p 0x1529282689e314824418820c2),(589,p 0x1529282279a294824318818c2),(392,p 0x1a294a)] ?_
  decide +kernel

theorem step21344 : Forces 14 118 10 [1,6,0,9,0,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39848⟩, True.intro⟩, step39849⟩, step39850⟩, step39851⟩, True.intro⟩, step39852⟩, True.intro⟩, step39853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39854 : Forces 14 118 11 [1,6,0,0,9,0,0,4,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step76359 : Forces 14 118 12 [1,6,10,0,9,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76360 : Forces 14 118 12 [1,6,10,11,9,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step124173 : Forces 14 118 13 [1,6,10,0,9,11,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124174 : Forces 14 118 13 [1,6,10,12,9,11,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124175 : Forces 14 118 13 [1,6,10,0,9,11,12,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124176 : Forces 14 118 13 [1,6,10,0,9,11,0,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step124177 : Forces 14 118 13 [1,6,10,0,9,11,0,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76361 : Forces 14 118 12 [1,6,10,0,9,11,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124174⟩, True.intro⟩, True.intro⟩, step124175⟩, True.intro⟩, step124176⟩, True.intro⟩, step124177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124178 : Forces 14 118 13 [1,6,10,0,9,0,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124179 : Forces 14 118 13 [1,6,10,12,9,0,11,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step156424 : Forces 14 118 14 [1,6,10,0,9,12,11,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156425 : Forces 14 118 14 [1,6,10,13,9,12,11,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156426 : Forces 14 118 14 [1,6,10,0,9,12,11,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156427 : Forces 14 118 14 [1,6,10,0,9,12,11,4,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124180 : Forces 14 118 13 [1,6,10,0,9,12,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156426⟩, True.intro⟩, step156427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124181 : Forces 14 118 13 [1,6,10,0,9,0,11,4,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124182 : Forces 14 118 13 [1,6,10,0,9,0,11,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76362 : Forces 14 118 12 [1,6,10,0,9,0,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124179⟩, True.intro⟩, step124180⟩, True.intro⟩, True.intro⟩, step124181⟩, True.intro⟩, step124182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124183 : Forces 14 118 13 [1,6,10,0,9,0,0,4,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step124184 : Forces 14 118 13 [1,6,10,12,9,0,0,4,11,8,0,3,2] [] Required := by
  refine priced 9998 [(317,p 0x1b356a1ab48d5a0aaa498a20c40c61863083182),(159,p 0x6cd5a86ad231682a99062863103186),(635,p 0x1b356a16b4954473143188)] ?_
  decide +kernel

theorem step124185 : Forces 14 118 13 [1,6,10,0,9,12,0,4,11,8,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step124186 : Forces 14 118 13 [1,6,10,0,9,0,12,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124187 : Forces 14 118 13 [1,6,10,0,9,0,0,4,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76363 : Forces 14 118 12 [1,6,10,0,9,0,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step124183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124184⟩, True.intro⟩, step124185⟩, step124186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76364 : Forces 14 118 12 [1,6,10,0,9,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39855 : Forces 14 118 11 [1,6,10,0,9,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76360⟩, True.intro⟩, step76361⟩, step76362⟩, True.intro⟩, step76363⟩, True.intro⟩, step76364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76365 : Forces 14 118 12 [1,6,0,10,9,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step76366 : Forces 14 118 12 [1,6,11,10,9,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step124188 : Forces 14 118 13 [1,6,0,10,9,11,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124189 : Forces 14 118 13 [1,6,12,10,9,11,0,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step156428 : Forces 14 118 14 [1,6,0,10,9,11,12,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156429 : Forces 14 118 14 [1,6,13,10,9,11,12,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156430 : Forces 14 118 14 [1,6,0,10,9,11,12,4,13,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a46ad034618830c2),(2,p 0xd9ab50d5a462d034518828c2),(2,p 0x6ad624318818c2)] ?_
  decide +kernel

theorem step156431 : Forces 14 118 14 [1,6,0,10,9,11,12,4,0,8,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step124190 : Forces 14 118 13 [1,6,0,10,9,11,12,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156430⟩, True.intro⟩, step156431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124191 : Forces 14 118 13 [1,6,0,10,9,11,0,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step124192 : Forces 14 118 13 [1,6,0,10,9,11,0,4,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step76367 : Forces 14 118 12 [1,6,0,10,9,11,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124190⟩, True.intro⟩, step124191⟩, True.intro⟩, step124192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124193 : Forces 14 118 13 [1,6,0,10,9,0,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124194 : Forces 14 118 13 [1,6,12,10,9,0,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step156432 : Forces 14 118 14 [1,6,0,10,9,12,11,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156433 : Forces 14 118 14 [1,6,13,10,9,12,11,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step156434 : Forces 14 118 14 [1,6,0,10,9,12,11,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156435 : Forces 14 118 14 [1,6,0,10,9,12,11,4,0,8,13,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step124195 : Forces 14 118 13 [1,6,0,10,9,12,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156434⟩, True.intro⟩, step156435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124196 : Forces 14 118 13 [1,6,0,10,9,0,11,4,12,8,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step124197 : Forces 14 118 13 [1,6,0,10,9,0,11,4,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76368 : Forces 14 118 12 [1,6,0,10,9,0,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124194⟩, True.intro⟩, True.intro⟩, step124195⟩, True.intro⟩, True.intro⟩, step124196⟩, True.intro⟩, step124197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76369 : Forces 14 118 12 [1,6,0,10,9,0,0,4,11,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step76370 : Forces 14 118 12 [1,6,0,10,9,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step39856 : Forces 14 118 11 [1,6,0,10,9,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76366⟩, True.intro⟩, True.intro⟩, step76367⟩, step76368⟩, True.intro⟩, step76369⟩, True.intro⟩, step76370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76371 : Forces 14 118 12 [1,6,0,0,9,10,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124198 : Forces 14 118 13 [1,6,11,0,9,10,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step156436 : Forces 14 118 14 [1,6,11,12,9,10,0,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step156437 : Forces 14 118 14 [1,6,11,12,9,10,13,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step156438 : Forces 14 118 14 [1,6,11,12,9,10,0,4,13,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step156439 : Forces 14 118 14 [1,6,11,12,9,10,0,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124199 : Forces 14 118 13 [1,6,11,12,9,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156437⟩, True.intro⟩, step156438⟩, True.intro⟩, step156439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156440 : Forces 14 118 14 [1,6,11,0,9,10,12,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156441 : Forces 14 118 14 [1,6,11,13,9,10,12,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step156442 : Forces 14 118 14 [1,6,11,0,9,10,12,4,13,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step156443 : Forces 14 118 14 [1,6,11,0,9,10,12,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124200 : Forces 14 118 13 [1,6,11,0,9,10,12,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156442⟩, True.intro⟩, step156443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124201 : Forces 14 118 13 [1,6,11,0,9,10,0,4,12,8,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step124202 : Forces 14 118 13 [1,6,11,0,9,10,0,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76372 : Forces 14 118 12 [1,6,11,0,9,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124199⟩, True.intro⟩, True.intro⟩, step124200⟩, True.intro⟩, step124201⟩, True.intro⟩, step124202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124203 : Forces 14 118 13 [1,6,0,11,9,10,0,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124204 : Forces 14 118 13 [1,6,12,11,9,10,0,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156444 : Forces 14 118 14 [1,6,0,11,9,10,12,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156445 : Forces 14 118 14 [1,6,13,11,9,10,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step156446 : Forces 14 118 14 [1,6,0,11,9,10,12,4,13,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a46ad034618830c2),(2,p 0xd9ab50d5a462d034518828c2),(2,p 0x6ad624318818c2)] ?_
  decide +kernel

theorem step156447 : Forces 14 118 14 [1,6,0,11,9,10,12,4,0,8,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step124205 : Forces 14 118 13 [1,6,0,11,9,10,12,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156446⟩, True.intro⟩, step156447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124206 : Forces 14 118 13 [1,6,0,11,9,10,0,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step124207 : Forces 14 118 13 [1,6,0,11,9,10,0,4,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step76373 : Forces 14 118 12 [1,6,0,11,9,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124205⟩, True.intro⟩, step124206⟩, True.intro⟩, step124207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124208 : Forces 14 118 13 [1,6,0,0,9,10,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step124209 : Forces 14 118 13 [1,6,12,0,9,10,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step124210 : Forces 14 118 13 [1,6,0,12,9,10,11,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124211 : Forces 14 118 13 [1,6,0,0,9,10,11,4,12,8,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step124212 : Forces 14 118 13 [1,6,0,0,9,10,11,4,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76374 : Forces 14 118 12 [1,6,0,0,9,10,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124209⟩, step124210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124211⟩, True.intro⟩, step124212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76375 : Forces 14 118 12 [1,6,0,0,9,10,0,4,11,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step76376 : Forces 14 118 12 [1,6,0,0,9,10,0,4,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step39857 : Forces 14 118 11 [1,6,0,0,9,10,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76372⟩, step76373⟩, True.intro⟩, True.intro⟩, step76374⟩, True.intro⟩, step76375⟩, True.intro⟩, step76376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76377 : Forces 14 118 12 [1,6,0,0,9,0,10,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124213 : Forces 14 118 13 [1,6,11,0,9,0,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124214 : Forces 14 118 13 [1,6,11,12,9,0,10,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step156448 : Forces 14 118 14 [1,6,11,0,9,12,10,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156449 : Forces 14 118 14 [1,6,11,13,9,12,10,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step156450 : Forces 14 118 14 [1,6,11,0,9,12,10,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156451 : Forces 14 118 14 [1,6,11,0,9,12,10,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124215 : Forces 14 118 13 [1,6,11,0,9,12,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156450⟩, True.intro⟩, step156451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156452 : Forces 14 118 14 [1,6,11,0,9,0,10,4,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step156453 : Forces 14 118 14 [1,6,11,13,9,0,10,4,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step156454 : Forces 14 118 14 [1,6,11,0,9,13,10,4,12,8,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a088c41852082902)] ?_
  decide +kernel

theorem step156455 : Forces 14 118 14 [1,6,11,0,9,0,10,4,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124216 : Forces 14 118 13 [1,6,11,0,9,0,10,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step156452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156453⟩, True.intro⟩, step156454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124217 : Forces 14 118 13 [1,6,11,0,9,0,10,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76378 : Forces 14 118 12 [1,6,11,0,9,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124214⟩, True.intro⟩, step124215⟩, True.intro⟩, True.intro⟩, step124216⟩, True.intro⟩, step124217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124218 : Forces 14 118 13 [1,6,0,11,9,0,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124219 : Forces 14 118 13 [1,6,12,11,9,0,10,4,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step156456 : Forces 14 118 14 [1,6,0,11,9,12,10,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step156457 : Forces 14 118 14 [1,6,13,11,9,12,10,4,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step156458 : Forces 14 118 14 [1,6,0,11,9,12,10,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156459 : Forces 14 118 14 [1,6,0,11,9,12,10,4,0,8,13,3,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step124220 : Forces 14 118 13 [1,6,0,11,9,12,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156458⟩, True.intro⟩, step156459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124221 : Forces 14 118 13 [1,6,0,11,9,0,10,4,12,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step124222 : Forces 14 118 13 [1,6,0,11,9,0,10,4,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step76379 : Forces 14 118 12 [1,6,0,11,9,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124219⟩, True.intro⟩, True.intro⟩, step124220⟩, True.intro⟩, True.intro⟩, step124221⟩, True.intro⟩, step124222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124223 : Forces 14 118 13 [1,6,0,0,9,11,10,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step156460 : Forces 14 118 14 [1,6,12,0,9,11,10,4,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156461 : Forces 14 118 14 [1,6,12,13,9,11,10,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step156462 : Forces 14 118 14 [1,6,12,0,9,11,10,4,13,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step156463 : Forces 14 118 14 [1,6,12,0,9,11,10,4,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step124224 : Forces 14 118 13 [1,6,12,0,9,11,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step156460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156462⟩, True.intro⟩, step156463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124225 : Forces 14 118 13 [1,6,0,12,9,11,10,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step124226 : Forces 14 118 13 [1,6,0,0,9,11,10,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step124227 : Forces 14 118 13 [1,6,0,0,9,11,10,4,0,8,12,3,2] [] Required := by
  refine collision 5 8 9 13 25 ?_
  decide +kernel

theorem step76380 : Forces 14 118 12 [1,6,0,0,9,11,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124224⟩, step124225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124226⟩, True.intro⟩, step124227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76381 : Forces 14 118 12 [1,6,0,0,9,0,10,4,11,8,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76382 : Forces 14 118 12 [1,6,0,0,9,0,10,4,0,8,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39858 : Forces 14 118 11 [1,6,0,0,9,0,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76378⟩, step76379⟩, True.intro⟩, step76380⟩, True.intro⟩, True.intro⟩, step76381⟩, True.intro⟩, step76382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39859 : Forces 14 118 11 [1,6,0,0,9,0,0,4,10,8,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step39860 : Forces 14 118 11 [1,6,0,0,9,0,0,4,0,8,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21345 : Forces 14 118 10 [1,6,0,0,9,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39855⟩, step39856⟩, True.intro⟩, step39857⟩, step39858⟩, True.intro⟩, step39859⟩, True.intro⟩, step39860⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
