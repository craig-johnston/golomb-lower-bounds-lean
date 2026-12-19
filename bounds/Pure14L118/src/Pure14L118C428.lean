import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31938 : Forces 14 118 11 [1,3,0,0,6,0,0,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step59190 : Forces 14 118 12 [1,3,10,0,6,0,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step59191 : Forces 14 118 12 [1,3,10,11,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step101559 : Forces 14 118 13 [1,3,10,0,6,11,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step101560 : Forces 14 118 13 [1,3,10,12,6,11,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step176162 : Forces 14 118 16 [1,3,10,0,6,11,12,9,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176163 : Forces 14 118 16 [1,3,10,15,6,11,12,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step176164 : Forces 14 118 16 [1,3,10,0,6,11,12,9,15,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step176165 : Forces 14 118 16 [1,3,10,0,6,11,12,9,0,8,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step165688 : Forces 14 118 15 [1,3,10,0,6,11,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176164⟩, True.intro⟩, step176165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141923 : Forces 14 118 14 [1,3,10,0,6,11,12,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165688
  decide +kernel

theorem step101561 : Forces 14 118 13 [1,3,10,0,6,11,12,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141923
  decide +kernel

theorem step176166 : Forces 14 118 16 [1,3,10,0,6,11,0,9,12,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176167 : Forces 14 118 16 [1,3,10,15,6,11,0,9,12,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step182246 : Forces 14 118 17 [1,3,10,0,6,11,15,9,12,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182247 : Forces 14 118 17 [1,3,10,16,6,11,15,9,12,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step182248 : Forces 14 118 17 [1,3,10,0,6,11,15,9,12,8,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step176168 : Forces 14 118 16 [1,3,10,0,6,11,15,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step182246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176169 : Forces 14 118 16 [1,3,10,0,6,11,0,9,12,8,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step165689 : Forces 14 118 15 [1,3,10,0,6,11,0,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step176166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176167⟩, True.intro⟩, True.intro⟩, step176168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141924 : Forces 14 118 14 [1,3,10,0,6,11,0,9,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165689
  decide +kernel

theorem step101562 : Forces 14 118 13 [1,3,10,0,6,11,0,9,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141924
  decide +kernel

theorem step101563 : Forces 14 118 13 [1,3,10,0,6,11,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59192 : Forces 14 118 12 [1,3,10,0,6,11,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101560⟩, True.intro⟩, True.intro⟩, step101561⟩, True.intro⟩, step101562⟩, True.intro⟩, step101563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101564 : Forces 14 118 13 [1,3,10,0,6,0,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step101565 : Forces 14 118 13 [1,3,10,12,6,0,11,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step176170 : Forces 14 118 16 [1,3,10,0,6,12,11,9,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176171 : Forces 14 118 16 [1,3,10,15,6,12,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step176172 : Forces 14 118 16 [1,3,10,0,6,12,11,9,15,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step176173 : Forces 14 118 16 [1,3,10,0,6,12,11,9,0,8,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165690 : Forces 14 118 15 [1,3,10,0,6,12,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176172⟩, True.intro⟩, step176173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141925 : Forces 14 118 14 [1,3,10,0,6,12,11,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165690
  decide +kernel

theorem step101566 : Forces 14 118 13 [1,3,10,0,6,12,11,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141925
  decide +kernel

theorem step101567 : Forces 14 118 13 [1,3,10,0,6,0,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101568 : Forces 14 118 13 [1,3,10,0,6,0,11,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59193 : Forces 14 118 12 [1,3,10,0,6,0,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101565⟩, True.intro⟩, step101566⟩, True.intro⟩, True.intro⟩, step101567⟩, True.intro⟩, step101568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101569 : Forces 14 118 13 [1,3,10,0,6,0,0,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101570 : Forces 14 118 13 [1,3,10,12,6,0,0,9,11,8,0,5,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step176174 : Forces 14 118 16 [1,3,10,0,6,12,0,9,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176175 : Forces 14 118 16 [1,3,10,15,6,12,0,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182249 : Forces 14 118 17 [1,3,10,0,6,12,15,9,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182250 : Forces 14 118 17 [1,3,10,16,6,12,15,9,11,8,0,5,2] [] Required := by
  refine collision 1 5 6 9 35 ?_
  decide +kernel

theorem step182251 : Forces 14 118 17 [1,3,10,0,6,12,15,9,11,8,16,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step176176 : Forces 14 118 16 [1,3,10,0,6,12,15,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step182249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176177 : Forces 14 118 16 [1,3,10,0,6,12,0,9,11,8,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165691 : Forces 14 118 15 [1,3,10,0,6,12,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176175⟩, True.intro⟩, True.intro⟩, step176176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141926 : Forces 14 118 14 [1,3,10,0,6,12,0,9,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165691
  decide +kernel

theorem step101571 : Forces 14 118 13 [1,3,10,0,6,12,0,9,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141926
  decide +kernel

theorem step176178 : Forces 14 118 16 [1,3,10,0,6,0,12,9,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176179 : Forces 14 118 16 [1,3,10,15,6,0,12,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step176180 : Forces 14 118 16 [1,3,10,0,6,15,12,9,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176181 : Forces 14 118 16 [1,3,10,0,6,0,12,9,11,8,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165692 : Forces 14 118 15 [1,3,10,0,6,0,12,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176179⟩, True.intro⟩, step176180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141927 : Forces 14 118 14 [1,3,10,0,6,0,12,9,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165692
  decide +kernel

theorem step101572 : Forces 14 118 13 [1,3,10,0,6,0,12,9,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141927
  decide +kernel

theorem step101573 : Forces 14 118 13 [1,3,10,0,6,0,0,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59194 : Forces 14 118 12 [1,3,10,0,6,0,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step101569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101570⟩, True.intro⟩, step101571⟩, step101572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59195 : Forces 14 118 12 [1,3,10,0,6,0,0,9,0,8,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f18c5162106)] ?_
  decide +kernel

theorem step31939 : Forces 14 118 11 [1,3,10,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59191⟩, True.intro⟩, step59192⟩, step59193⟩, True.intro⟩, step59194⟩, True.intro⟩, step59195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59196 : Forces 14 118 12 [1,3,0,10,6,0,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step59197 : Forces 14 118 12 [1,3,11,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step101574 : Forces 14 118 13 [1,3,0,10,6,11,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101575 : Forces 14 118 13 [1,3,12,10,6,11,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141928 : Forces 14 118 14 [1,3,0,10,6,11,12,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141929 : Forces 14 118 14 [1,3,13,10,6,11,12,9,0,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step141930 : Forces 14 118 14 [1,3,0,10,6,11,12,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141931 : Forces 14 118 14 [1,3,0,10,6,11,12,9,0,8,13,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step101576 : Forces 14 118 13 [1,3,0,10,6,11,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141930⟩, True.intro⟩, step141931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101577 : Forces 14 118 13 [1,3,0,10,6,11,0,9,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101578 : Forces 14 118 13 [1,3,0,10,6,11,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59198 : Forces 14 118 12 [1,3,0,10,6,11,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101576⟩, True.intro⟩, step101577⟩, True.intro⟩, step101578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101579 : Forces 14 118 13 [1,3,0,10,6,0,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101580 : Forces 14 118 13 [1,3,12,10,6,0,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141932 : Forces 14 118 14 [1,3,0,10,6,12,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141933 : Forces 14 118 14 [1,3,13,10,6,12,11,9,0,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step141934 : Forces 14 118 14 [1,3,0,10,6,12,11,9,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141935 : Forces 14 118 14 [1,3,0,10,6,12,11,9,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101581 : Forces 14 118 13 [1,3,0,10,6,12,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141934⟩, True.intro⟩, step141935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101582 : Forces 14 118 13 [1,3,0,10,6,0,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101583 : Forces 14 118 13 [1,3,0,10,6,0,11,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59199 : Forces 14 118 12 [1,3,0,10,6,0,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101580⟩, True.intro⟩, True.intro⟩, step101581⟩, True.intro⟩, True.intro⟩, step101582⟩, True.intro⟩, step101583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59200 : Forces 14 118 12 [1,3,0,10,6,0,0,9,11,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step59201 : Forces 14 118 12 [1,3,0,10,6,0,0,9,0,8,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31940 : Forces 14 118 11 [1,3,0,10,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59197⟩, True.intro⟩, True.intro⟩, step59198⟩, step59199⟩, True.intro⟩, step59200⟩, True.intro⟩, step59201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59202 : Forces 14 118 12 [1,3,0,0,6,10,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step101584 : Forces 14 118 13 [1,3,11,0,6,10,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step101585 : Forces 14 118 13 [1,3,11,12,6,10,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step141936 : Forces 14 118 14 [1,3,11,0,6,10,12,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141937 : Forces 14 118 14 [1,3,11,13,6,10,12,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step141938 : Forces 14 118 14 [1,3,11,0,6,10,12,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141939 : Forces 14 118 14 [1,3,11,0,6,10,12,9,0,8,13,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step101586 : Forces 14 118 13 [1,3,11,0,6,10,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141938⟩, True.intro⟩, step141939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141940 : Forces 14 118 14 [1,3,11,0,6,10,0,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141941 : Forces 14 118 14 [1,3,11,13,6,10,0,9,12,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step141942 : Forces 14 118 14 [1,3,11,0,6,10,13,9,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141943 : Forces 14 118 14 [1,3,11,0,6,10,0,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101587 : Forces 14 118 13 [1,3,11,0,6,10,0,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step141940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141941⟩, True.intro⟩, True.intro⟩, step141942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101588 : Forces 14 118 13 [1,3,11,0,6,10,0,9,0,8,12,5,2] [] Required := by
  refine priced 9999 [(588,p 0x5ca4a0890730739468a41852082902),(2353,p 0x2a4a504473982908)] ?_
  decide +kernel

theorem step59203 : Forces 14 118 12 [1,3,11,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101585⟩, True.intro⟩, True.intro⟩, step101586⟩, True.intro⟩, step101587⟩, True.intro⟩, step101588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101589 : Forces 14 118 13 [1,3,0,11,6,10,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101590 : Forces 14 118 13 [1,3,12,11,6,10,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141944 : Forces 14 118 14 [1,3,0,11,6,10,12,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141945 : Forces 14 118 14 [1,3,13,11,6,10,12,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step141946 : Forces 14 118 14 [1,3,0,11,6,10,12,9,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141947 : Forces 14 118 14 [1,3,0,11,6,10,12,9,0,8,13,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step101591 : Forces 14 118 13 [1,3,0,11,6,10,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141946⟩, True.intro⟩, step141947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101592 : Forces 14 118 13 [1,3,0,11,6,10,0,9,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101593 : Forces 14 118 13 [1,3,0,11,6,10,0,9,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step59204 : Forces 14 118 12 [1,3,0,11,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101591⟩, True.intro⟩, step101592⟩, True.intro⟩, step101593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101594 : Forces 14 118 13 [1,3,0,0,6,10,11,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step101595 : Forces 14 118 13 [1,3,12,0,6,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141948 : Forces 14 118 14 [1,3,0,12,6,10,11,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141949 : Forces 14 118 14 [1,3,13,12,6,10,11,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step141950 : Forces 14 118 14 [1,3,0,12,6,10,11,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141951 : Forces 14 118 14 [1,3,0,12,6,10,11,9,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101596 : Forces 14 118 13 [1,3,0,12,6,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141950⟩, True.intro⟩, step141951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101597 : Forces 14 118 13 [1,3,0,0,6,10,11,9,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101598 : Forces 14 118 13 [1,3,0,0,6,10,11,9,0,8,12,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step59205 : Forces 14 118 12 [1,3,0,0,6,10,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101595⟩, step101596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101597⟩, True.intro⟩, step101598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101599 : Forces 14 118 13 [1,3,0,0,6,10,0,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101600 : Forces 14 118 13 [1,3,12,0,6,10,0,9,11,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101601 : Forces 14 118 13 [1,3,0,12,6,10,0,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step101602 : Forces 14 118 13 [1,3,0,0,6,10,12,9,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step101603 : Forces 14 118 13 [1,3,0,0,6,10,0,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59206 : Forces 14 118 12 [1,3,0,0,6,10,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step101599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101600⟩, step101601⟩, True.intro⟩, True.intro⟩, step101602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59207 : Forces 14 118 12 [1,3,0,0,6,10,0,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31941 : Forces 14 118 11 [1,3,0,0,6,10,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59203⟩, step59204⟩, True.intro⟩, True.intro⟩, step59205⟩, True.intro⟩, step59206⟩, True.intro⟩, step59207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59208 : Forces 14 118 12 [1,3,0,0,6,0,10,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step101604 : Forces 14 118 13 [1,3,11,0,6,0,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step101605 : Forces 14 118 13 [1,3,11,12,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step141952 : Forces 14 118 14 [1,3,11,0,6,12,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141953 : Forces 14 118 14 [1,3,11,13,6,12,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141954 : Forces 14 118 14 [1,3,11,0,6,12,10,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step141955 : Forces 14 118 14 [1,3,11,0,6,12,10,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101606 : Forces 14 118 13 [1,3,11,0,6,12,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141954⟩, True.intro⟩, step141955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141956 : Forces 14 118 14 [1,3,11,0,6,0,10,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141957 : Forces 14 118 14 [1,3,11,13,6,0,10,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141958 : Forces 14 118 14 [1,3,11,0,6,13,10,9,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141959 : Forces 14 118 14 [1,3,11,0,6,0,10,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101607 : Forces 14 118 13 [1,3,11,0,6,0,10,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step141956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141957⟩, True.intro⟩, step141958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101608 : Forces 14 118 13 [1,3,11,0,6,0,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59209 : Forces 14 118 12 [1,3,11,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101605⟩, True.intro⟩, step101606⟩, True.intro⟩, True.intro⟩, step101607⟩, True.intro⟩, step101608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101609 : Forces 14 118 13 [1,3,0,11,6,0,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101610 : Forces 14 118 13 [1,3,12,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step141960 : Forces 14 118 14 [1,3,0,11,6,12,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141961 : Forces 14 118 14 [1,3,13,11,6,12,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step141962 : Forces 14 118 14 [1,3,0,11,6,12,10,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step141963 : Forces 14 118 14 [1,3,0,11,6,12,10,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101611 : Forces 14 118 13 [1,3,0,11,6,12,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141962⟩, True.intro⟩, step141963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101612 : Forces 14 118 13 [1,3,0,11,6,0,10,9,12,8,0,5,2] [] Required := by
  refine priced 10001 [(108,p 0xd9ab50d5a46ad0549314418834618830c2),(645,p 0xd9ab50d5a45ad04c831439882c518828c2),(322,p 0x6cd5a85ad244831439882c518828c2)] ?_
  decide +kernel

theorem step101613 : Forces 14 118 13 [1,3,0,11,6,0,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59210 : Forces 14 118 12 [1,3,0,11,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101610⟩, True.intro⟩, True.intro⟩, step101611⟩, True.intro⟩, True.intro⟩, step101612⟩, True.intro⟩, step101613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101614 : Forces 14 118 13 [1,3,0,0,6,11,10,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141964 : Forces 14 118 14 [1,3,12,0,6,11,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141965 : Forces 14 118 14 [1,3,12,13,6,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141966 : Forces 14 118 14 [1,3,12,0,6,11,10,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141967 : Forces 14 118 14 [1,3,12,0,6,11,10,9,0,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step101615 : Forces 14 118 13 [1,3,12,0,6,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141966⟩, True.intro⟩, step141967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141968 : Forces 14 118 14 [1,3,0,12,6,11,10,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141969 : Forces 14 118 14 [1,3,13,12,6,11,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141970 : Forces 14 118 14 [1,3,0,12,6,11,10,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141971 : Forces 14 118 14 [1,3,0,12,6,11,10,9,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101616 : Forces 14 118 13 [1,3,0,12,6,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141970⟩, True.intro⟩, step141971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101617 : Forces 14 118 13 [1,3,0,0,6,11,10,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101618 : Forces 14 118 13 [1,3,0,0,6,11,10,9,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59211 : Forces 14 118 12 [1,3,0,0,6,11,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101615⟩, step101616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101617⟩, True.intro⟩, step101618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59212 : Forces 14 118 12 [1,3,0,0,6,0,10,9,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59213 : Forces 14 118 12 [1,3,0,0,6,0,10,9,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step31942 : Forces 14 118 11 [1,3,0,0,6,0,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59209⟩, step59210⟩, True.intro⟩, step59211⟩, True.intro⟩, True.intro⟩, step59212⟩, True.intro⟩, step59213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59214 : Forces 14 118 12 [1,3,0,0,6,0,0,9,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step101619 : Forces 14 118 13 [1,3,11,0,6,0,0,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101620 : Forces 14 118 13 [1,3,11,12,6,0,0,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101621 : Forces 14 118 13 [1,3,11,0,6,12,0,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step141972 : Forces 14 118 14 [1,3,11,0,6,0,12,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141973 : Forces 14 118 14 [1,3,11,13,6,0,12,9,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step141974 : Forces 14 118 14 [1,3,11,0,6,13,12,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141975 : Forces 14 118 14 [1,3,11,0,6,0,12,9,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step101622 : Forces 14 118 13 [1,3,11,0,6,0,12,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141973⟩, True.intro⟩, step141974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101623 : Forces 14 118 13 [1,3,11,0,6,0,0,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59215 : Forces 14 118 12 [1,3,11,0,6,0,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step101619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101620⟩, True.intro⟩, step101621⟩, step101622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59216 : Forces 14 118 12 [1,3,0,11,6,0,0,9,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step101624 : Forces 14 118 13 [1,3,0,0,6,11,0,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step141976 : Forces 14 118 14 [1,3,12,0,6,11,0,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141977 : Forces 14 118 14 [1,3,12,13,6,11,0,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step165693 : Forces 14 118 15 [1,3,12,0,6,11,13,9,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165694 : Forces 14 118 15 [1,3,12,14,6,11,13,9,10,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step165695 : Forces 14 118 15 [1,3,12,0,6,11,13,9,10,8,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step141978 : Forces 14 118 14 [1,3,12,0,6,11,13,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step165693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141979 : Forces 14 118 14 [1,3,12,0,6,11,0,9,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step101625 : Forces 14 118 13 [1,3,12,0,6,11,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141977⟩, True.intro⟩, True.intro⟩, step141978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101626 : Forces 14 118 13 [1,3,0,12,6,11,0,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step141980 : Forces 14 118 14 [1,3,0,0,6,11,12,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141981 : Forces 14 118 14 [1,3,13,0,6,11,12,9,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141982 : Forces 14 118 14 [1,3,0,13,6,11,12,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141983 : Forces 14 118 14 [1,3,0,0,6,11,12,9,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step101627 : Forces 14 118 13 [1,3,0,0,6,11,12,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141981⟩, step141982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101628 : Forces 14 118 13 [1,3,0,0,6,11,0,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59217 : Forces 14 118 12 [1,3,0,0,6,11,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step101624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101625⟩, step101626⟩, True.intro⟩, True.intro⟩, step101627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101629 : Forces 14 118 13 [1,3,0,0,6,0,11,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141984 : Forces 14 118 14 [1,3,12,0,6,0,11,9,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141985 : Forces 14 118 14 [1,3,12,13,6,0,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141986 : Forces 14 118 14 [1,3,12,0,6,13,11,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141987 : Forces 14 118 14 [1,3,12,0,6,0,11,9,10,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101630 : Forces 14 118 13 [1,3,12,0,6,0,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141985⟩, True.intro⟩, step141986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101631 : Forces 14 118 13 [1,3,0,12,6,0,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101632 : Forces 14 118 13 [1,3,0,0,6,12,11,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step101633 : Forces 14 118 13 [1,3,0,0,6,0,11,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59218 : Forces 14 118 12 [1,3,0,0,6,0,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step101629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101630⟩, step101631⟩, True.intro⟩, step101632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59219 : Forces 14 118 12 [1,3,0,0,6,0,0,9,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31943 : Forces 14 118 11 [1,3,0,0,6,0,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step59214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59215⟩, step59216⟩, True.intro⟩, step59217⟩, step59218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31944 : Forces 14 118 11 [1,3,0,0,6,0,0,9,0,8,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b2d2826890628f2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(667,p 0x3c63182108)] ?_
  decide +kernel

theorem step17357 : Forces 14 118 10 [1,3,0,0,6,0,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31939⟩, step31940⟩, True.intro⟩, step31941⟩, step31942⟩, True.intro⟩, step31943⟩, True.intro⟩, step31944⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
