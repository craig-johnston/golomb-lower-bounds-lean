import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29518 : Forces 14 118 11 [1,3,0,0,7,0,0,5,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step54430 : Forces 14 118 12 [1,3,10,0,7,0,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step54431 : Forces 14 118 12 [1,3,10,11,7,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step94355 : Forces 14 118 13 [1,3,10,0,7,11,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94356 : Forces 14 118 13 [1,3,10,12,7,11,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step174653 : Forces 14 118 16 [1,3,10,0,7,11,12,5,0,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174654 : Forces 14 118 16 [1,3,10,15,7,11,12,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step181332 : Forces 14 118 17 [1,3,10,0,7,11,12,5,15,9,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181333 : Forces 14 118 17 [1,3,10,16,7,11,12,5,15,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step181334 : Forces 14 118 17 [1,3,10,0,7,11,12,5,15,9,16,6,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step174655 : Forces 14 118 16 [1,3,10,0,7,11,12,5,15,9,0,6,2] [] Required := by
  refine splitGap ?_ step181332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174656 : Forces 14 118 16 [1,3,10,0,7,11,12,5,0,9,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step163107 : Forces 14 118 15 [1,3,10,0,7,11,12,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step174653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174655⟩, True.intro⟩, step174656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136843 : Forces 14 118 14 [1,3,10,0,7,11,12,5,0,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163107
  decide +kernel

theorem step94357 : Forces 14 118 13 [1,3,10,0,7,11,12,5,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136843
  decide +kernel

theorem step174657 : Forces 14 118 16 [1,3,10,0,7,11,0,5,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174658 : Forces 14 118 16 [1,3,10,15,7,11,0,5,12,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step174659 : Forces 14 118 16 [1,3,10,0,7,11,15,5,12,9,0,6,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step174660 : Forces 14 118 16 [1,3,10,0,7,11,0,5,12,9,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step163108 : Forces 14 118 15 [1,3,10,0,7,11,0,5,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step174657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174658⟩, True.intro⟩, True.intro⟩, step174659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136844 : Forces 14 118 14 [1,3,10,0,7,11,0,5,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163108
  decide +kernel

theorem step94358 : Forces 14 118 13 [1,3,10,0,7,11,0,5,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136844
  decide +kernel

theorem step94359 : Forces 14 118 13 [1,3,10,0,7,11,0,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step54432 : Forces 14 118 12 [1,3,10,0,7,11,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94356⟩, True.intro⟩, True.intro⟩, step94357⟩, True.intro⟩, step94358⟩, True.intro⟩, step94359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94360 : Forces 14 118 13 [1,3,10,0,7,0,11,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step94361 : Forces 14 118 13 [1,3,10,12,7,0,11,5,0,9,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step174661 : Forces 14 118 16 [1,3,10,0,7,12,11,5,0,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174662 : Forces 14 118 16 [1,3,10,15,7,12,11,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step185165 : Forces 14 118 18 [1,3,10,0,7,12,11,5,15,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185166 : Forces 14 118 18 [1,3,10,17,7,12,11,5,15,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step185167 : Forces 14 118 18 [1,3,10,0,7,12,11,5,15,9,17,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step181335 : Forces 14 118 17 [1,3,10,0,7,12,11,5,15,9,0,6,2] [] Required := by
  refine splitGap ?_ step185165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174663 : Forces 14 118 16 [1,3,10,0,7,12,11,5,15,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181335
  decide +kernel

theorem step174664 : Forces 14 118 16 [1,3,10,0,7,12,11,5,0,9,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step163109 : Forces 14 118 15 [1,3,10,0,7,12,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step174661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174663⟩, True.intro⟩, step174664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136845 : Forces 14 118 14 [1,3,10,0,7,12,11,5,0,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163109
  decide +kernel

theorem step94362 : Forces 14 118 13 [1,3,10,0,7,12,11,5,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136845
  decide +kernel

theorem step94363 : Forces 14 118 13 [1,3,10,0,7,0,11,5,12,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step174665 : Forces 14 118 16 [1,3,10,0,7,0,11,5,0,9,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step174666 : Forces 14 118 16 [1,3,10,15,7,0,11,5,0,9,12,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step174667 : Forces 14 118 16 [1,3,10,0,7,15,11,5,0,9,12,6,2] [] Required := by
  refine priced 9998 [(833,p 0xb94940949c68a41852082902),(2500,p 0x4c94a02108)] ?_
  decide +kernel

theorem step174668 : Forces 14 118 16 [1,3,10,0,7,0,11,5,15,9,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step163110 : Forces 14 118 15 [1,3,10,0,7,0,11,5,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step174665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174666⟩, True.intro⟩, step174667⟩, True.intro⟩, True.intro⟩, step174668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136846 : Forces 14 118 14 [1,3,10,0,7,0,11,5,0,9,12,6,2] [] Required := by
  refine advance 0 3 ?_ step163110
  decide +kernel

theorem step94364 : Forces 14 118 13 [1,3,10,0,7,0,11,5,0,9,12,6,2] [] Required := by
  refine advance 1 3 ?_ step136846
  decide +kernel

theorem step54433 : Forces 14 118 12 [1,3,10,0,7,0,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94361⟩, True.intro⟩, step94362⟩, True.intro⟩, True.intro⟩, step94363⟩, True.intro⟩, step94364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94365 : Forces 14 118 13 [1,3,10,0,7,0,0,5,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step94366 : Forces 14 118 13 [1,3,10,12,7,0,0,5,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step174669 : Forces 14 118 16 [1,3,10,0,7,12,0,5,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174670 : Forces 14 118 16 [1,3,10,15,7,12,0,5,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step174671 : Forces 14 118 16 [1,3,10,0,7,12,15,5,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step174672 : Forces 14 118 16 [1,3,10,0,7,12,0,5,11,9,15,6,2] [] Required := by
  refine priced 28 [(1,p 0xa94730839468c41852082902),(2,p 0xa92730839468a41852082902)] ?_
  decide +kernel

theorem step163111 : Forces 14 118 15 [1,3,10,0,7,12,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step174669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174670⟩, True.intro⟩, True.intro⟩, step174671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136847 : Forces 14 118 14 [1,3,10,0,7,12,0,5,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163111
  decide +kernel

theorem step94367 : Forces 14 118 13 [1,3,10,0,7,12,0,5,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136847
  decide +kernel

theorem step94368 : Forces 14 118 13 [1,3,10,0,7,0,12,5,11,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step94369 : Forces 14 118 13 [1,3,10,0,7,0,0,5,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step54434 : Forces 14 118 12 [1,3,10,0,7,0,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step94365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94366⟩, True.intro⟩, step94367⟩, step94368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54435 : Forces 14 118 12 [1,3,10,0,7,0,0,5,0,9,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step29519 : Forces 14 118 11 [1,3,10,0,7,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54431⟩, True.intro⟩, step54432⟩, step54433⟩, True.intro⟩, step54434⟩, True.intro⟩, step54435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54436 : Forces 14 118 12 [1,3,0,10,7,0,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54437 : Forces 14 118 12 [1,3,11,10,7,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step94370 : Forces 14 118 13 [1,3,0,10,7,11,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94371 : Forces 14 118 13 [1,3,12,10,7,11,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94372 : Forces 14 118 13 [1,3,0,10,7,11,12,5,0,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step94373 : Forces 14 118 13 [1,3,0,10,7,11,0,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step94374 : Forces 14 118 13 [1,3,0,10,7,11,0,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step54438 : Forces 14 118 12 [1,3,0,10,7,11,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94372⟩, True.intro⟩, step94373⟩, True.intro⟩, step94374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94375 : Forces 14 118 13 [1,3,0,10,7,0,11,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94376 : Forces 14 118 13 [1,3,12,10,7,0,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step136848 : Forces 14 118 14 [1,3,0,10,7,12,11,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136849 : Forces 14 118 14 [1,3,13,10,7,12,11,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step136850 : Forces 14 118 14 [1,3,0,10,7,12,11,5,13,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step136851 : Forces 14 118 14 [1,3,0,10,7,12,11,5,0,9,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step94377 : Forces 14 118 13 [1,3,0,10,7,12,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136850⟩, True.intro⟩, step136851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94378 : Forces 14 118 13 [1,3,0,10,7,0,11,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step136852 : Forces 14 118 14 [1,3,0,10,7,0,11,5,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136853 : Forces 14 118 14 [1,3,13,10,7,0,11,5,0,9,12,6,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step136854 : Forces 14 118 14 [1,3,0,10,7,13,11,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step136855 : Forces 14 118 14 [1,3,0,10,7,0,11,5,13,9,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94379 : Forces 14 118 13 [1,3,0,10,7,0,11,5,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step136852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136853⟩, True.intro⟩, True.intro⟩, step136854⟩, True.intro⟩, True.intro⟩, step136855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54439 : Forces 14 118 12 [1,3,0,10,7,0,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94376⟩, True.intro⟩, True.intro⟩, step94377⟩, True.intro⟩, True.intro⟩, step94378⟩, True.intro⟩, step94379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54440 : Forces 14 118 12 [1,3,0,10,7,0,0,5,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54441 : Forces 14 118 12 [1,3,0,10,7,0,0,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29520 : Forces 14 118 11 [1,3,0,10,7,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54437⟩, True.intro⟩, True.intro⟩, step54438⟩, step54439⟩, True.intro⟩, step54440⟩, True.intro⟩, step54441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54442 : Forces 14 118 12 [1,3,0,0,7,10,0,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94380 : Forces 14 118 13 [1,3,11,0,7,10,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94381 : Forces 14 118 13 [1,3,11,12,7,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94382 : Forces 14 118 13 [1,3,11,0,7,10,12,5,0,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step94383 : Forces 14 118 13 [1,3,11,0,7,10,0,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step136856 : Forces 14 118 14 [1,3,11,0,7,10,0,5,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136857 : Forces 14 118 14 [1,3,11,13,7,10,0,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step136858 : Forces 14 118 14 [1,3,11,0,7,10,13,5,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step136859 : Forces 14 118 14 [1,3,11,0,7,10,0,5,13,9,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94384 : Forces 14 118 13 [1,3,11,0,7,10,0,5,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step136856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136857⟩, True.intro⟩, True.intro⟩, step136858⟩, True.intro⟩, step136859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54443 : Forces 14 118 12 [1,3,11,0,7,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94381⟩, True.intro⟩, True.intro⟩, step94382⟩, True.intro⟩, step94383⟩, True.intro⟩, step94384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94385 : Forces 14 118 13 [1,3,0,11,7,10,0,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94386 : Forces 14 118 13 [1,3,12,11,7,10,0,5,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94387 : Forces 14 118 13 [1,3,0,11,7,10,12,5,0,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step94388 : Forces 14 118 13 [1,3,0,11,7,10,0,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step94389 : Forces 14 118 13 [1,3,0,11,7,10,0,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54444 : Forces 14 118 12 [1,3,0,11,7,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94387⟩, True.intro⟩, step94388⟩, True.intro⟩, step94389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94390 : Forces 14 118 13 [1,3,0,0,7,10,11,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step94391 : Forces 14 118 13 [1,3,12,0,7,10,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step136860 : Forces 14 118 14 [1,3,0,12,7,10,11,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136861 : Forces 14 118 14 [1,3,13,12,7,10,11,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step136862 : Forces 14 118 14 [1,3,0,12,7,10,11,5,13,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step136863 : Forces 14 118 14 [1,3,0,12,7,10,11,5,0,9,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94392 : Forces 14 118 13 [1,3,0,12,7,10,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136862⟩, True.intro⟩, step136863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94393 : Forces 14 118 13 [1,3,0,0,7,10,11,5,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step94394 : Forces 14 118 13 [1,3,0,0,7,10,11,5,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step54445 : Forces 14 118 12 [1,3,0,0,7,10,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94391⟩, step94392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94393⟩, True.intro⟩, step94394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54446 : Forces 14 118 12 [1,3,0,0,7,10,0,5,11,9,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54447 : Forces 14 118 12 [1,3,0,0,7,10,0,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step29521 : Forces 14 118 11 [1,3,0,0,7,10,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54443⟩, step54444⟩, True.intro⟩, True.intro⟩, step54445⟩, True.intro⟩, step54446⟩, True.intro⟩, step54447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54448 : Forces 14 118 12 [1,3,0,0,7,0,10,5,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54449 : Forces 14 118 12 [1,3,11,0,7,0,10,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step94395 : Forces 14 118 13 [1,3,0,11,7,0,10,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94396 : Forces 14 118 13 [1,3,12,11,7,0,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step136864 : Forces 14 118 14 [1,3,0,11,7,12,10,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136865 : Forces 14 118 14 [1,3,13,11,7,12,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step136866 : Forces 14 118 14 [1,3,0,11,7,12,10,5,13,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step136867 : Forces 14 118 14 [1,3,0,11,7,12,10,5,0,9,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step94397 : Forces 14 118 13 [1,3,0,11,7,12,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136866⟩, True.intro⟩, step136867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94398 : Forces 14 118 13 [1,3,0,11,7,0,10,5,12,9,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step94399 : Forces 14 118 13 [1,3,0,11,7,0,10,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54450 : Forces 14 118 12 [1,3,0,11,7,0,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94396⟩, True.intro⟩, True.intro⟩, step94397⟩, True.intro⟩, True.intro⟩, step94398⟩, True.intro⟩, step94399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94400 : Forces 14 118 13 [1,3,0,0,7,11,10,5,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step94401 : Forces 14 118 13 [1,3,12,0,7,11,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step136868 : Forces 14 118 14 [1,3,0,12,7,11,10,5,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136869 : Forces 14 118 14 [1,3,13,12,7,11,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step136870 : Forces 14 118 14 [1,3,0,12,7,11,10,5,13,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step136871 : Forces 14 118 14 [1,3,0,12,7,11,10,5,0,9,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94402 : Forces 14 118 13 [1,3,0,12,7,11,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136870⟩, True.intro⟩, step136871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94403 : Forces 14 118 13 [1,3,0,0,7,11,10,5,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step94404 : Forces 14 118 13 [1,3,0,0,7,11,10,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step54451 : Forces 14 118 12 [1,3,0,0,7,11,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step94400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94401⟩, step94402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94403⟩, True.intro⟩, step94404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94405 : Forces 14 118 13 [1,3,0,0,7,0,10,5,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step94406 : Forces 14 118 13 [1,3,12,0,7,0,10,5,11,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step94407 : Forces 14 118 13 [1,3,0,12,7,0,10,5,11,9,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step94408 : Forces 14 118 13 [1,3,0,0,7,12,10,5,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step94409 : Forces 14 118 13 [1,3,0,0,7,0,10,5,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step54452 : Forces 14 118 12 [1,3,0,0,7,0,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step94405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94406⟩, step94407⟩, True.intro⟩, step94408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94410 : Forces 14 118 13 [1,3,0,0,7,0,10,5,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step94411 : Forces 14 118 13 [1,3,12,0,7,0,10,5,0,9,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94412 : Forces 14 118 13 [1,3,0,12,7,0,10,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94413 : Forces 14 118 13 [1,3,0,0,7,12,10,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94414 : Forces 14 118 13 [1,3,0,0,7,0,10,5,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54453 : Forces 14 118 12 [1,3,0,0,7,0,10,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step94410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94411⟩, step94412⟩, True.intro⟩, step94413⟩, True.intro⟩, True.intro⟩, step94414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29522 : Forces 14 118 11 [1,3,0,0,7,0,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step54448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54449⟩, step54450⟩, True.intro⟩, step54451⟩, True.intro⟩, True.intro⟩, step54452⟩, True.intro⟩, step54453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29523 : Forces 14 118 11 [1,3,0,0,7,0,0,5,10,9,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step54454 : Forces 14 118 12 [1,3,0,0,7,0,0,5,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step54455 : Forces 14 118 12 [1,3,11,0,7,0,0,5,0,9,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step54456 : Forces 14 118 12 [1,3,0,11,7,0,0,5,0,9,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step54457 : Forces 14 118 12 [1,3,0,0,7,11,0,5,0,9,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step54458 : Forces 14 118 12 [1,3,0,0,7,0,11,5,0,9,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54459 : Forces 14 118 12 [1,3,0,0,7,0,0,5,11,9,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step29524 : Forces 14 118 11 [1,3,0,0,7,0,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step54454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54455⟩, step54456⟩, True.intro⟩, step54457⟩, step54458⟩, True.intro⟩, step54459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15908 : Forces 14 118 10 [1,3,0,0,7,0,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step29518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29519⟩, step29520⟩, True.intro⟩, step29521⟩, step29522⟩, True.intro⟩, step29523⟩, True.intro⟩, step29524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29525 : Forces 14 118 11 [1,3,0,0,7,0,0,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step29526 : Forces 14 118 11 [1,3,10,0,7,0,0,5,0,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36b94941344731468a41852082902),(834,p 0x2e99294113c63142108),(833,p 0x2a99294113463142108),(833,p 0xaa64a503c63182108)] ?_
  decide +kernel

theorem step29527 : Forces 14 118 11 [1,3,0,10,7,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step29528 : Forces 14 118 11 [1,3,0,0,7,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step29529 : Forces 14 118 11 [1,3,0,0,7,0,10,5,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29530 : Forces 14 118 11 [1,3,0,0,7,0,0,5,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step54460 : Forces 14 118 12 [1,3,0,0,7,0,0,5,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step54461 : Forces 14 118 12 [1,3,11,0,7,0,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step94415 : Forces 14 118 13 [1,3,0,11,7,0,0,5,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step94416 : Forces 14 118 13 [1,3,12,11,7,0,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step94417 : Forces 14 118 13 [1,3,0,11,7,12,0,5,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step94418 : Forces 14 118 13 [1,3,0,11,7,0,12,5,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94419 : Forces 14 118 13 [1,3,0,11,7,0,0,5,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54462 : Forces 14 118 12 [1,3,0,11,7,0,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step94415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94416⟩, True.intro⟩, True.intro⟩, step94417⟩, step94418⟩, True.intro⟩, step94419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94420 : Forces 14 118 13 [1,3,0,0,7,11,0,5,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94421 : Forces 14 118 13 [1,3,12,0,7,11,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step94422 : Forces 14 118 13 [1,3,0,12,7,11,0,5,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step94423 : Forces 14 118 13 [1,3,0,0,7,11,12,5,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step94424 : Forces 14 118 13 [1,3,0,0,7,11,0,5,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54463 : Forces 14 118 12 [1,3,0,0,7,11,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step94420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94421⟩, step94422⟩, True.intro⟩, True.intro⟩, step94423⟩, True.intro⟩, step94424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94425 : Forces 14 118 13 [1,3,0,0,7,0,11,5,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step94426 : Forces 14 118 13 [1,3,12,0,7,0,11,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step94427 : Forces 14 118 13 [1,3,0,12,7,0,11,5,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step94428 : Forces 14 118 13 [1,3,0,0,7,12,11,5,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step94429 : Forces 14 118 13 [1,3,0,0,7,0,11,5,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54464 : Forces 14 118 12 [1,3,0,0,7,0,11,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step94425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94426⟩, step94427⟩, True.intro⟩, step94428⟩, True.intro⟩, True.intro⟩, step94429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54465 : Forces 14 118 12 [1,3,0,0,7,0,0,5,11,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step29531 : Forces 14 118 11 [1,3,0,0,7,0,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step54460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54461⟩, step54462⟩, True.intro⟩, step54463⟩, step54464⟩, True.intro⟩, step54465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15909 : Forces 14 118 10 [1,3,0,0,7,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step29525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29526⟩, step29527⟩, True.intro⟩, step29528⟩, step29529⟩, True.intro⟩, step29530⟩, step29531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15910 : Forces 14 118 10 [1,3,0,0,0,7,0,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step29532 : Forces 14 118 11 [1,3,9,0,0,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step29533 : Forces 14 118 11 [1,3,9,10,0,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step54466 : Forces 14 118 12 [1,3,9,0,10,7,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step54467 : Forces 14 118 12 [1,3,9,11,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54468 : Forces 14 118 12 [1,3,9,0,10,7,11,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1b6d5292814938949868a41852082902),(1364,p 0x6d54c94a02108),(454,p 0x5d54c94a02108)] ?_
  decide +kernel

theorem step54469 : Forces 14 118 12 [1,3,9,0,10,7,0,5,11,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step163112 : Forces 14 118 15 [1,3,9,0,10,7,0,5,0,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step163113 : Forces 14 118 15 [1,3,9,14,10,7,0,5,0,11,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x1b356a2e5a504c939841ca)] ?_
  decide +kernel

theorem step174673 : Forces 14 118 16 [1,3,9,0,10,7,14,5,0,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174674 : Forces 14 118 16 [1,3,9,15,10,7,14,5,0,11,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step174675 : Forces 14 118 16 [1,3,9,0,10,7,14,5,15,11,0,6,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step174676 : Forces 14 118 16 [1,3,9,0,10,7,14,5,0,11,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step163114 : Forces 14 118 15 [1,3,9,0,10,7,14,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step174673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174675⟩, True.intro⟩, step174676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174677 : Forces 14 118 16 [1,3,9,0,10,7,0,5,14,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174678 : Forces 14 118 16 [1,3,9,15,10,7,0,5,14,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step181336 : Forces 14 118 17 [1,3,9,0,10,7,15,5,14,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181337 : Forces 14 118 17 [1,3,9,16,10,7,15,5,14,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step181338 : Forces 14 118 17 [1,3,9,0,10,7,15,5,14,11,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step174679 : Forces 14 118 16 [1,3,9,0,10,7,15,5,14,11,0,6,2] [] Required := by
  refine splitGap ?_ step181336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181339 : Forces 14 118 17 [1,3,9,0,10,7,0,5,14,11,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step181340 : Forces 14 118 17 [1,3,9,16,10,7,0,5,14,11,15,6,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step181341 : Forces 14 118 17 [1,3,9,0,10,7,16,5,14,11,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step174680 : Forces 14 118 16 [1,3,9,0,10,7,0,5,14,11,15,6,2] [] Required := by
  refine splitGap ?_ step181339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181340⟩, True.intro⟩, True.intro⟩, step181341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163115 : Forces 14 118 15 [1,3,9,0,10,7,0,5,14,11,0,6,2] [] Required := by
  refine splitGap ?_ step174677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174678⟩, True.intro⟩, True.intro⟩, step174679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174681 : Forces 14 118 16 [1,3,9,0,10,7,0,5,0,11,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174682 : Forces 14 118 16 [1,3,9,15,10,7,0,5,0,11,14,6,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step174683 : Forces 14 118 16 [1,3,9,0,10,7,15,5,0,11,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step174684 : Forces 14 118 16 [1,3,9,0,10,7,0,5,15,11,14,6,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step163116 : Forces 14 118 15 [1,3,9,0,10,7,0,5,0,11,14,6,2] [] Required := by
  refine splitGap ?_ step174681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174682⟩, True.intro⟩, True.intro⟩, step174683⟩, True.intro⟩, step174684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136872 : Forces 14 118 14 [1,3,9,0,10,7,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step163112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163113⟩, True.intro⟩, True.intro⟩, step163114⟩, True.intro⟩, step163115⟩, True.intro⟩, step163116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94430 : Forces 14 118 13 [1,3,9,0,10,7,0,5,0,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step136872
  decide +kernel

theorem step54470 : Forces 14 118 12 [1,3,9,0,10,7,0,5,0,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step94430
  decide +kernel

theorem step54471 : Forces 14 118 12 [1,3,9,0,10,7,0,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step29534 : Forces 14 118 11 [1,3,9,0,10,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54467⟩, True.intro⟩, True.intro⟩, step54468⟩, True.intro⟩, step54469⟩, step54470⟩, step54471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29535 : Forces 14 118 11 [1,3,9,0,0,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(1064,p 0x36daa525025271e68841842082102),(425,p 0x1b5d525281e58841842082102),(213,p 0x1b55525281a2108),(638,p 0x1755525281a2108),(213,p 0x1755325281a2108),(426,p 0x5d525291a2108)] ?_
  decide +kernel

theorem step29536 : Forces 14 118 11 [1,3,9,0,0,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step54472 : Forces 14 118 12 [1,3,9,0,0,7,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step54473 : Forces 14 118 12 [1,3,9,11,0,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step163117 : Forces 14 118 15 [1,3,9,0,11,7,0,5,0,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step163118 : Forces 14 118 15 [1,3,9,14,11,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step174685 : Forces 14 118 16 [1,3,9,0,11,7,14,5,0,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174686 : Forces 14 118 16 [1,3,9,15,11,7,14,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step181342 : Forces 14 118 17 [1,3,9,0,11,7,14,5,15,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181343 : Forces 14 118 17 [1,3,9,16,11,7,14,5,15,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step181344 : Forces 14 118 17 [1,3,9,0,11,7,14,5,15,10,16,6,2] [] Required := by
  refine collision 6 9 9 13 34 ?_
  decide +kernel

theorem step174687 : Forces 14 118 16 [1,3,9,0,11,7,14,5,15,10,0,6,2] [] Required := by
  refine splitGap ?_ step181342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174688 : Forces 14 118 16 [1,3,9,0,11,7,14,5,0,10,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step163119 : Forces 14 118 15 [1,3,9,0,11,7,14,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step174685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174687⟩, True.intro⟩, step174688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174689 : Forces 14 118 16 [1,3,9,0,11,7,0,5,14,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174690 : Forces 14 118 16 [1,3,9,15,11,7,0,5,14,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step181345 : Forces 14 118 17 [1,3,9,0,11,7,15,5,14,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181346 : Forces 14 118 17 [1,3,9,16,11,7,15,5,14,10,0,6,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step181347 : Forces 14 118 17 [1,3,9,0,11,7,15,5,14,10,16,6,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step174691 : Forces 14 118 16 [1,3,9,0,11,7,15,5,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step181345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181348 : Forces 14 118 17 [1,3,9,0,11,7,0,5,14,10,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step181349 : Forces 14 118 17 [1,3,9,16,11,7,0,5,14,10,15,6,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step181350 : Forces 14 118 17 [1,3,9,0,11,7,16,5,14,10,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step174692 : Forces 14 118 16 [1,3,9,0,11,7,0,5,14,10,15,6,2] [] Required := by
  refine splitGap ?_ step181348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181349⟩, True.intro⟩, True.intro⟩, step181350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163120 : Forces 14 118 15 [1,3,9,0,11,7,0,5,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step174689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174690⟩, True.intro⟩, True.intro⟩, step174691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174693 : Forces 14 118 16 [1,3,9,0,11,7,0,5,0,10,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174694 : Forces 14 118 16 [1,3,9,15,11,7,0,5,0,10,14,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step174695 : Forces 14 118 16 [1,3,9,0,11,7,15,5,0,10,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step174696 : Forces 14 118 16 [1,3,9,0,11,7,0,5,15,10,14,6,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step163121 : Forces 14 118 15 [1,3,9,0,11,7,0,5,0,10,14,6,2] [] Required := by
  refine splitGap ?_ step174693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174694⟩, True.intro⟩, True.intro⟩, step174695⟩, True.intro⟩, step174696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136873 : Forces 14 118 14 [1,3,9,0,11,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step163117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163118⟩, True.intro⟩, True.intro⟩, step163119⟩, True.intro⟩, step163120⟩, True.intro⟩, step163121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94431 : Forces 14 118 13 [1,3,9,0,11,7,0,5,0,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step136873
  decide +kernel

theorem step54474 : Forces 14 118 12 [1,3,9,0,11,7,0,5,0,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step94431
  decide +kernel

theorem step54475 : Forces 14 118 12 [1,3,9,0,0,7,11,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(1428,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step54476 : Forces 14 118 12 [1,3,9,0,0,7,0,5,11,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step54477 : Forces 14 118 12 [1,3,9,0,0,7,0,5,0,10,11,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xa9494111ce61a58841842082102),(1666,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step29537 : Forces 14 118 11 [1,3,9,0,0,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54473⟩, step54474⟩, True.intro⟩, step54475⟩, True.intro⟩, step54476⟩, True.intro⟩, step54477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29538 : Forces 14 118 11 [1,3,9,0,0,7,0,5,0,0,10,6,2] [] Required := by
  refine priced 10002 [(667,p 0x36b94941120e61a68841842082102),(666,p 0x2e99294111ce61a58841842082102),(1334,p 0x2e99294111ce61a2108),(1333,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step15911 : Forces 14 118 10 [1,3,9,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29533⟩, step29534⟩, True.intro⟩, step29535⟩, True.intro⟩, step29536⟩, step29537⟩, step29538⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
