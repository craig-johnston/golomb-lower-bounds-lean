import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29658 : Forces 14 118 11 [1,3,0,0,9,0,0,5,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step54802 : Forces 14 118 12 [1,3,10,0,9,0,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step54803 : Forces 14 118 12 [1,3,10,11,9,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step94699 : Forces 14 118 13 [1,3,10,0,9,11,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94700 : Forces 14 118 13 [1,3,10,12,9,11,0,5,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step174763 : Forces 14 118 16 [1,3,10,0,9,11,12,5,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174764 : Forces 14 118 16 [1,3,10,15,9,11,12,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step174765 : Forces 14 118 16 [1,3,10,0,9,11,12,5,15,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step174766 : Forces 14 118 16 [1,3,10,0,9,11,12,5,0,7,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step163345 : Forces 14 118 15 [1,3,10,0,9,11,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174765⟩, True.intro⟩, step174766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137198 : Forces 14 118 14 [1,3,10,0,9,11,12,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163345
  decide +kernel

theorem step94701 : Forces 14 118 13 [1,3,10,0,9,11,12,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137198
  decide +kernel

theorem step174767 : Forces 14 118 16 [1,3,10,0,9,11,0,5,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174768 : Forces 14 118 16 [1,3,10,15,9,11,0,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step174769 : Forces 14 118 16 [1,3,10,0,9,11,15,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step174770 : Forces 14 118 16 [1,3,10,0,9,11,0,5,12,7,15,6,2] [] Required := by
  refine priced 9 [(1,p 0xa90730839468a41852082902)] ?_
  decide +kernel

theorem step163346 : Forces 14 118 15 [1,3,10,0,9,11,0,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174768⟩, True.intro⟩, True.intro⟩, step174769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137199 : Forces 14 118 14 [1,3,10,0,9,11,0,5,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163346
  decide +kernel

theorem step94702 : Forces 14 118 13 [1,3,10,0,9,11,0,5,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137199
  decide +kernel

theorem step94703 : Forces 14 118 13 [1,3,10,0,9,11,0,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54804 : Forces 14 118 12 [1,3,10,0,9,11,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94700⟩, True.intro⟩, True.intro⟩, step94701⟩, True.intro⟩, step94702⟩, True.intro⟩, step94703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94704 : Forces 14 118 13 [1,3,10,0,9,0,11,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step94705 : Forces 14 118 13 [1,3,10,12,9,0,11,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step174771 : Forces 14 118 16 [1,3,10,0,9,12,11,5,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174772 : Forces 14 118 16 [1,3,10,15,9,12,11,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step185169 : Forces 14 118 18 [1,3,10,0,9,12,11,5,15,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185170 : Forces 14 118 18 [1,3,10,17,9,12,11,5,15,7,0,6,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step185171 : Forces 14 118 18 [1,3,10,0,9,12,11,5,15,7,17,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step181394 : Forces 14 118 17 [1,3,10,0,9,12,11,5,15,7,0,6,2] [] Required := by
  refine splitGap ?_ step185169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174773 : Forces 14 118 16 [1,3,10,0,9,12,11,5,15,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181394
  decide +kernel

theorem step174774 : Forces 14 118 16 [1,3,10,0,9,12,11,5,0,7,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step163347 : Forces 14 118 15 [1,3,10,0,9,12,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174773⟩, True.intro⟩, step174774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137200 : Forces 14 118 14 [1,3,10,0,9,12,11,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163347
  decide +kernel

theorem step94706 : Forces 14 118 13 [1,3,10,0,9,12,11,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137200
  decide +kernel

theorem step94707 : Forces 14 118 13 [1,3,10,0,9,0,11,5,12,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step94708 : Forces 14 118 13 [1,3,10,0,9,0,11,5,0,7,12,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x5ca4a04a4e44731458841842082102),(667,p 0x2a4a5044731458841842082102)] ?_
  decide +kernel

theorem step54805 : Forces 14 118 12 [1,3,10,0,9,0,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94705⟩, True.intro⟩, step94706⟩, True.intro⟩, True.intro⟩, step94707⟩, True.intro⟩, step94708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54806 : Forces 14 118 12 [1,3,10,0,9,0,0,5,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468a41852082902),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step54807 : Forces 14 118 12 [1,3,10,0,9,0,0,5,0,7,11,6,2] [] Required := by
  refine priced 8 [(1,p 0xa94941144731458841842082102),(1,p 0x2a525044f18c5162106)] ?_
  decide +kernel

theorem step29659 : Forces 14 118 11 [1,3,10,0,9,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54803⟩, True.intro⟩, step54804⟩, step54805⟩, True.intro⟩, step54806⟩, True.intro⟩, step54807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54808 : Forces 14 118 12 [1,3,0,10,9,0,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54809 : Forces 14 118 12 [1,3,11,10,9,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step94709 : Forces 14 118 13 [1,3,0,10,9,11,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94710 : Forces 14 118 13 [1,3,12,10,9,11,0,5,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step137201 : Forces 14 118 14 [1,3,0,10,9,11,12,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137202 : Forces 14 118 14 [1,3,13,10,9,11,12,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step137203 : Forces 14 118 14 [1,3,0,10,9,11,12,5,13,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step137204 : Forces 14 118 14 [1,3,0,10,9,11,12,5,0,7,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94711 : Forces 14 118 13 [1,3,0,10,9,11,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137203⟩, True.intro⟩, step137204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94712 : Forces 14 118 13 [1,3,0,10,9,11,0,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step94713 : Forces 14 118 13 [1,3,0,10,9,11,0,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54810 : Forces 14 118 12 [1,3,0,10,9,11,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94711⟩, True.intro⟩, step94712⟩, True.intro⟩, step94713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94714 : Forces 14 118 13 [1,3,0,10,9,0,11,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94715 : Forces 14 118 13 [1,3,12,10,9,0,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step137205 : Forces 14 118 14 [1,3,0,10,9,12,11,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137206 : Forces 14 118 14 [1,3,13,10,9,12,11,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step137207 : Forces 14 118 14 [1,3,0,10,9,12,11,5,13,7,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad02c518828c2),(278,p 0x366ad42c518828c2)] ?_
  decide +kernel

theorem step137208 : Forces 14 118 14 [1,3,0,10,9,12,11,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94716 : Forces 14 118 13 [1,3,0,10,9,12,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137207⟩, True.intro⟩, step137208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94717 : Forces 14 118 13 [1,3,0,10,9,0,11,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step94718 : Forces 14 118 13 [1,3,0,10,9,0,11,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54811 : Forces 14 118 12 [1,3,0,10,9,0,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94715⟩, True.intro⟩, True.intro⟩, step94716⟩, True.intro⟩, True.intro⟩, step94717⟩, True.intro⟩, step94718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54812 : Forces 14 118 12 [1,3,0,10,9,0,0,5,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54813 : Forces 14 118 12 [1,3,0,10,9,0,0,5,0,7,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step29660 : Forces 14 118 11 [1,3,0,10,9,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54809⟩, True.intro⟩, True.intro⟩, step54810⟩, step54811⟩, True.intro⟩, step54812⟩, True.intro⟩, step54813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54814 : Forces 14 118 12 [1,3,0,0,9,10,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94719 : Forces 14 118 13 [1,3,11,0,9,10,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94720 : Forces 14 118 13 [1,3,11,12,9,10,0,5,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step137209 : Forces 14 118 14 [1,3,11,0,9,10,12,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step137210 : Forces 14 118 14 [1,3,11,13,9,10,12,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step181395 : Forces 14 118 17 [1,3,11,0,9,10,12,5,13,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181396 : Forces 14 118 17 [1,3,11,16,9,10,12,5,13,7,0,6,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step181397 : Forces 14 118 17 [1,3,11,0,9,10,12,5,13,7,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step174775 : Forces 14 118 16 [1,3,11,0,9,10,12,5,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step181395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163348 : Forces 14 118 15 [1,3,11,0,9,10,12,5,13,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step174775
  decide +kernel

theorem step137211 : Forces 14 118 14 [1,3,11,0,9,10,12,5,13,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step163348
  decide +kernel

theorem step137212 : Forces 14 118 14 [1,3,11,0,9,10,12,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step94721 : Forces 14 118 13 [1,3,11,0,9,10,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137211⟩, True.intro⟩, step137212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94722 : Forces 14 118 13 [1,3,11,0,9,10,0,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step94723 : Forces 14 118 13 [1,3,11,0,9,10,0,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step54815 : Forces 14 118 12 [1,3,11,0,9,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94720⟩, True.intro⟩, True.intro⟩, step94721⟩, True.intro⟩, step94722⟩, True.intro⟩, step94723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94724 : Forces 14 118 13 [1,3,0,11,9,10,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94725 : Forces 14 118 13 [1,3,12,11,9,10,0,5,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step137213 : Forces 14 118 14 [1,3,0,11,9,10,12,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137214 : Forces 14 118 14 [1,3,13,11,9,10,12,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step137215 : Forces 14 118 14 [1,3,0,11,9,10,12,5,13,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step137216 : Forces 14 118 14 [1,3,0,11,9,10,12,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step94726 : Forces 14 118 13 [1,3,0,11,9,10,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137215⟩, True.intro⟩, step137216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94727 : Forces 14 118 13 [1,3,0,11,9,10,0,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step94728 : Forces 14 118 13 [1,3,0,11,9,10,0,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step54816 : Forces 14 118 12 [1,3,0,11,9,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94726⟩, True.intro⟩, step94727⟩, True.intro⟩, step94728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94729 : Forces 14 118 13 [1,3,0,0,9,10,11,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step94730 : Forces 14 118 13 [1,3,12,0,9,10,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step94731 : Forces 14 118 13 [1,3,0,12,9,10,11,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94732 : Forces 14 118 13 [1,3,0,0,9,10,11,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step94733 : Forces 14 118 13 [1,3,0,0,9,10,11,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step54817 : Forces 14 118 12 [1,3,0,0,9,10,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94730⟩, step94731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94732⟩, True.intro⟩, step94733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54818 : Forces 14 118 12 [1,3,0,0,9,10,0,5,11,7,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54819 : Forces 14 118 12 [1,3,0,0,9,10,0,5,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step29661 : Forces 14 118 11 [1,3,0,0,9,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54815⟩, step54816⟩, True.intro⟩, True.intro⟩, step54817⟩, True.intro⟩, step54818⟩, True.intro⟩, step54819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54820 : Forces 14 118 12 [1,3,0,0,9,0,10,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54821 : Forces 14 118 12 [1,3,11,0,9,0,10,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step94734 : Forces 14 118 13 [1,3,0,11,9,0,10,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94735 : Forces 14 118 13 [1,3,12,11,9,0,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step137217 : Forces 14 118 14 [1,3,0,11,9,12,10,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137218 : Forces 14 118 14 [1,3,13,11,9,12,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step137219 : Forces 14 118 14 [1,3,0,11,9,12,10,5,13,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step137220 : Forces 14 118 14 [1,3,0,11,9,12,10,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94736 : Forces 14 118 13 [1,3,0,11,9,12,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137219⟩, True.intro⟩, step137220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94737 : Forces 14 118 13 [1,3,0,11,9,0,10,5,12,7,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step94738 : Forces 14 118 13 [1,3,0,11,9,0,10,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step54822 : Forces 14 118 12 [1,3,0,11,9,0,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94735⟩, True.intro⟩, True.intro⟩, step94736⟩, True.intro⟩, True.intro⟩, step94737⟩, True.intro⟩, step94738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94739 : Forces 14 118 13 [1,3,0,0,9,11,10,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step94740 : Forces 14 118 13 [1,3,12,0,9,11,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94741 : Forces 14 118 13 [1,3,0,12,9,11,10,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94742 : Forces 14 118 13 [1,3,0,0,9,11,10,5,12,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step94743 : Forces 14 118 13 [1,3,0,0,9,11,10,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54823 : Forces 14 118 12 [1,3,0,0,9,11,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94740⟩, step94741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94742⟩, True.intro⟩, step94743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54824 : Forces 14 118 12 [1,3,0,0,9,0,10,5,11,7,0,6,2] [] Required := by
  refine priced 9999 [(135,p 0x366ad435691ab40c59ca94629134618830c2),(270,p 0x1b356a1ab48d5a0a92628f34518828c2),(541,p 0x1b356a18b48b5a0990628d2c518828c2),(270,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step94744 : Forces 14 118 13 [1,3,0,0,9,0,10,5,0,7,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step94745 : Forces 14 118 13 [1,3,12,0,9,0,10,5,0,7,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step137221 : Forces 14 118 14 [1,3,0,12,9,0,10,5,0,7,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137222 : Forces 14 118 14 [1,3,13,12,9,0,10,5,0,7,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163349 : Forces 14 118 15 [1,3,0,12,9,13,10,5,0,7,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step163350 : Forces 14 118 15 [1,3,14,12,9,13,10,5,0,7,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163351 : Forces 14 118 15 [1,3,0,12,9,13,10,5,14,7,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step137223 : Forces 14 118 14 [1,3,0,12,9,13,10,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step163349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137224 : Forces 14 118 14 [1,3,0,12,9,0,10,5,13,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step94746 : Forces 14 118 13 [1,3,0,12,9,0,10,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step137221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137222⟩, True.intro⟩, True.intro⟩, step137223⟩, True.intro⟩, True.intro⟩, step137224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137225 : Forces 14 118 14 [1,3,0,0,9,12,10,5,0,7,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x365a50292712930f34518828c2),(2,p 0x15292812938d24418820c2),(2,p 0x99294091c318818c2)] ?_
  decide +kernel

theorem step137226 : Forces 14 118 14 [1,3,13,0,9,12,10,5,0,7,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137227 : Forces 14 118 14 [1,3,0,13,9,12,10,5,0,7,11,6,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step137228 : Forces 14 118 14 [1,3,0,0,9,12,10,5,13,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step94747 : Forces 14 118 13 [1,3,0,0,9,12,10,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step137225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137226⟩, step137227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94748 : Forces 14 118 13 [1,3,0,0,9,0,10,5,12,7,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step54825 : Forces 14 118 12 [1,3,0,0,9,0,10,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step94744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94745⟩, step94746⟩, True.intro⟩, step94747⟩, True.intro⟩, True.intro⟩, step94748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29662 : Forces 14 118 11 [1,3,0,0,9,0,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54821⟩, step54822⟩, True.intro⟩, step54823⟩, True.intro⟩, True.intro⟩, step54824⟩, True.intro⟩, step54825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29663 : Forces 14 118 11 [1,3,0,0,9,0,0,5,10,7,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step54826 : Forces 14 118 12 [1,3,0,0,9,0,0,5,0,7,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step54827 : Forces 14 118 12 [1,3,11,0,9,0,0,5,0,7,10,6,2] [] Required := by
  refine priced 8 [(1,p 0xa94941144731458841842082102),(1,p 0x2a525044f18c5162106)] ?_
  decide +kernel

theorem step94749 : Forces 14 118 13 [1,3,0,11,9,0,0,5,0,7,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step94750 : Forces 14 118 13 [1,3,12,11,9,0,0,5,0,7,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step137229 : Forces 14 118 14 [1,3,0,11,9,12,0,5,0,7,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step137230 : Forces 14 118 14 [1,3,13,11,9,12,0,5,0,7,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137231 : Forces 14 118 14 [1,3,0,11,9,12,13,5,0,7,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step137232 : Forces 14 118 14 [1,3,0,11,9,12,0,5,13,7,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step94751 : Forces 14 118 13 [1,3,0,11,9,12,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step137229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137231⟩, True.intro⟩, step137232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94752 : Forces 14 118 13 [1,3,0,11,9,0,12,5,0,7,10,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step94753 : Forces 14 118 13 [1,3,0,11,9,0,0,5,12,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step54828 : Forces 14 118 12 [1,3,0,11,9,0,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step94749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94750⟩, True.intro⟩, True.intro⟩, step94751⟩, step94752⟩, True.intro⟩, step94753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94754 : Forces 14 118 13 [1,3,0,0,9,11,0,5,0,7,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94755 : Forces 14 118 13 [1,3,12,0,9,11,0,5,0,7,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step137233 : Forces 14 118 14 [1,3,0,12,9,11,0,5,0,7,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step137234 : Forces 14 118 14 [1,3,13,12,9,11,0,5,0,7,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137235 : Forces 14 118 14 [1,3,0,12,9,11,13,5,0,7,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step137236 : Forces 14 118 14 [1,3,0,12,9,11,0,5,13,7,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step94756 : Forces 14 118 13 [1,3,0,12,9,11,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step137233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137235⟩, True.intro⟩, step137236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94757 : Forces 14 118 13 [1,3,0,0,9,11,12,5,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step94758 : Forces 14 118 13 [1,3,0,0,9,11,0,5,12,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step54829 : Forces 14 118 12 [1,3,0,0,9,11,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step94754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94755⟩, step94756⟩, True.intro⟩, True.intro⟩, step94757⟩, True.intro⟩, step94758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54830 : Forces 14 118 12 [1,3,0,0,9,0,11,5,0,7,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54831 : Forces 14 118 12 [1,3,0,0,9,0,0,5,11,7,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step29664 : Forces 14 118 11 [1,3,0,0,9,0,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step54826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54827⟩, step54828⟩, True.intro⟩, step54829⟩, step54830⟩, True.intro⟩, step54831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15937 : Forces 14 118 10 [1,3,0,0,9,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step29658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29659⟩, step29660⟩, True.intro⟩, step29661⟩, step29662⟩, True.intro⟩, step29663⟩, True.intro⟩, step29664⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
