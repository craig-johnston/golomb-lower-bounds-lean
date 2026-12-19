import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31854 : Forces 14 118 11 [1,3,0,0,6,0,0,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step58938 : Forces 14 118 12 [1,3,10,0,6,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step58939 : Forces 14 118 12 [1,3,10,11,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step101082 : Forces 14 118 13 [1,3,10,0,6,11,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step101083 : Forces 14 118 13 [1,3,10,12,6,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step176070 : Forces 14 118 16 [1,3,10,0,6,11,12,8,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176071 : Forces 14 118 16 [1,3,10,15,6,11,12,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step176072 : Forces 14 118 16 [1,3,10,0,6,11,12,8,15,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step176073 : Forces 14 118 16 [1,3,10,0,6,11,12,8,0,9,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165614 : Forces 14 118 15 [1,3,10,0,6,11,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176072⟩, True.intro⟩, step176073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141574 : Forces 14 118 14 [1,3,10,0,6,11,12,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165614
  decide +kernel

theorem step101084 : Forces 14 118 13 [1,3,10,0,6,11,12,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141574
  decide +kernel

theorem step176074 : Forces 14 118 16 [1,3,10,0,6,11,0,8,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176075 : Forces 14 118 16 [1,3,10,15,6,11,0,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step182196 : Forces 14 118 17 [1,3,10,0,6,11,15,8,12,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182197 : Forces 14 118 17 [1,3,10,16,6,11,15,8,12,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step182198 : Forces 14 118 17 [1,3,10,0,6,11,15,8,12,9,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176076 : Forces 14 118 16 [1,3,10,0,6,11,15,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step182196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176077 : Forces 14 118 16 [1,3,10,0,6,11,0,8,12,9,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165615 : Forces 14 118 15 [1,3,10,0,6,11,0,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176075⟩, True.intro⟩, True.intro⟩, step176076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141575 : Forces 14 118 14 [1,3,10,0,6,11,0,8,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165615
  decide +kernel

theorem step101085 : Forces 14 118 13 [1,3,10,0,6,11,0,8,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141575
  decide +kernel

theorem step101086 : Forces 14 118 13 [1,3,10,0,6,11,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step58940 : Forces 14 118 12 [1,3,10,0,6,11,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101083⟩, True.intro⟩, True.intro⟩, step101084⟩, True.intro⟩, step101085⟩, True.intro⟩, step101086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101087 : Forces 14 118 13 [1,3,10,0,6,0,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step101088 : Forces 14 118 13 [1,3,10,12,6,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step176078 : Forces 14 118 16 [1,3,10,0,6,12,11,8,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176079 : Forces 14 118 16 [1,3,10,15,6,12,11,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step176080 : Forces 14 118 16 [1,3,10,0,6,12,11,8,15,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step176081 : Forces 14 118 16 [1,3,10,0,6,12,11,8,0,9,15,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step165616 : Forces 14 118 15 [1,3,10,0,6,12,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176080⟩, True.intro⟩, step176081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141576 : Forces 14 118 14 [1,3,10,0,6,12,11,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165616
  decide +kernel

theorem step101089 : Forces 14 118 13 [1,3,10,0,6,12,11,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141576
  decide +kernel

theorem step176082 : Forces 14 118 16 [1,3,10,0,6,0,11,8,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176083 : Forces 14 118 16 [1,3,10,15,6,0,11,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step176084 : Forces 14 118 16 [1,3,10,0,6,15,11,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176085 : Forces 14 118 16 [1,3,10,0,6,0,11,8,12,9,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165617 : Forces 14 118 15 [1,3,10,0,6,0,11,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176083⟩, True.intro⟩, step176084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141577 : Forces 14 118 14 [1,3,10,0,6,0,11,8,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165617
  decide +kernel

theorem step101090 : Forces 14 118 13 [1,3,10,0,6,0,11,8,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141577
  decide +kernel

theorem step101091 : Forces 14 118 13 [1,3,10,0,6,0,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58941 : Forces 14 118 12 [1,3,10,0,6,0,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101088⟩, True.intro⟩, step101089⟩, True.intro⟩, True.intro⟩, step101090⟩, True.intro⟩, step101091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101092 : Forces 14 118 13 [1,3,10,0,6,0,0,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101093 : Forces 14 118 13 [1,3,10,12,6,0,0,8,11,9,0,5,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step176086 : Forces 14 118 16 [1,3,10,0,6,12,0,8,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176087 : Forces 14 118 16 [1,3,10,15,6,12,0,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182199 : Forces 14 118 17 [1,3,10,0,6,12,15,8,11,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182200 : Forces 14 118 17 [1,3,10,16,6,12,15,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step182201 : Forces 14 118 17 [1,3,10,0,6,12,15,8,11,9,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176088 : Forces 14 118 16 [1,3,10,0,6,12,15,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step182199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176089 : Forces 14 118 16 [1,3,10,0,6,12,0,8,11,9,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step165618 : Forces 14 118 15 [1,3,10,0,6,12,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step176086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176087⟩, True.intro⟩, True.intro⟩, step176088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141578 : Forces 14 118 14 [1,3,10,0,6,12,0,8,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165618
  decide +kernel

theorem step101094 : Forces 14 118 13 [1,3,10,0,6,12,0,8,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141578
  decide +kernel

theorem step101095 : Forces 14 118 13 [1,3,10,0,6,0,12,8,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101096 : Forces 14 118 13 [1,3,10,0,6,0,0,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58942 : Forces 14 118 12 [1,3,10,0,6,0,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step101092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101093⟩, True.intro⟩, step101094⟩, step101095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58943 : Forces 14 118 12 [1,3,10,0,6,0,0,8,0,9,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f18c5162106)] ?_
  decide +kernel

theorem step31855 : Forces 14 118 11 [1,3,10,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58939⟩, True.intro⟩, step58940⟩, step58941⟩, True.intro⟩, step58942⟩, True.intro⟩, step58943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58944 : Forces 14 118 12 [1,3,0,10,6,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58945 : Forces 14 118 12 [1,3,11,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step101097 : Forces 14 118 13 [1,3,0,10,6,11,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101098 : Forces 14 118 13 [1,3,12,10,6,11,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141579 : Forces 14 118 14 [1,3,0,10,6,11,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141580 : Forces 14 118 14 [1,3,13,10,6,11,12,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step141581 : Forces 14 118 14 [1,3,0,10,6,11,12,8,13,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141582 : Forces 14 118 14 [1,3,0,10,6,11,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101099 : Forces 14 118 13 [1,3,0,10,6,11,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141581⟩, True.intro⟩, step141582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101100 : Forces 14 118 13 [1,3,0,10,6,11,0,8,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101101 : Forces 14 118 13 [1,3,0,10,6,11,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step58946 : Forces 14 118 12 [1,3,0,10,6,11,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101099⟩, True.intro⟩, step101100⟩, True.intro⟩, step101101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101102 : Forces 14 118 13 [1,3,0,10,6,0,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101103 : Forces 14 118 13 [1,3,12,10,6,0,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141583 : Forces 14 118 14 [1,3,0,10,6,12,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141584 : Forces 14 118 14 [1,3,13,10,6,12,11,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step141585 : Forces 14 118 14 [1,3,0,10,6,12,11,8,13,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141586 : Forces 14 118 14 [1,3,0,10,6,12,11,8,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101104 : Forces 14 118 13 [1,3,0,10,6,12,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141585⟩, True.intro⟩, step141586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101105 : Forces 14 118 13 [1,3,0,10,6,0,11,8,12,9,0,5,2] [] Required := by
  refine priced 10001 [(108,p 0xd9ab50d5a46ad0549314418834618830c2),(645,p 0xd9ab50d5a45ad04c831439882c518828c2),(322,p 0x6cd5a85ad244831439882c518828c2)] ?_
  decide +kernel

theorem step101106 : Forces 14 118 13 [1,3,0,10,6,0,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58947 : Forces 14 118 12 [1,3,0,10,6,0,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101103⟩, True.intro⟩, True.intro⟩, step101104⟩, True.intro⟩, True.intro⟩, step101105⟩, True.intro⟩, step101106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58948 : Forces 14 118 12 [1,3,0,10,6,0,0,8,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58949 : Forces 14 118 12 [1,3,0,10,6,0,0,8,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31856 : Forces 14 118 11 [1,3,0,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58945⟩, True.intro⟩, True.intro⟩, step58946⟩, step58947⟩, True.intro⟩, step58948⟩, True.intro⟩, step58949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58950 : Forces 14 118 12 [1,3,0,0,6,10,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step101107 : Forces 14 118 13 [1,3,11,0,6,10,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step101108 : Forces 14 118 13 [1,3,11,12,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step141587 : Forces 14 118 14 [1,3,11,0,6,10,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141588 : Forces 14 118 14 [1,3,11,13,6,10,12,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step141589 : Forces 14 118 14 [1,3,11,0,6,10,12,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step141590 : Forces 14 118 14 [1,3,11,0,6,10,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101109 : Forces 14 118 13 [1,3,11,0,6,10,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141589⟩, True.intro⟩, step141590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141591 : Forces 14 118 14 [1,3,11,0,6,10,0,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141592 : Forces 14 118 14 [1,3,11,13,6,10,0,8,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step141593 : Forces 14 118 14 [1,3,11,0,6,10,13,8,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141594 : Forces 14 118 14 [1,3,11,0,6,10,0,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101110 : Forces 14 118 13 [1,3,11,0,6,10,0,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step141591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141592⟩, True.intro⟩, True.intro⟩, step141593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101111 : Forces 14 118 13 [1,3,11,0,6,10,0,8,0,9,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step58951 : Forces 14 118 12 [1,3,11,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101108⟩, True.intro⟩, True.intro⟩, step101109⟩, True.intro⟩, step101110⟩, True.intro⟩, step101111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101112 : Forces 14 118 13 [1,3,0,11,6,10,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101113 : Forces 14 118 13 [1,3,12,11,6,10,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141595 : Forces 14 118 14 [1,3,0,11,6,10,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141596 : Forces 14 118 14 [1,3,13,11,6,10,12,8,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step141597 : Forces 14 118 14 [1,3,0,11,6,10,12,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step141598 : Forces 14 118 14 [1,3,0,11,6,10,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101114 : Forces 14 118 13 [1,3,0,11,6,10,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141597⟩, True.intro⟩, step141598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101115 : Forces 14 118 13 [1,3,0,11,6,10,0,8,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101116 : Forces 14 118 13 [1,3,0,11,6,10,0,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58952 : Forces 14 118 12 [1,3,0,11,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101114⟩, True.intro⟩, step101115⟩, True.intro⟩, step101116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101117 : Forces 14 118 13 [1,3,0,0,6,10,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step101118 : Forces 14 118 13 [1,3,12,0,6,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141599 : Forces 14 118 14 [1,3,0,12,6,10,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141600 : Forces 14 118 14 [1,3,13,12,6,10,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step141601 : Forces 14 118 14 [1,3,0,12,6,10,11,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141602 : Forces 14 118 14 [1,3,0,12,6,10,11,8,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101119 : Forces 14 118 13 [1,3,0,12,6,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141601⟩, True.intro⟩, step141602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101120 : Forces 14 118 13 [1,3,0,0,6,10,11,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step101121 : Forces 14 118 13 [1,3,0,0,6,10,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58953 : Forces 14 118 12 [1,3,0,0,6,10,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101118⟩, step101119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101120⟩, True.intro⟩, step101121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101122 : Forces 14 118 13 [1,3,0,0,6,10,0,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101123 : Forces 14 118 13 [1,3,12,0,6,10,0,8,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101124 : Forces 14 118 13 [1,3,0,12,6,10,0,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step101125 : Forces 14 118 13 [1,3,0,0,6,10,12,8,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101126 : Forces 14 118 13 [1,3,0,0,6,10,0,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58954 : Forces 14 118 12 [1,3,0,0,6,10,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step101122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101123⟩, step101124⟩, True.intro⟩, True.intro⟩, step101125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58955 : Forces 14 118 12 [1,3,0,0,6,10,0,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31857 : Forces 14 118 11 [1,3,0,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58951⟩, step58952⟩, True.intro⟩, True.intro⟩, step58953⟩, True.intro⟩, step58954⟩, True.intro⟩, step58955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58956 : Forces 14 118 12 [1,3,0,0,6,0,10,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step101127 : Forces 14 118 13 [1,3,11,0,6,0,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step101128 : Forces 14 118 13 [1,3,11,12,6,0,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step101129 : Forces 14 118 13 [1,3,11,0,6,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141603 : Forces 14 118 14 [1,3,11,0,6,0,10,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141604 : Forces 14 118 14 [1,3,11,13,6,0,10,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step141605 : Forces 14 118 14 [1,3,11,0,6,13,10,8,12,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141606 : Forces 14 118 14 [1,3,11,0,6,0,10,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101130 : Forces 14 118 13 [1,3,11,0,6,0,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step141603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141604⟩, True.intro⟩, step141605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141607 : Forces 14 118 14 [1,3,11,0,6,0,10,8,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step141608 : Forces 14 118 14 [1,3,11,13,6,0,10,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141609 : Forces 14 118 14 [1,3,11,0,6,13,10,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step141610 : Forces 14 118 14 [1,3,11,0,6,0,10,8,13,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step101131 : Forces 14 118 13 [1,3,11,0,6,0,10,8,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step141607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141608⟩, True.intro⟩, step141609⟩, True.intro⟩, True.intro⟩, step141610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58957 : Forces 14 118 12 [1,3,11,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101128⟩, True.intro⟩, step101129⟩, True.intro⟩, True.intro⟩, step101130⟩, True.intro⟩, step101131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101132 : Forces 14 118 13 [1,3,0,11,6,0,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101133 : Forces 14 118 13 [1,3,12,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step101134 : Forces 14 118 13 [1,3,0,11,6,12,10,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141611 : Forces 14 118 14 [1,3,0,11,6,0,10,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step141612 : Forces 14 118 14 [1,3,13,11,6,0,10,8,12,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step141613 : Forces 14 118 14 [1,3,0,11,6,13,10,8,12,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141614 : Forces 14 118 14 [1,3,0,11,6,0,10,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101135 : Forces 14 118 13 [1,3,0,11,6,0,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step141611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141612⟩, True.intro⟩, True.intro⟩, step141613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101136 : Forces 14 118 13 [1,3,0,11,6,0,10,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58958 : Forces 14 118 12 [1,3,0,11,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101133⟩, True.intro⟩, True.intro⟩, step101134⟩, True.intro⟩, True.intro⟩, step101135⟩, True.intro⟩, step101136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101137 : Forces 14 118 13 [1,3,0,0,6,11,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141615 : Forces 14 118 14 [1,3,12,0,6,11,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141616 : Forces 14 118 14 [1,3,12,13,6,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step141617 : Forces 14 118 14 [1,3,12,0,6,11,10,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141618 : Forces 14 118 14 [1,3,12,0,6,11,10,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step101138 : Forces 14 118 13 [1,3,12,0,6,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step141615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141617⟩, True.intro⟩, step141618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101139 : Forces 14 118 13 [1,3,0,12,6,11,10,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step101140 : Forces 14 118 13 [1,3,0,0,6,11,10,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step101141 : Forces 14 118 13 [1,3,0,0,6,11,10,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step58959 : Forces 14 118 12 [1,3,0,0,6,11,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step101137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101138⟩, step101139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101140⟩, True.intro⟩, step101141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101142 : Forces 14 118 13 [1,3,0,0,6,0,10,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141619 : Forces 14 118 14 [1,3,12,0,6,0,10,8,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141620 : Forces 14 118 14 [1,3,12,13,6,0,10,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step141621 : Forces 14 118 14 [1,3,12,0,6,13,10,8,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141622 : Forces 14 118 14 [1,3,12,0,6,0,10,8,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101143 : Forces 14 118 13 [1,3,12,0,6,0,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step141619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141620⟩, True.intro⟩, step141621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101144 : Forces 14 118 13 [1,3,0,12,6,0,10,8,11,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step101145 : Forces 14 118 13 [1,3,0,0,6,12,10,8,11,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step101146 : Forces 14 118 13 [1,3,0,0,6,0,10,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58960 : Forces 14 118 12 [1,3,0,0,6,0,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step101142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101143⟩, step101144⟩, True.intro⟩, step101145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58961 : Forces 14 118 12 [1,3,0,0,6,0,10,8,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31858 : Forces 14 118 11 [1,3,0,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58957⟩, step58958⟩, True.intro⟩, step58959⟩, True.intro⟩, True.intro⟩, step58960⟩, True.intro⟩, step58961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58962 : Forces 14 118 12 [1,3,0,0,6,0,0,8,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step101147 : Forces 14 118 13 [1,3,11,0,6,0,0,8,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101148 : Forces 14 118 13 [1,3,11,12,6,0,0,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step101149 : Forces 14 118 13 [1,3,11,0,6,12,0,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step141623 : Forces 14 118 14 [1,3,11,0,6,0,12,8,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141624 : Forces 14 118 14 [1,3,11,13,6,0,12,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step141625 : Forces 14 118 14 [1,3,11,0,6,13,12,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step141626 : Forces 14 118 14 [1,3,11,0,6,0,12,8,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101150 : Forces 14 118 13 [1,3,11,0,6,0,12,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step141623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141624⟩, True.intro⟩, step141625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101151 : Forces 14 118 13 [1,3,11,0,6,0,0,8,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58963 : Forces 14 118 12 [1,3,11,0,6,0,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step101147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101148⟩, True.intro⟩, step101149⟩, step101150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58964 : Forces 14 118 12 [1,3,0,11,6,0,0,8,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step101152 : Forces 14 118 13 [1,3,0,0,6,11,0,8,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step141627 : Forces 14 118 14 [1,3,12,0,6,11,0,8,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141628 : Forces 14 118 14 [1,3,12,13,6,11,0,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step165619 : Forces 14 118 15 [1,3,12,0,6,11,13,8,10,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165620 : Forces 14 118 15 [1,3,12,14,6,11,13,8,10,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165621 : Forces 14 118 15 [1,3,12,0,6,11,13,8,10,9,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step141629 : Forces 14 118 14 [1,3,12,0,6,11,13,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step165619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141630 : Forces 14 118 14 [1,3,12,0,6,11,0,8,10,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step101153 : Forces 14 118 13 [1,3,12,0,6,11,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step141627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141628⟩, True.intro⟩, True.intro⟩, step141629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101154 : Forces 14 118 13 [1,3,0,12,6,11,0,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step141631 : Forces 14 118 14 [1,3,0,0,6,11,12,8,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141632 : Forces 14 118 14 [1,3,13,0,6,11,12,8,10,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141633 : Forces 14 118 14 [1,3,0,13,6,11,12,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step141634 : Forces 14 118 14 [1,3,0,0,6,11,12,8,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101155 : Forces 14 118 13 [1,3,0,0,6,11,12,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step141631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141632⟩, step141633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101156 : Forces 14 118 13 [1,3,0,0,6,11,0,8,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58965 : Forces 14 118 12 [1,3,0,0,6,11,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step101152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101153⟩, step101154⟩, True.intro⟩, True.intro⟩, step101155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58966 : Forces 14 118 12 [1,3,0,0,6,0,11,8,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58967 : Forces 14 118 12 [1,3,0,0,6,0,0,8,10,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31859 : Forces 14 118 11 [1,3,0,0,6,0,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step58962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58963⟩, step58964⟩, True.intro⟩, step58965⟩, step58966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58968 : Forces 14 118 12 [1,3,0,0,6,0,0,8,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step58969 : Forces 14 118 12 [1,3,11,0,6,0,0,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step58970 : Forces 14 118 12 [1,3,0,11,6,0,0,8,0,9,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step58971 : Forces 14 118 12 [1,3,0,0,6,11,0,8,0,9,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step58972 : Forces 14 118 12 [1,3,0,0,6,0,11,8,0,9,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step58973 : Forces 14 118 12 [1,3,0,0,6,0,0,8,11,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31860 : Forces 14 118 11 [1,3,0,0,6,0,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step58968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58969⟩, step58970⟩, True.intro⟩, step58971⟩, step58972⟩, True.intro⟩, step58973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17342 : Forces 14 118 10 [1,3,0,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31855⟩, step31856⟩, True.intro⟩, step31857⟩, step31858⟩, True.intro⟩, step31859⟩, True.intro⟩, step31860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31861 : Forces 14 118 11 [1,3,0,0,6,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step31862 : Forces 14 118 11 [1,3,10,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31863 : Forces 14 118 11 [1,3,0,10,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step31864 : Forces 14 118 11 [1,3,0,0,6,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step58974 : Forces 14 118 12 [1,3,0,0,6,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step58975 : Forces 14 118 12 [1,3,11,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step101157 : Forces 14 118 13 [1,3,0,11,6,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101158 : Forces 14 118 13 [1,3,12,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101159 : Forces 14 118 13 [1,3,0,11,6,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141635 : Forces 14 118 14 [1,3,0,11,6,0,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141636 : Forces 14 118 14 [1,3,13,11,6,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141637 : Forces 14 118 14 [1,3,0,11,6,13,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141638 : Forces 14 118 14 [1,3,0,11,6,0,10,8,12,13,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step101160 : Forces 14 118 13 [1,3,0,11,6,0,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step141635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141636⟩, True.intro⟩, True.intro⟩, step141637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141639 : Forces 14 118 14 [1,3,0,11,6,0,10,8,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141640 : Forces 14 118 14 [1,3,13,11,6,0,10,8,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176090 : Forces 14 118 16 [1,3,0,11,6,13,10,8,0,12,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step176091 : Forces 14 118 16 [1,3,15,11,6,13,10,8,0,12,9,5,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step176092 : Forces 14 118 16 [1,3,0,11,6,13,10,8,15,12,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165622 : Forces 14 118 15 [1,3,0,11,6,13,10,8,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step176090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141641 : Forces 14 118 14 [1,3,0,11,6,13,10,8,0,12,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165622
  decide +kernel

theorem step141642 : Forces 14 118 14 [1,3,0,11,6,0,10,8,13,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step101161 : Forces 14 118 13 [1,3,0,11,6,0,10,8,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step141639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141640⟩, True.intro⟩, True.intro⟩, step141641⟩, True.intro⟩, True.intro⟩, step141642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58976 : Forces 14 118 12 [1,3,0,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step101157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101158⟩, True.intro⟩, True.intro⟩, step101159⟩, True.intro⟩, True.intro⟩, step101160⟩, step101161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101162 : Forces 14 118 13 [1,3,0,0,6,11,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step101163 : Forces 14 118 13 [1,3,12,0,6,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101164 : Forces 14 118 13 [1,3,0,12,6,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step141643 : Forces 14 118 14 [1,3,0,0,6,11,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141644 : Forces 14 118 14 [1,3,13,0,6,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141645 : Forces 14 118 14 [1,3,0,13,6,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141646 : Forces 14 118 14 [1,3,0,0,6,11,10,8,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step101165 : Forces 14 118 13 [1,3,0,0,6,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step141643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141644⟩, step141645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101166 : Forces 14 118 13 [1,3,0,0,6,11,10,8,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step58977 : Forces 14 118 12 [1,3,0,0,6,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step101162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101163⟩, step101164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101165⟩, step101166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101167 : Forces 14 118 13 [1,3,0,0,6,0,10,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101168 : Forces 14 118 13 [1,3,12,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101169 : Forces 14 118 13 [1,3,0,12,6,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step101170 : Forces 14 118 13 [1,3,0,0,6,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step101171 : Forces 14 118 13 [1,3,0,0,6,0,10,8,11,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step58978 : Forces 14 118 12 [1,3,0,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step101167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101168⟩, step101169⟩, True.intro⟩, step101170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101172 : Forces 14 118 13 [1,3,0,0,6,0,10,8,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step101173 : Forces 14 118 13 [1,3,12,0,6,0,10,8,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101174 : Forces 14 118 13 [1,3,0,12,6,0,10,8,0,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step101175 : Forces 14 118 13 [1,3,0,0,6,12,10,8,0,11,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step101176 : Forces 14 118 13 [1,3,0,0,6,0,10,8,12,11,9,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step58979 : Forces 14 118 12 [1,3,0,0,6,0,10,8,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step101172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101173⟩, step101174⟩, True.intro⟩, step101175⟩, True.intro⟩, True.intro⟩, step101176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31865 : Forces 14 118 11 [1,3,0,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step58974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58975⟩, step58976⟩, True.intro⟩, step58977⟩, True.intro⟩, True.intro⟩, step58978⟩, step58979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58980 : Forces 14 118 12 [1,3,0,0,6,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step58981 : Forces 14 118 12 [1,3,11,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step101177 : Forces 14 118 13 [1,3,0,11,6,0,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step101178 : Forces 14 118 13 [1,3,12,11,6,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101179 : Forces 14 118 13 [1,3,0,11,6,12,0,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step141647 : Forces 14 118 14 [1,3,0,11,6,0,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141648 : Forces 14 118 14 [1,3,13,11,6,0,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141649 : Forces 14 118 14 [1,3,0,11,6,13,12,8,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141650 : Forces 14 118 14 [1,3,0,11,6,0,12,8,10,13,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step101180 : Forces 14 118 13 [1,3,0,11,6,0,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step141647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141648⟩, True.intro⟩, True.intro⟩, step141649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101181 : Forces 14 118 13 [1,3,0,11,6,0,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step58982 : Forces 14 118 12 [1,3,0,11,6,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step101177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101178⟩, True.intro⟩, True.intro⟩, step101179⟩, step101180⟩, True.intro⟩, True.intro⟩, step101181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101182 : Forces 14 118 13 [1,3,0,0,6,11,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step101183 : Forces 14 118 13 [1,3,12,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101184 : Forces 14 118 13 [1,3,0,12,6,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step141651 : Forces 14 118 14 [1,3,0,0,6,11,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141652 : Forces 14 118 14 [1,3,13,0,6,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141653 : Forces 14 118 14 [1,3,0,13,6,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141654 : Forces 14 118 14 [1,3,0,0,6,11,12,8,10,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step101185 : Forces 14 118 13 [1,3,0,0,6,11,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step141651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141652⟩, step141653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101186 : Forces 14 118 13 [1,3,0,0,6,11,0,8,10,12,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step58983 : Forces 14 118 12 [1,3,0,0,6,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step101182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101183⟩, step101184⟩, True.intro⟩, True.intro⟩, step101185⟩, True.intro⟩, True.intro⟩, step101186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101187 : Forces 14 118 13 [1,3,0,0,6,0,11,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101188 : Forces 14 118 13 [1,3,12,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101189 : Forces 14 118 13 [1,3,0,12,6,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step101190 : Forces 14 118 13 [1,3,0,0,6,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step101191 : Forces 14 118 13 [1,3,0,0,6,0,11,8,10,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step58984 : Forces 14 118 12 [1,3,0,0,6,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step101187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101188⟩, step101189⟩, True.intro⟩, step101190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58985 : Forces 14 118 12 [1,3,0,0,6,0,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step31866 : Forces 14 118 11 [1,3,0,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step58980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58981⟩, step58982⟩, True.intro⟩, step58983⟩, step58984⟩, True.intro⟩, True.intro⟩, step58985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58986 : Forces 14 118 12 [1,3,0,0,6,0,0,8,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step58987 : Forces 14 118 12 [1,3,11,0,6,0,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step101192 : Forces 14 118 13 [1,3,0,11,6,0,0,8,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step101193 : Forces 14 118 13 [1,3,12,11,6,0,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step141655 : Forces 14 118 14 [1,3,0,11,6,12,0,8,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step141656 : Forces 14 118 14 [1,3,13,11,6,12,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176093 : Forces 14 118 16 [1,3,0,11,6,12,13,8,0,10,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step176094 : Forces 14 118 16 [1,3,15,11,6,12,13,8,0,10,9,5,2] [] Required := by
  refine collision 2 4 9 13 26 ?_
  decide +kernel

theorem step176095 : Forces 14 118 16 [1,3,0,11,6,12,13,8,15,10,9,5,2] [] Required := by
  refine collision 4 8 8 12 39 ?_
  decide +kernel

theorem step165623 : Forces 14 118 15 [1,3,0,11,6,12,13,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step176093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141657 : Forces 14 118 14 [1,3,0,11,6,12,13,8,0,10,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165623
  decide +kernel

theorem step141658 : Forces 14 118 14 [1,3,0,11,6,12,0,8,13,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step101194 : Forces 14 118 13 [1,3,0,11,6,12,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step141655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141657⟩, True.intro⟩, step141658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141659 : Forces 14 118 14 [1,3,0,11,6,0,12,8,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141660 : Forces 14 118 14 [1,3,13,11,6,0,12,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141661 : Forces 14 118 14 [1,3,0,11,6,13,12,8,0,10,9,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step141662 : Forces 14 118 14 [1,3,0,11,6,0,12,8,13,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step101195 : Forces 14 118 13 [1,3,0,11,6,0,12,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step141659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141660⟩, True.intro⟩, True.intro⟩, step141661⟩, True.intro⟩, True.intro⟩, step141662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101196 : Forces 14 118 13 [1,3,0,11,6,0,0,8,12,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step58988 : Forces 14 118 12 [1,3,0,11,6,0,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step101192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101193⟩, True.intro⟩, True.intro⟩, step101194⟩, step101195⟩, True.intro⟩, step101196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101197 : Forces 14 118 13 [1,3,0,0,6,11,0,8,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step101198 : Forces 14 118 13 [1,3,12,0,6,11,0,8,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step141663 : Forces 14 118 14 [1,3,0,12,6,11,0,8,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step141664 : Forces 14 118 14 [1,3,13,12,6,11,0,8,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141665 : Forces 14 118 14 [1,3,0,12,6,11,13,8,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step141666 : Forces 14 118 14 [1,3,0,12,6,11,0,8,13,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step101199 : Forces 14 118 13 [1,3,0,12,6,11,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step141663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141665⟩, True.intro⟩, step141666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101200 : Forces 14 118 13 [1,3,0,0,6,11,12,8,0,10,9,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step101201 : Forces 14 118 13 [1,3,0,0,6,11,0,8,12,10,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step58989 : Forces 14 118 12 [1,3,0,0,6,11,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step101197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101198⟩, step101199⟩, True.intro⟩, True.intro⟩, step101200⟩, True.intro⟩, step101201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58990 : Forces 14 118 12 [1,3,0,0,6,0,11,8,0,10,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step58991 : Forces 14 118 12 [1,3,0,0,6,0,0,8,11,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31867 : Forces 14 118 11 [1,3,0,0,6,0,0,8,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step58986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58987⟩, step58988⟩, True.intro⟩, step58989⟩, step58990⟩, True.intro⟩, step58991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17343 : Forces 14 118 10 [1,3,0,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step31861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31862⟩, step31863⟩, True.intro⟩, step31864⟩, step31865⟩, True.intro⟩, step31866⟩, step31867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17344 : Forces 14 118 10 [1,3,0,0,6,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
