import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10878 : Forces 14 118 9 [1,0,6,0,4,0,0,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38111 : Forces 14 118 11 [1,8,6,0,4,0,0,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step38112 : Forces 14 118 11 [1,8,6,10,4,0,0,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step38113 : Forces 14 118 11 [1,8,6,0,4,10,0,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step72084 : Forces 14 118 12 [1,8,6,0,4,0,10,7,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72085 : Forces 14 118 12 [1,8,6,11,4,0,10,7,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step72086 : Forces 14 118 12 [1,8,6,0,4,11,10,7,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119140 : Forces 14 118 13 [1,8,6,0,4,0,10,7,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119141 : Forces 14 118 13 [1,8,6,12,4,0,10,7,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step153407 : Forces 14 118 14 [1,8,6,0,4,12,10,7,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153408 : Forces 14 118 14 [1,8,6,13,4,12,10,7,11,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step186803 : Forces 14 118 20 [1,8,6,0,4,12,10,7,11,13,0,3,2] [19] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186804 : Forces 14 118 20 [1,8,6,19,4,12,10,7,11,13,0,3,2] [] Required := by
  refine collision 2 6 6 10 41 ?_
  decide +kernel

theorem step186805 : Forces 14 118 20 [1,8,6,0,4,12,10,7,11,13,19,3,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step186602 : Forces 14 118 19 [1,8,6,0,4,12,10,7,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step186803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185958 : Forces 14 118 18 [1,8,6,0,4,12,10,7,11,13,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186602
  decide +kernel

theorem step183940 : Forces 14 118 17 [1,8,6,0,4,12,10,7,11,13,0,3,2] [] Required := by
  refine advance 6 8 ?_ step185958
  decide +kernel

theorem step178894 : Forces 14 118 16 [1,8,6,0,4,12,10,7,11,13,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183940
  decide +kernel

theorem step170068 : Forces 14 118 15 [1,8,6,0,4,12,10,7,11,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178894
  decide +kernel

theorem step153409 : Forces 14 118 14 [1,8,6,0,4,12,10,7,11,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170068
  decide +kernel

theorem step153410 : Forces 14 118 14 [1,8,6,0,4,12,10,7,11,0,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step119142 : Forces 14 118 13 [1,8,6,0,4,12,10,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step153407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153409⟩, step153410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153411 : Forces 14 118 14 [1,8,6,0,4,0,10,7,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153412 : Forces 14 118 14 [1,8,6,13,4,0,10,7,11,12,0,3,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step153413 : Forces 14 118 14 [1,8,6,0,4,13,10,7,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153414 : Forces 14 118 14 [1,8,6,0,4,0,10,7,11,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step119143 : Forces 14 118 13 [1,8,6,0,4,0,10,7,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step153411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153412⟩, True.intro⟩, step153413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119144 : Forces 14 118 13 [1,8,6,0,4,0,10,7,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72087 : Forces 14 118 12 [1,8,6,0,4,0,10,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119141⟩, True.intro⟩, step119142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119143⟩, step119144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119145 : Forces 14 118 13 [1,8,6,0,4,0,10,7,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119146 : Forces 14 118 13 [1,8,6,12,4,0,10,7,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step153415 : Forces 14 118 14 [1,8,6,0,4,12,10,7,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153416 : Forces 14 118 14 [1,8,6,13,4,12,10,7,0,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step186603 : Forces 14 118 19 [1,8,6,0,4,12,10,7,13,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186604 : Forces 14 118 19 [1,8,6,18,4,12,10,7,13,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step186605 : Forces 14 118 19 [1,8,6,0,4,12,10,7,13,11,18,3,2] [] Required := by
  refine collision 5 8 9 11 29 ?_
  decide +kernel

theorem step185959 : Forces 14 118 18 [1,8,6,0,4,12,10,7,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step186603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183941 : Forces 14 118 17 [1,8,6,0,4,12,10,7,13,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step185959
  decide +kernel

theorem step178895 : Forces 14 118 16 [1,8,6,0,4,12,10,7,13,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183941
  decide +kernel

theorem step170069 : Forces 14 118 15 [1,8,6,0,4,12,10,7,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178895
  decide +kernel

theorem step153417 : Forces 14 118 14 [1,8,6,0,4,12,10,7,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170069
  decide +kernel

theorem step153418 : Forces 14 118 14 [1,8,6,0,4,12,10,7,0,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119147 : Forces 14 118 13 [1,8,6,0,4,12,10,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153417⟩, True.intro⟩, step153418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153419 : Forces 14 118 14 [1,8,6,0,4,0,10,7,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153420 : Forces 14 118 14 [1,8,6,13,4,0,10,7,12,11,0,3,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step153421 : Forces 14 118 14 [1,8,6,0,4,13,10,7,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153422 : Forces 14 118 14 [1,8,6,0,4,0,10,7,12,11,13,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step119148 : Forces 14 118 13 [1,8,6,0,4,0,10,7,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step153419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153420⟩, True.intro⟩, step153421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119149 : Forces 14 118 13 [1,8,6,0,4,0,10,7,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72088 : Forces 14 118 12 [1,8,6,0,4,0,10,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119146⟩, True.intro⟩, step119147⟩, True.intro⟩, True.intro⟩, step119148⟩, True.intro⟩, step119149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72089 : Forces 14 118 12 [1,8,6,0,4,0,10,7,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38114 : Forces 14 118 11 [1,8,6,0,4,0,10,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72085⟩, True.intro⟩, step72086⟩, True.intro⟩, True.intro⟩, step72087⟩, step72088⟩, step72089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72090 : Forces 14 118 12 [1,8,6,0,4,0,0,7,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step72091 : Forces 14 118 12 [1,8,6,11,4,0,0,7,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step72092 : Forces 14 118 12 [1,8,6,0,4,11,0,7,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119150 : Forces 14 118 13 [1,8,6,0,4,0,11,7,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119151 : Forces 14 118 13 [1,8,6,12,4,0,11,7,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step153423 : Forces 14 118 14 [1,8,6,0,4,12,11,7,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153424 : Forces 14 118 14 [1,8,6,13,4,12,11,7,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step153425 : Forces 14 118 14 [1,8,6,0,4,12,11,7,10,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153426 : Forces 14 118 14 [1,8,6,0,4,12,11,7,10,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119152 : Forces 14 118 13 [1,8,6,0,4,12,11,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step153423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153425⟩, step153426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153427 : Forces 14 118 14 [1,8,6,0,4,0,11,7,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153428 : Forces 14 118 14 [1,8,6,13,4,0,11,7,10,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step153429 : Forces 14 118 14 [1,8,6,0,4,13,11,7,10,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step153430 : Forces 14 118 14 [1,8,6,0,4,0,11,7,10,12,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119153 : Forces 14 118 13 [1,8,6,0,4,0,11,7,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step153427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153428⟩, True.intro⟩, step153429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119154 : Forces 14 118 13 [1,8,6,0,4,0,11,7,10,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step72093 : Forces 14 118 12 [1,8,6,0,4,0,11,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119151⟩, True.intro⟩, step119152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119153⟩, step119154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72094 : Forces 14 118 12 [1,8,6,0,4,0,0,7,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step72095 : Forces 14 118 12 [1,8,6,0,4,0,0,7,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38115 : Forces 14 118 11 [1,8,6,0,4,0,0,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72091⟩, True.intro⟩, step72092⟩, step72093⟩, True.intro⟩, True.intro⟩, step72094⟩, step72095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72096 : Forces 14 118 12 [1,8,6,0,4,0,0,7,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72097 : Forces 14 118 12 [1,8,6,11,4,0,0,7,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step72098 : Forces 14 118 12 [1,8,6,0,4,11,0,7,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119155 : Forces 14 118 13 [1,8,6,0,4,0,11,7,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119156 : Forces 14 118 13 [1,8,6,12,4,0,11,7,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step153431 : Forces 14 118 14 [1,8,6,0,4,12,11,7,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153432 : Forces 14 118 14 [1,8,6,13,4,12,11,7,0,10,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step153433 : Forces 14 118 14 [1,8,6,0,4,12,11,7,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153434 : Forces 14 118 14 [1,8,6,0,4,12,11,7,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119157 : Forces 14 118 13 [1,8,6,0,4,12,11,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step153431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153433⟩, True.intro⟩, step153434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153435 : Forces 14 118 14 [1,8,6,0,4,0,11,7,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153436 : Forces 14 118 14 [1,8,6,13,4,0,11,7,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step183942 : Forces 14 118 17 [1,8,6,0,4,13,11,7,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183943 : Forces 14 118 17 [1,8,6,16,4,13,11,7,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step183944 : Forces 14 118 17 [1,8,6,0,4,13,11,7,12,10,16,3,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step178896 : Forces 14 118 16 [1,8,6,0,4,13,11,7,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step183942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170070 : Forces 14 118 15 [1,8,6,0,4,13,11,7,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178896
  decide +kernel

theorem step153437 : Forces 14 118 14 [1,8,6,0,4,13,11,7,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170070
  decide +kernel

theorem step153438 : Forces 14 118 14 [1,8,6,0,4,0,11,7,12,10,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119158 : Forces 14 118 13 [1,8,6,0,4,0,11,7,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153436⟩, True.intro⟩, step153437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119159 : Forces 14 118 13 [1,8,6,0,4,0,11,7,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72099 : Forces 14 118 12 [1,8,6,0,4,0,11,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119156⟩, True.intro⟩, step119157⟩, True.intro⟩, True.intro⟩, step119158⟩, True.intro⟩, step119159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119160 : Forces 14 118 13 [1,8,6,0,4,0,0,7,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step119161 : Forces 14 118 13 [1,8,6,12,4,0,0,7,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step153439 : Forces 14 118 14 [1,8,6,0,4,12,0,7,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153440 : Forces 14 118 14 [1,8,6,13,4,12,0,7,11,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step185960 : Forces 14 118 18 [1,8,6,0,4,12,13,7,11,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185961 : Forces 14 118 18 [1,8,6,17,4,12,13,7,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185962 : Forces 14 118 18 [1,8,6,0,4,12,13,7,11,10,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step183945 : Forces 14 118 17 [1,8,6,0,4,12,13,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step185960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178897 : Forces 14 118 16 [1,8,6,0,4,12,13,7,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183945
  decide +kernel

theorem step170071 : Forces 14 118 15 [1,8,6,0,4,12,13,7,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178897
  decide +kernel

theorem step153441 : Forces 14 118 14 [1,8,6,0,4,12,13,7,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170071
  decide +kernel

theorem step153442 : Forces 14 118 14 [1,8,6,0,4,12,0,7,11,10,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step119162 : Forces 14 118 13 [1,8,6,0,4,12,0,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153440⟩, True.intro⟩, True.intro⟩, step153441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153443 : Forces 14 118 14 [1,8,6,0,4,0,12,7,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153444 : Forces 14 118 14 [1,8,6,13,4,0,12,7,11,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step183946 : Forces 14 118 17 [1,8,6,0,4,13,12,7,11,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183947 : Forces 14 118 17 [1,8,6,16,4,13,12,7,11,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step183948 : Forces 14 118 17 [1,8,6,0,4,13,12,7,11,10,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178898 : Forces 14 118 16 [1,8,6,0,4,13,12,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step183946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170072 : Forces 14 118 15 [1,8,6,0,4,13,12,7,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178898
  decide +kernel

theorem step153445 : Forces 14 118 14 [1,8,6,0,4,13,12,7,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170072
  decide +kernel

theorem step153446 : Forces 14 118 14 [1,8,6,0,4,0,12,7,11,10,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step119163 : Forces 14 118 13 [1,8,6,0,4,0,12,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153444⟩, True.intro⟩, step153445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119164 : Forces 14 118 13 [1,8,6,0,4,0,0,7,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72100 : Forces 14 118 12 [1,8,6,0,4,0,0,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119161⟩, True.intro⟩, step119162⟩, step119163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72101 : Forces 14 118 12 [1,8,6,0,4,0,0,7,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38116 : Forces 14 118 11 [1,8,6,0,4,0,0,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72097⟩, True.intro⟩, step72098⟩, step72099⟩, True.intro⟩, step72100⟩, True.intro⟩, step72101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38117 : Forces 14 118 11 [1,8,6,0,4,0,0,7,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20480 : Forces 14 118 10 [1,8,6,0,4,0,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38112⟩, True.intro⟩, step38113⟩, step38114⟩, True.intro⟩, step38115⟩, step38116⟩, step38117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10879 : Forces 14 118 9 [1,8,6,0,4,0,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20480
  decide +kernel

theorem step10880 : Forces 14 118 9 [1,0,6,8,4,0,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20481 : Forces 14 118 10 [1,0,6,0,4,8,0,7,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72102 : Forces 14 118 12 [1,9,6,0,4,8,0,7,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step72103 : Forces 14 118 12 [1,9,6,11,4,8,0,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72104 : Forces 14 118 12 [1,9,6,0,4,8,11,7,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x36db65a50292712930949488e41862083102),(5,p 0x6d54c94a02908),(3,p 0x2a4a52),(6,p 0x5294)] ?_
  decide +kernel

theorem step72105 : Forces 14 118 12 [1,9,6,0,4,8,0,7,11,0,0,3,2] [] Required := by
  refine priced 10005 [(333,p 0x36d9aa48d520a94730a39488e41862083102),(334,p 0x36d9aa48d520a92730939488e41862083102),(666,p 0x6ca52839ce)] ?_
  decide +kernel

theorem step153447 : Forces 14 118 14 [1,9,6,0,4,8,0,7,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153448 : Forces 14 118 14 [1,9,6,13,4,8,0,7,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step170073 : Forces 14 118 15 [1,9,6,0,4,8,13,7,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170074 : Forces 14 118 15 [1,9,6,14,4,8,13,7,0,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step170075 : Forces 14 118 15 [1,9,6,0,4,8,13,7,14,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step170076 : Forces 14 118 15 [1,9,6,0,4,8,13,7,0,11,14,3,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step153449 : Forces 14 118 14 [1,9,6,0,4,8,13,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step170073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170075⟩, True.intro⟩, step170076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153450 : Forces 14 118 14 [1,9,6,0,4,8,0,7,13,11,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step153451 : Forces 14 118 14 [1,9,6,0,4,8,0,7,0,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step119165 : Forces 14 118 13 [1,9,6,0,4,8,0,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153448⟩, True.intro⟩, True.intro⟩, step153449⟩, True.intro⟩, step153450⟩, True.intro⟩, step153451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72106 : Forces 14 118 12 [1,9,6,0,4,8,0,7,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step119165
  decide +kernel

theorem step72107 : Forces 14 118 12 [1,9,6,0,4,8,0,7,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38118 : Forces 14 118 11 [1,9,6,0,4,8,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72103⟩, True.intro⟩, True.intro⟩, step72104⟩, True.intro⟩, step72105⟩, step72106⟩, step72107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20482 : Forces 14 118 10 [1,9,6,0,4,8,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38118
  decide +kernel

theorem step20483 : Forces 14 118 10 [1,0,6,9,4,8,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20484 : Forces 14 118 10 [1,0,6,0,4,8,9,7,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20485 : Forces 14 118 10 [1,0,6,0,4,8,0,7,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step20486 : Forces 14 118 10 [1,0,6,0,4,8,0,7,0,9,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20487 : Forces 14 118 10 [1,0,6,0,4,8,0,7,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10881 : Forces 14 118 9 [1,0,6,0,4,8,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20482⟩, True.intro⟩, step20483⟩, True.intro⟩, True.intro⟩, step20484⟩, True.intro⟩, step20485⟩, step20486⟩, step20487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20488 : Forces 14 118 10 [1,0,6,0,4,0,8,7,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20489 : Forces 14 118 10 [1,9,6,0,4,0,8,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step20490 : Forces 14 118 10 [1,0,6,9,4,0,8,7,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step20491 : Forces 14 118 10 [1,0,6,0,4,9,8,7,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20492 : Forces 14 118 10 [1,0,6,0,4,0,8,7,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20493 : Forces 14 118 10 [1,0,6,0,4,0,8,7,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20494 : Forces 14 118 10 [1,0,6,0,4,0,8,7,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940949c88e628b14830e1882),(1,p 0x2ea92940949c78c628b14830e1882)] ?_
  decide +kernel

theorem step10882 : Forces 14 118 9 [1,0,6,0,4,0,8,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20489⟩, True.intro⟩, step20490⟩, True.intro⟩, step20491⟩, True.intro⟩, True.intro⟩, step20492⟩, step20493⟩, step20494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10883 : Forces 14 118 9 [1,0,6,0,4,0,0,7,8,0,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xdb66a9231482a992628f1883162882),(425,p 0xdb66a922d482a992628f1883162882),(213,p 0xdb66a922d482a992628d1883162882),(213,p 0x1b294a2268c628b10830e1882),(213,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step20495 : Forces 14 118 10 [1,0,6,0,4,0,0,7,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72108 : Forces 14 118 12 [1,9,6,0,4,0,0,7,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72109 : Forces 14 118 12 [1,9,6,11,4,0,0,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72110 : Forces 14 118 12 [1,9,6,0,4,11,0,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119166 : Forces 14 118 13 [1,9,6,0,4,0,11,7,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119167 : Forces 14 118 13 [1,9,6,12,4,0,11,7,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step119168 : Forces 14 118 13 [1,9,6,0,4,12,11,7,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step119169 : Forces 14 118 13 [1,9,6,0,4,0,11,7,12,8,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119170 : Forces 14 118 13 [1,9,6,0,4,0,11,7,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72111 : Forces 14 118 12 [1,9,6,0,4,0,11,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step119166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119167⟩, True.intro⟩, step119168⟩, True.intro⟩, True.intro⟩, step119169⟩, True.intro⟩, step119170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72112 : Forces 14 118 12 [1,9,6,0,4,0,0,7,11,8,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step72113 : Forces 14 118 12 [1,9,6,0,4,0,0,7,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38119 : Forces 14 118 11 [1,9,6,0,4,0,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step72108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72109⟩, True.intro⟩, step72110⟩, step72111⟩, True.intro⟩, step72112⟩, True.intro⟩, step72113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20496 : Forces 14 118 10 [1,9,6,0,4,0,0,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38119
  decide +kernel

theorem step20497 : Forces 14 118 10 [1,0,6,9,4,0,0,7,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20498 : Forces 14 118 10 [1,0,6,0,4,9,0,7,0,8,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20499 : Forces 14 118 10 [1,0,6,0,4,0,9,7,0,8,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20500 : Forces 14 118 10 [1,0,6,0,4,0,0,7,9,8,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20501 : Forces 14 118 10 [1,0,6,0,4,0,0,7,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step10884 : Forces 14 118 9 [1,0,6,0,4,0,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20496⟩, True.intro⟩, step20497⟩, True.intro⟩, step20498⟩, step20499⟩, True.intro⟩, step20500⟩, True.intro⟩, step20501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10885 : Forces 14 118 9 [1,0,6,0,4,0,0,7,0,0,8,3,2] [] Required := by
  refine priced 10001 [(458,p 0x6db35282a992628f1883162882),(35,p 0x6db2d2826890628d1483162882),(246,p 0x6d525282278e628b14830e1882),(1198,p 0x5d325282278c628b10830e1882),(70,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step4642 : Forces 14 118 8 [1,0,6,0,4,0,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10879⟩, True.intro⟩, step10880⟩, True.intro⟩, step10881⟩, step10882⟩, True.intro⟩, step10883⟩, step10884⟩, step10885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10886 : Forces 14 118 9 [1,0,6,0,4,0,0,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f1883162882),(2,p 0x1b6ca524aa688e628d1083122082),(2,p 0x1b294a2689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38120 : Forces 14 118 11 [1,8,6,0,4,0,0,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step38121 : Forces 14 118 11 [1,8,6,10,4,0,0,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step38122 : Forces 14 118 11 [1,8,6,0,4,10,0,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step72114 : Forces 14 118 12 [1,8,6,0,4,0,10,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72115 : Forces 14 118 12 [1,8,6,11,4,0,10,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step72116 : Forces 14 118 12 [1,8,6,0,4,11,10,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119171 : Forces 14 118 13 [1,8,6,0,4,0,10,11,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119172 : Forces 14 118 13 [1,8,6,12,4,0,10,11,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step119173 : Forces 14 118 13 [1,8,6,0,4,12,10,11,7,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step119174 : Forces 14 118 13 [1,8,6,0,4,0,10,11,7,12,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119175 : Forces 14 118 13 [1,8,6,0,4,0,10,11,7,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72117 : Forces 14 118 12 [1,8,6,0,4,0,10,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step119171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119172⟩, True.intro⟩, step119173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119174⟩, step119175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119176 : Forces 14 118 13 [1,8,6,0,4,0,10,0,7,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119177 : Forces 14 118 13 [1,8,6,12,4,0,10,0,7,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step153452 : Forces 14 118 14 [1,8,6,0,4,12,10,0,7,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153453 : Forces 14 118 14 [1,8,6,13,4,12,10,0,7,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step153454 : Forces 14 118 14 [1,8,6,0,4,12,10,13,7,11,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab48b5a078c41852082902),(217,p 0xd5ac2108)] ?_
  decide +kernel

theorem step153455 : Forces 14 118 14 [1,8,6,0,4,12,10,0,7,11,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119178 : Forces 14 118 13 [1,8,6,0,4,12,10,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step153452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153454⟩, True.intro⟩, True.intro⟩, step153455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119179 : Forces 14 118 13 [1,8,6,0,4,0,10,12,7,11,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119180 : Forces 14 118 13 [1,8,6,0,4,0,10,0,7,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72118 : Forces 14 118 12 [1,8,6,0,4,0,10,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step119176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119177⟩, True.intro⟩, step119178⟩, True.intro⟩, step119179⟩, True.intro⟩, True.intro⟩, step119180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72119 : Forces 14 118 12 [1,8,6,0,4,0,10,0,7,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38123 : Forces 14 118 11 [1,8,6,0,4,0,10,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step72114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72115⟩, True.intro⟩, step72116⟩, True.intro⟩, step72117⟩, True.intro⟩, step72118⟩, step72119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72120 : Forces 14 118 12 [1,8,6,0,4,0,0,10,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step72121 : Forces 14 118 12 [1,8,6,11,4,0,0,10,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step72122 : Forces 14 118 12 [1,8,6,0,4,11,0,10,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119181 : Forces 14 118 13 [1,8,6,0,4,0,11,10,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119182 : Forces 14 118 13 [1,8,6,12,4,0,11,10,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step153456 : Forces 14 118 14 [1,8,6,0,4,12,11,10,7,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153457 : Forces 14 118 14 [1,8,6,13,4,12,11,10,7,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step153458 : Forces 14 118 14 [1,8,6,0,4,12,11,10,7,13,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab48b5a078c41852082902),(217,p 0xd5ac2108)] ?_
  decide +kernel

theorem step153459 : Forces 14 118 14 [1,8,6,0,4,12,11,10,7,0,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119183 : Forces 14 118 13 [1,8,6,0,4,12,11,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step153456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153458⟩, step153459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119184 : Forces 14 118 13 [1,8,6,0,4,0,11,10,7,12,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119185 : Forces 14 118 13 [1,8,6,0,4,0,11,10,7,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step72123 : Forces 14 118 12 [1,8,6,0,4,0,11,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step119181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119182⟩, True.intro⟩, step119183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119184⟩, step119185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72124 : Forces 14 118 12 [1,8,6,0,4,0,0,10,7,11,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step72125 : Forces 14 118 12 [1,8,6,0,4,0,0,10,7,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38124 : Forces 14 118 11 [1,8,6,0,4,0,0,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step72120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72121⟩, True.intro⟩, step72122⟩, step72123⟩, True.intro⟩, True.intro⟩, step72124⟩, step72125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38125 : Forces 14 118 11 [1,8,6,0,4,0,0,0,7,10,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad25d54c931468c41852082902),(3,p 0x6cd5a86ad25554c831468c41852082902),(1,p 0x356b2279a318a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step38126 : Forces 14 118 11 [1,8,6,0,4,0,0,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20502 : Forces 14 118 10 [1,8,6,0,4,0,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step38120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38121⟩, True.intro⟩, step38122⟩, step38123⟩, step38124⟩, True.intro⟩, step38125⟩, step38126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10887 : Forces 14 118 9 [1,8,6,0,4,0,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20502
  decide +kernel

theorem step10888 : Forces 14 118 9 [1,0,6,8,4,0,0,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398818c3162882),(2,p 0x6db29492a9a2398a18c4122082),(2,p 0xd94a51344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10889 : Forces 14 118 9 [1,0,6,0,4,8,0,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step20503 : Forces 14 118 10 [1,0,6,0,4,0,8,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72126 : Forces 14 118 12 [1,9,6,0,4,0,8,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72127 : Forces 14 118 12 [1,9,6,11,4,0,8,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72128 : Forces 14 118 12 [1,9,6,0,4,11,8,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119186 : Forces 14 118 13 [1,9,6,0,4,0,8,11,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119187 : Forces 14 118 13 [1,9,6,12,4,0,8,11,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step119188 : Forces 14 118 13 [1,9,6,0,4,12,8,11,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step119189 : Forces 14 118 13 [1,9,6,0,4,0,8,11,7,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119190 : Forces 14 118 13 [1,9,6,0,4,0,8,11,7,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72129 : Forces 14 118 12 [1,9,6,0,4,0,8,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step119186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119187⟩, True.intro⟩, step119188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119189⟩, step119190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72130 : Forces 14 118 12 [1,9,6,0,4,0,8,0,7,11,0,3,2] [] Required := by
  refine priced 10000 [(678,p 0x366ad435692e520e4c931478c41852082902),(169,p 0x366ad435692e520e4c831478c41852082902),(170,p 0xd9ab50d5a4a92838f1cc5162906)] ?_
  decide +kernel

theorem step72131 : Forces 14 118 12 [1,9,6,0,4,0,8,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38127 : Forces 14 118 11 [1,9,6,0,4,0,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step72126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72127⟩, True.intro⟩, step72128⟩, True.intro⟩, step72129⟩, True.intro⟩, step72130⟩, step72131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20504 : Forces 14 118 10 [1,9,6,0,4,0,8,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38127
  decide +kernel

theorem step20505 : Forces 14 118 10 [1,0,6,9,4,0,8,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20506 : Forces 14 118 10 [1,0,6,0,4,9,8,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20507 : Forces 14 118 10 [1,0,6,0,4,0,8,9,7,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20508 : Forces 14 118 10 [1,0,6,0,4,0,8,0,7,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20509 : Forces 14 118 10 [1,0,6,0,4,0,8,0,7,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step10890 : Forces 14 118 9 [1,0,6,0,4,0,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step20503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20504⟩, True.intro⟩, step20505⟩, True.intro⟩, step20506⟩, True.intro⟩, step20507⟩, True.intro⟩, step20508⟩, step20509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10891 : Forces 14 118 9 [1,0,6,0,4,0,0,8,7,0,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xdb66a9231482a992628f1883162882),(425,p 0xdb66a922d482a992628f1883162882),(213,p 0xdb66a922d482a992628d1883162882),(213,p 0x1b294a2268c628b10830e1882),(213,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step10892 : Forces 14 118 9 [1,0,6,0,4,0,0,0,7,8,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step10893 : Forces 14 118 9 [1,0,6,0,4,0,0,0,7,0,8,3,2] [] Required := by
  refine priced 10000 [(185,p 0x6cd524daa992628f1883162882),(648,p 0x6cd524aa6990628d1883162882),(139,p 0x6cb5249a678e628b14830e1882),(232,p 0x64a5249a678e628b14830e1882),(648,p 0x44f18c60a1082),(278,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step4643 : Forces 14 118 8 [1,0,6,0,4,0,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10887⟩, True.intro⟩, step10888⟩, True.intro⟩, step10889⟩, step10890⟩, step10891⟩, True.intro⟩, step10892⟩, step10893⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
