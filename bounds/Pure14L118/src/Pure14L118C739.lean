import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10572 : Forces 14 118 9 [1,0,4,0,6,0,0,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37138 : Forces 14 118 11 [1,8,4,0,6,0,0,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step37139 : Forces 14 118 11 [1,8,4,10,6,0,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step37140 : Forces 14 118 11 [1,8,4,0,6,10,0,7,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db5ca4a0990730839468c41852082902),(3,p 0x175494a439ce)] ?_
  decide +kernel

theorem step70056 : Forces 14 118 12 [1,8,4,0,6,0,10,7,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step70057 : Forces 14 118 12 [1,8,4,11,6,0,10,7,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step70058 : Forces 14 118 12 [1,8,4,0,6,11,10,7,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step169167 : Forces 14 118 15 [1,8,4,0,6,0,10,7,11,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169168 : Forces 14 118 15 [1,8,4,14,6,0,10,7,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step178186 : Forces 14 118 16 [1,8,4,0,6,14,10,7,11,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178187 : Forces 14 118 16 [1,8,4,15,6,14,10,7,11,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step183631 : Forces 14 118 17 [1,8,4,0,6,14,10,7,11,15,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183632 : Forces 14 118 17 [1,8,4,16,6,14,10,7,11,15,0,3,2] [] Required := by
  refine collision 2 5 8 10 26 ?_
  decide +kernel

theorem step183633 : Forces 14 118 17 [1,8,4,0,6,14,10,7,11,15,16,3,2] [] Required := by
  refine collision 5 8 9 11 31 ?_
  decide +kernel

theorem step178188 : Forces 14 118 16 [1,8,4,0,6,14,10,7,11,15,0,3,2] [] Required := by
  refine splitGap ?_ step183631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178189 : Forces 14 118 16 [1,8,4,0,6,14,10,7,11,0,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169169 : Forces 14 118 15 [1,8,4,0,6,14,10,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step178186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178188⟩, step178189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178190 : Forces 14 118 16 [1,8,4,0,6,0,10,7,11,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178191 : Forces 14 118 16 [1,8,4,15,6,0,10,7,11,14,0,3,2] [] Required := by
  refine collision 2 5 8 10 25 ?_
  decide +kernel

theorem step178192 : Forces 14 118 16 [1,8,4,0,6,15,10,7,11,14,0,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step178193 : Forces 14 118 16 [1,8,4,0,6,0,10,7,11,14,15,3,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step169170 : Forces 14 118 15 [1,8,4,0,6,0,10,7,11,14,0,3,2] [] Required := by
  refine splitGap ?_ step178190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178191⟩, True.intro⟩, step178192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169171 : Forces 14 118 15 [1,8,4,0,6,0,10,7,11,0,14,3,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step151903 : Forces 14 118 14 [1,8,4,0,6,0,10,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step169167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169168⟩, True.intro⟩, step169169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169170⟩, step169171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116528 : Forces 14 118 13 [1,8,4,0,6,0,10,7,11,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151903
  decide +kernel

theorem step70059 : Forces 14 118 12 [1,8,4,0,6,0,10,7,11,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116528
  decide +kernel

theorem step70060 : Forces 14 118 12 [1,8,4,0,6,0,10,7,0,11,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70061 : Forces 14 118 12 [1,8,4,0,6,0,10,7,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step37141 : Forces 14 118 11 [1,8,4,0,6,0,10,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70057⟩, True.intro⟩, step70058⟩, True.intro⟩, True.intro⟩, step70059⟩, step70060⟩, step70061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70062 : Forces 14 118 12 [1,8,4,0,6,0,0,7,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step70063 : Forces 14 118 12 [1,8,4,11,6,0,0,7,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step70064 : Forces 14 118 12 [1,8,4,0,6,11,0,7,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step169172 : Forces 14 118 15 [1,8,4,0,6,0,11,7,10,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169173 : Forces 14 118 15 [1,8,4,14,6,0,11,7,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step178194 : Forces 14 118 16 [1,8,4,0,6,14,11,7,10,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178195 : Forces 14 118 16 [1,8,4,15,6,14,11,7,10,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step178196 : Forces 14 118 16 [1,8,4,0,6,14,11,7,10,15,0,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step178197 : Forces 14 118 16 [1,8,4,0,6,14,11,7,10,0,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169174 : Forces 14 118 15 [1,8,4,0,6,14,11,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step178194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178196⟩, step178197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178198 : Forces 14 118 16 [1,8,4,0,6,0,11,7,10,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178199 : Forces 14 118 16 [1,8,4,15,6,0,11,7,10,14,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step183634 : Forces 14 118 17 [1,8,4,0,6,15,11,7,10,14,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183635 : Forces 14 118 17 [1,8,4,16,6,15,11,7,10,14,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step183636 : Forces 14 118 17 [1,8,4,0,6,15,11,7,10,14,16,3,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step178200 : Forces 14 118 16 [1,8,4,0,6,15,11,7,10,14,0,3,2] [] Required := by
  refine splitGap ?_ step183634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178201 : Forces 14 118 16 [1,8,4,0,6,0,11,7,10,14,15,3,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step169175 : Forces 14 118 15 [1,8,4,0,6,0,11,7,10,14,0,3,2] [] Required := by
  refine splitGap ?_ step178198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178199⟩, True.intro⟩, step178200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169176 : Forces 14 118 15 [1,8,4,0,6,0,11,7,10,0,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step151904 : Forces 14 118 14 [1,8,4,0,6,0,11,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step169172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169173⟩, True.intro⟩, step169174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169175⟩, step169176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116529 : Forces 14 118 13 [1,8,4,0,6,0,11,7,10,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151904
  decide +kernel

theorem step70065 : Forces 14 118 12 [1,8,4,0,6,0,11,7,10,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116529
  decide +kernel

theorem step70066 : Forces 14 118 12 [1,8,4,0,6,0,0,7,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step70067 : Forces 14 118 12 [1,8,4,0,6,0,0,7,10,0,11,3,2] [] Required := by
  refine priced 10001 [(185,p 0x1b294914a4113c631458a41842082102),(556,p 0xa94a49134631458a41842082102),(2222,p 0xa94a4913463142108),(556,p 0x14a5113463142108),(2777,p 0x52943c63182108)] ?_
  decide +kernel

theorem step37142 : Forces 14 118 11 [1,8,4,0,6,0,0,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70063⟩, True.intro⟩, step70064⟩, step70065⟩, True.intro⟩, True.intro⟩, step70066⟩, step70067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70068 : Forces 14 118 12 [1,8,4,0,6,0,0,7,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step70069 : Forces 14 118 12 [1,8,4,11,6,0,0,7,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step169177 : Forces 14 118 15 [1,8,4,0,6,11,0,7,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169178 : Forces 14 118 15 [1,8,4,14,6,11,0,7,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step169179 : Forces 14 118 15 [1,8,4,0,6,11,14,7,0,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8b94940949c68c41852082902),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step178202 : Forces 14 118 16 [1,8,4,0,6,11,0,7,14,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178203 : Forces 14 118 16 [1,8,4,15,6,11,0,7,14,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step183637 : Forces 14 118 17 [1,8,4,0,6,11,15,7,14,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183638 : Forces 14 118 17 [1,8,4,16,6,11,15,7,14,10,0,3,2] [] Required := by
  refine collision 0 6 6 10 46 ?_
  decide +kernel

theorem step183639 : Forces 14 118 17 [1,8,4,0,6,11,15,7,14,10,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178204 : Forces 14 118 16 [1,8,4,0,6,11,15,7,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step183637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178205 : Forces 14 118 16 [1,8,4,0,6,11,0,7,14,10,15,3,2] [] Required := by
  refine priced 10 [(1,p 0x990730839468c41852082902),(3,p 0x39ce)] ?_
  decide +kernel

theorem step169180 : Forces 14 118 15 [1,8,4,0,6,11,0,7,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step178202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178203⟩, True.intro⟩, True.intro⟩, step178204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169181 : Forces 14 118 15 [1,8,4,0,6,11,0,7,0,10,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step151905 : Forces 14 118 14 [1,8,4,0,6,11,0,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step169177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169178⟩, True.intro⟩, True.intro⟩, step169179⟩, True.intro⟩, step169180⟩, True.intro⟩, step169181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116530 : Forces 14 118 13 [1,8,4,0,6,11,0,7,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151905
  decide +kernel

theorem step70070 : Forces 14 118 12 [1,8,4,0,6,11,0,7,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116530
  decide +kernel

theorem step70071 : Forces 14 118 12 [1,8,4,0,6,0,11,7,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70072 : Forces 14 118 12 [1,8,4,0,6,0,0,7,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step70073 : Forces 14 118 12 [1,8,4,0,6,0,0,7,0,10,11,3,2] [] Required := by
  refine priced 10001 [(556,p 0xa9294113c631458a41842082102),(1666,p 0x2a4a5044f18c5162106),(1667,p 0x99294113463142108)] ?_
  decide +kernel

theorem step37143 : Forces 14 118 11 [1,8,4,0,6,0,0,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70069⟩, True.intro⟩, step70070⟩, step70071⟩, True.intro⟩, step70072⟩, True.intro⟩, step70073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37144 : Forces 14 118 11 [1,8,4,0,6,0,0,7,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step19885 : Forces 14 118 10 [1,8,4,0,6,0,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37139⟩, True.intro⟩, step37140⟩, step37141⟩, True.intro⟩, step37142⟩, step37143⟩, step37144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10573 : Forces 14 118 9 [1,8,4,0,6,0,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step19885
  decide +kernel

theorem step10574 : Forces 14 118 9 [1,0,4,8,6,0,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19886 : Forces 14 118 10 [1,0,4,0,6,8,0,7,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19887 : Forces 14 118 10 [1,9,4,0,6,8,0,7,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step19888 : Forces 14 118 10 [1,0,4,9,6,8,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19889 : Forces 14 118 10 [1,0,4,0,6,8,9,7,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step19890 : Forces 14 118 10 [1,0,4,0,6,8,0,7,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step37145 : Forces 14 118 11 [1,0,4,0,6,8,0,7,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37146 : Forces 14 118 11 [1,10,4,0,6,8,0,7,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step37147 : Forces 14 118 11 [1,0,4,10,6,8,0,7,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step37148 : Forces 14 118 11 [1,0,4,0,6,8,10,7,0,9,0,3,2] [] Required := by
  refine priced 9999 [(141,p 0x366ad46cd4a0524e29261492911c831a3082),(704,p 0x1b356a2e5250252712930d1883122082),(563,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37149 : Forces 14 118 11 [1,0,4,0,6,8,0,7,10,9,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37150 : Forces 14 118 11 [1,0,4,0,6,8,0,7,0,9,10,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e612728f1c831a3082),(31,p 0xd96941528e612728f1c831a3082),(427,p 0xd94941524e610728d1883162882),(183,p 0xc94941324e610728d1883162882),(183,p 0xa94941320e610728b1483122082),(122,p 0xa94941320e60e728b1483122082),(609,p 0x5494a088e730910830e1882),(61,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step19891 : Forces 14 118 10 [1,0,4,0,6,8,0,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37146⟩, True.intro⟩, step37147⟩, True.intro⟩, True.intro⟩, step37148⟩, True.intro⟩, step37149⟩, True.intro⟩, step37150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19892 : Forces 14 118 10 [1,0,4,0,6,8,0,7,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step10575 : Forces 14 118 9 [1,0,4,0,6,8,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step19886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19887⟩, True.intro⟩, step19888⟩, True.intro⟩, True.intro⟩, step19889⟩, True.intro⟩, step19890⟩, step19891⟩, step19892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19893 : Forces 14 118 10 [1,0,4,0,6,0,8,7,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70074 : Forces 14 118 12 [1,9,4,0,6,0,8,7,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step70075 : Forces 14 118 12 [1,9,4,11,6,0,8,7,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step70076 : Forces 14 118 12 [1,9,4,0,6,11,8,7,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step116531 : Forces 14 118 13 [1,9,4,0,6,0,8,7,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step116532 : Forces 14 118 13 [1,9,4,12,6,0,8,7,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step116533 : Forces 14 118 13 [1,9,4,0,6,12,8,7,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step183640 : Forces 14 118 17 [1,9,4,0,6,0,8,7,11,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step183641 : Forces 14 118 17 [1,9,4,16,6,0,8,7,11,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183642 : Forces 14 118 17 [1,9,4,0,6,16,8,7,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step185807 : Forces 14 118 18 [1,9,4,0,6,0,8,7,11,12,16,3,2] [17] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step185808 : Forces 14 118 18 [1,9,4,17,6,0,8,7,11,12,16,3,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step185809 : Forces 14 118 18 [1,9,4,0,6,17,8,7,11,12,16,3,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step183643 : Forces 14 118 17 [1,9,4,0,6,0,8,7,11,12,16,3,2] [] Required := by
  refine splitGap ?_ step185807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185808⟩, True.intro⟩, step185809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178206 : Forces 14 118 16 [1,9,4,0,6,0,8,7,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step183640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183641⟩, True.intro⟩, step183642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169182 : Forces 14 118 15 [1,9,4,0,6,0,8,7,11,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step178206
  decide +kernel

theorem step151906 : Forces 14 118 14 [1,9,4,0,6,0,8,7,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169182
  decide +kernel

theorem step116534 : Forces 14 118 13 [1,9,4,0,6,0,8,7,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151906
  decide +kernel

theorem step116535 : Forces 14 118 13 [1,9,4,0,6,0,8,7,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step70077 : Forces 14 118 12 [1,9,4,0,6,0,8,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step116531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116532⟩, True.intro⟩, step116533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116534⟩, step116535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116536 : Forces 14 118 13 [1,9,4,0,6,0,8,7,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116537 : Forces 14 118 13 [1,9,4,12,6,0,8,7,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step116538 : Forces 14 118 13 [1,9,4,0,6,12,8,7,0,11,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step183644 : Forces 14 118 17 [1,9,4,0,6,0,8,7,12,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step183645 : Forces 14 118 17 [1,9,4,16,6,0,8,7,12,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183646 : Forces 14 118 17 [1,9,4,0,6,16,8,7,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step183647 : Forces 14 118 17 [1,9,4,0,6,0,8,7,12,11,16,3,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step178207 : Forces 14 118 16 [1,9,4,0,6,0,8,7,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step183644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183645⟩, True.intro⟩, step183646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169183 : Forces 14 118 15 [1,9,4,0,6,0,8,7,12,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step178207
  decide +kernel

theorem step151907 : Forces 14 118 14 [1,9,4,0,6,0,8,7,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169183
  decide +kernel

theorem step116539 : Forces 14 118 13 [1,9,4,0,6,0,8,7,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151907
  decide +kernel

theorem step116540 : Forces 14 118 13 [1,9,4,0,6,0,8,7,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step70078 : Forces 14 118 12 [1,9,4,0,6,0,8,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step116536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116537⟩, True.intro⟩, step116538⟩, True.intro⟩, True.intro⟩, step116539⟩, True.intro⟩, step116540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70079 : Forces 14 118 12 [1,9,4,0,6,0,8,7,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37151 : Forces 14 118 11 [1,9,4,0,6,0,8,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70075⟩, True.intro⟩, step70076⟩, True.intro⟩, True.intro⟩, step70077⟩, step70078⟩, step70079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19894 : Forces 14 118 10 [1,9,4,0,6,0,8,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37151
  decide +kernel

theorem step19895 : Forces 14 118 10 [1,0,4,9,6,0,8,7,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step19896 : Forces 14 118 10 [1,0,4,0,6,9,8,7,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step19897 : Forces 14 118 10 [1,0,4,0,6,0,8,7,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step19898 : Forces 14 118 10 [1,0,4,0,6,0,8,7,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step19899 : Forces 14 118 10 [1,0,4,0,6,0,8,7,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940949c88e628b14830e1882),(1,p 0x2ea92940949c78c628b14830e1882)] ?_
  decide +kernel

theorem step10576 : Forces 14 118 9 [1,0,4,0,6,0,8,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step19893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19894⟩, True.intro⟩, step19895⟩, True.intro⟩, step19896⟩, True.intro⟩, True.intro⟩, step19897⟩, step19898⟩, step19899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19900 : Forces 14 118 10 [1,0,4,0,6,0,0,7,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f1883162882),(2,p 0xdb6529229482688e628d1083122082),(2,p 0x6ca52889e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70080 : Forces 14 118 12 [1,9,4,0,6,0,0,7,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step70081 : Forces 14 118 12 [1,9,4,11,6,0,0,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step116541 : Forces 14 118 13 [1,9,4,0,6,11,0,7,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step116542 : Forces 14 118 13 [1,9,4,12,6,11,0,7,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step116543 : Forces 14 118 13 [1,9,4,0,6,11,12,7,8,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x6db354914a40a51c68c41852082902),(1,p 0x64a5282108)] ?_
  decide +kernel

theorem step116544 : Forces 14 118 13 [1,9,4,0,6,11,0,7,8,12,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a94730939478c41862083102),(385,p 0xc5ac39ce),(384,p 0x39ce)] ?_
  decide +kernel

theorem step116545 : Forces 14 118 13 [1,9,4,0,6,11,0,7,8,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70082 : Forces 14 118 12 [1,9,4,0,6,11,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step116541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116542⟩, True.intro⟩, True.intro⟩, step116543⟩, True.intro⟩, True.intro⟩, step116544⟩, step116545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70083 : Forces 14 118 12 [1,9,4,0,6,0,11,7,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48b520528e4c931468c41852082902),(1,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step70084 : Forces 14 118 12 [1,9,4,0,6,0,0,7,8,11,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70085 : Forces 14 118 12 [1,9,4,0,6,0,0,7,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37152 : Forces 14 118 11 [1,9,4,0,6,0,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70081⟩, True.intro⟩, step70082⟩, step70083⟩, True.intro⟩, True.intro⟩, step70084⟩, step70085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19901 : Forces 14 118 10 [1,9,4,0,6,0,0,7,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37152
  decide +kernel

theorem step19902 : Forces 14 118 10 [1,0,4,9,6,0,0,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step19903 : Forces 14 118 10 [1,0,4,0,6,9,0,7,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step19904 : Forces 14 118 10 [1,0,4,0,6,0,9,7,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step19905 : Forces 14 118 10 [1,0,4,0,6,0,0,7,8,9,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step19906 : Forces 14 118 10 [1,0,4,0,6,0,0,7,8,0,9,3,2] [] Required := by
  refine priced 10002 [(682,p 0x366a9235482a992628f1883162882),(227,p 0x294a2278c628b10830e1882),(455,p 0x294a2268c628b10830e1882),(227,p 0xa52889a318a10840e1882),(227,p 0xa52879a318a10840e1882)] ?_
  decide +kernel

theorem step10577 : Forces 14 118 9 [1,0,4,0,6,0,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step19900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19901⟩, True.intro⟩, step19902⟩, True.intro⟩, step19903⟩, step19904⟩, True.intro⟩, True.intro⟩, step19905⟩, step19906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19907 : Forces 14 118 10 [1,0,4,0,6,0,0,7,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70086 : Forces 14 118 12 [1,9,4,0,6,0,0,7,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step70087 : Forces 14 118 12 [1,9,4,11,6,0,0,7,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step116546 : Forces 14 118 13 [1,9,4,0,6,11,0,7,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116547 : Forces 14 118 13 [1,9,4,12,6,11,0,7,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178208 : Forces 14 118 16 [1,9,4,0,6,11,12,7,0,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178209 : Forces 14 118 16 [1,9,4,15,6,11,12,7,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step178210 : Forces 14 118 16 [1,9,4,0,6,11,12,7,15,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step178211 : Forces 14 118 16 [1,9,4,0,6,11,12,7,0,8,15,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step169184 : Forces 14 118 15 [1,9,4,0,6,11,12,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step178208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178210⟩, True.intro⟩, step178211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151908 : Forces 14 118 14 [1,9,4,0,6,11,12,7,0,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169184
  decide +kernel

theorem step116548 : Forces 14 118 13 [1,9,4,0,6,11,12,7,0,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151908
  decide +kernel

theorem step116549 : Forces 14 118 13 [1,9,4,0,6,11,0,7,12,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step116550 : Forces 14 118 13 [1,9,4,0,6,11,0,7,0,8,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70088 : Forces 14 118 12 [1,9,4,0,6,11,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116547⟩, True.intro⟩, True.intro⟩, step116548⟩, True.intro⟩, step116549⟩, True.intro⟩, step116550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116551 : Forces 14 118 13 [1,9,4,0,6,0,11,7,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116552 : Forces 14 118 13 [1,9,4,12,6,0,11,7,0,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step116553 : Forces 14 118 13 [1,9,4,0,6,12,11,7,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step116554 : Forces 14 118 13 [1,9,4,0,6,0,11,7,12,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116555 : Forces 14 118 13 [1,9,4,0,6,0,11,7,0,8,12,3,2] [] Required := by
  refine priced 9 [(2,p 0xa92940f18c5162906),(1,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step70089 : Forces 14 118 12 [1,9,4,0,6,0,11,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116552⟩, True.intro⟩, step116553⟩, True.intro⟩, True.intro⟩, step116554⟩, True.intro⟩, step116555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70090 : Forces 14 118 12 [1,9,4,0,6,0,0,7,11,8,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70091 : Forces 14 118 12 [1,9,4,0,6,0,0,7,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37153 : Forces 14 118 11 [1,9,4,0,6,0,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70087⟩, True.intro⟩, step70088⟩, step70089⟩, True.intro⟩, step70090⟩, True.intro⟩, step70091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19908 : Forces 14 118 10 [1,9,4,0,6,0,0,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37153
  decide +kernel

theorem step19909 : Forces 14 118 10 [1,0,4,9,6,0,0,7,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37154 : Forces 14 118 11 [1,0,4,0,6,9,0,7,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37155 : Forces 14 118 11 [1,10,4,0,6,9,0,7,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37156 : Forces 14 118 11 [1,0,4,10,6,9,0,7,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37157 : Forces 14 118 11 [1,0,4,0,6,9,10,7,0,8,0,3,2] [] Required := by
  refine priced 9999 [(141,p 0x366ad46cd4a0524e29261492911c831a3082),(704,p 0x1b356a2e5250252712930d1883122082),(563,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37158 : Forces 14 118 11 [1,0,4,0,6,9,0,7,10,8,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37159 : Forces 14 118 11 [1,0,4,0,6,9,0,7,0,8,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step19910 : Forces 14 118 10 [1,0,4,0,6,9,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step37154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37155⟩, True.intro⟩, step37156⟩, True.intro⟩, True.intro⟩, step37157⟩, True.intro⟩, step37158⟩, True.intro⟩, step37159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19911 : Forces 14 118 10 [1,0,4,0,6,0,9,7,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step19912 : Forces 14 118 10 [1,0,4,0,6,0,0,7,9,8,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step19913 : Forces 14 118 10 [1,0,4,0,6,0,0,7,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step10578 : Forces 14 118 9 [1,0,4,0,6,0,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step19907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19908⟩, True.intro⟩, step19909⟩, True.intro⟩, step19910⟩, step19911⟩, True.intro⟩, step19912⟩, True.intro⟩, step19913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10579 : Forces 14 118 9 [1,0,4,0,6,0,0,7,0,0,8,3,2] [] Required := by
  refine priced 5000 [(149,p 0x6db35282a992628f1c83162882),(89,p 0x6db35282a992628d1883162882),(119,p 0x6d525282278c628b10830e1882),(655,p 0x5d325282278c628b10830e1882)] ?_
  decide +kernel

theorem step4550 : Forces 14 118 8 [1,0,4,0,6,0,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10573⟩, True.intro⟩, step10574⟩, True.intro⟩, step10575⟩, step10576⟩, True.intro⟩, step10577⟩, step10578⟩, step10579⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
