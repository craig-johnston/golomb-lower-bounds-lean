import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19022 : Forces 14 118 10 [1,7,0,0,5,0,0,3,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step35912 : Forces 14 118 11 [1,7,9,0,5,0,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step35913 : Forces 14 118 11 [1,7,9,10,5,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step68136 : Forces 14 118 12 [1,7,9,0,5,10,0,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step68137 : Forces 14 118 12 [1,7,9,11,5,10,0,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step68138 : Forces 14 118 12 [1,7,9,0,5,10,11,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xdb6a94940949c68a41842082102),(1,p 0x36baa52502527162106)] ?_
  decide +kernel

theorem step68139 : Forces 14 118 12 [1,7,9,0,5,10,0,3,11,0,0,4,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a92730939478c41862083102),(333,p 0xd94a50839c2108),(1000,p 0xb94a50839c2108)] ?_
  decide +kernel

theorem step114589 : Forces 14 118 13 [1,7,9,0,5,10,0,3,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114590 : Forces 14 118 13 [1,7,9,12,5,10,0,3,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step114591 : Forces 14 118 13 [1,7,9,0,5,10,12,3,0,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step114592 : Forces 14 118 13 [1,7,9,0,5,10,0,3,12,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step114593 : Forces 14 118 13 [1,7,9,0,5,10,0,3,0,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step68140 : Forces 14 118 12 [1,7,9,0,5,10,0,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step114589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114590⟩, True.intro⟩, True.intro⟩, step114591⟩, True.intro⟩, step114592⟩, True.intro⟩, step114593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68141 : Forces 14 118 12 [1,7,9,0,5,10,0,3,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35914 : Forces 14 118 11 [1,7,9,0,5,10,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68137⟩, True.intro⟩, True.intro⟩, step68138⟩, True.intro⟩, step68139⟩, step68140⟩, step68141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68142 : Forces 14 118 12 [1,7,9,0,5,0,10,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step68143 : Forces 14 118 12 [1,7,9,11,5,0,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step68144 : Forces 14 118 12 [1,7,9,0,5,11,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step114594 : Forces 14 118 13 [1,7,9,0,5,0,10,3,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step114595 : Forces 14 118 13 [1,7,9,12,5,0,10,3,11,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step114596 : Forces 14 118 13 [1,7,9,0,5,12,10,3,11,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step114597 : Forces 14 118 13 [1,7,9,0,5,0,10,3,11,12,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step114598 : Forces 14 118 13 [1,7,9,0,5,0,10,3,11,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step68145 : Forces 14 118 12 [1,7,9,0,5,0,10,3,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step114594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114595⟩, True.intro⟩, step114596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114597⟩, step114598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114599 : Forces 14 118 13 [1,7,9,0,5,0,10,3,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step114600 : Forces 14 118 13 [1,7,9,12,5,0,10,3,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step114601 : Forces 14 118 13 [1,7,9,0,5,12,10,3,0,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step114602 : Forces 14 118 13 [1,7,9,0,5,0,10,3,12,11,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step114603 : Forces 14 118 13 [1,7,9,0,5,0,10,3,0,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step68146 : Forces 14 118 12 [1,7,9,0,5,0,10,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step114599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114600⟩, True.intro⟩, step114601⟩, True.intro⟩, True.intro⟩, step114602⟩, True.intro⟩, step114603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68147 : Forces 14 118 12 [1,7,9,0,5,0,10,3,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35915 : Forces 14 118 11 [1,7,9,0,5,0,10,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68143⟩, True.intro⟩, step68144⟩, True.intro⟩, True.intro⟩, step68145⟩, step68146⟩, step68147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68148 : Forces 14 118 12 [1,7,9,0,5,0,0,3,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step68149 : Forces 14 118 12 [1,7,9,11,5,0,0,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step68150 : Forces 14 118 12 [1,7,9,0,5,11,0,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step114604 : Forces 14 118 13 [1,7,9,0,5,0,11,3,10,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step114605 : Forces 14 118 13 [1,7,9,12,5,0,11,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step114606 : Forces 14 118 13 [1,7,9,0,5,12,11,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step114607 : Forces 14 118 13 [1,7,9,0,5,0,11,3,10,12,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step114608 : Forces 14 118 13 [1,7,9,0,5,0,11,3,10,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step68151 : Forces 14 118 12 [1,7,9,0,5,0,11,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step114604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114605⟩, True.intro⟩, step114606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114607⟩, step114608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68152 : Forces 14 118 12 [1,7,9,0,5,0,0,3,10,11,0,4,2] [] Required := by
  refine priced 10005 [(81,p 0x366ad435691ab41554931478c41862083102),(326,p 0x366ad435691ab41554931468c41852082902),(569,p 0x366ad4316916b4154c831468c41852082902),(162,p 0x22318c)] ?_
  decide +kernel

theorem step68153 : Forces 14 118 12 [1,7,9,0,5,0,0,3,10,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35916 : Forces 14 118 11 [1,7,9,0,5,0,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step68148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68149⟩, True.intro⟩, step68150⟩, step68151⟩, True.intro⟩, True.intro⟩, step68152⟩, step68153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68154 : Forces 14 118 12 [1,7,9,0,5,0,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step68155 : Forces 14 118 12 [1,7,9,11,5,0,0,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step68156 : Forces 14 118 12 [1,7,9,0,5,11,0,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step114609 : Forces 14 118 13 [1,7,9,0,5,0,11,3,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step114610 : Forces 14 118 13 [1,7,9,12,5,0,11,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step114611 : Forces 14 118 13 [1,7,9,0,5,12,11,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step114612 : Forces 14 118 13 [1,7,9,0,5,0,11,3,12,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step114613 : Forces 14 118 13 [1,7,9,0,5,0,11,3,0,10,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step68157 : Forces 14 118 12 [1,7,9,0,5,0,11,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step114609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114610⟩, True.intro⟩, step114611⟩, True.intro⟩, True.intro⟩, step114612⟩, True.intro⟩, step114613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68158 : Forces 14 118 12 [1,7,9,0,5,0,0,3,11,10,0,4,2] [] Required := by
  refine priced 10005 [(81,p 0x366ad435691ab41554931478c41862083102),(326,p 0x366ad435691ab41554931468c41852082902),(569,p 0x366ad4316916b4154c831468c41852082902),(162,p 0x22318c)] ?_
  decide +kernel

theorem step68159 : Forces 14 118 12 [1,7,9,0,5,0,0,3,0,10,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35917 : Forces 14 118 11 [1,7,9,0,5,0,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68155⟩, True.intro⟩, step68156⟩, step68157⟩, True.intro⟩, step68158⟩, True.intro⟩, step68159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35918 : Forces 14 118 11 [1,7,9,0,5,0,0,3,0,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19023 : Forces 14 118 10 [1,7,9,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35913⟩, True.intro⟩, step35914⟩, step35915⟩, True.intro⟩, step35916⟩, step35917⟩, step35918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19024 : Forces 14 118 10 [1,7,0,9,5,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10001 [(71,p 0xdb6d9a94154c9314498844618830c2),(589,p 0xdb6d9894154c8314418834518828c2),(24,p 0xdb6a949413448314318834518828c2),(259,p 0xdb6a94941344831431882c518828c2),(24,p 0xdb6a94941344731431882c518828c2),(165,p 0x36aa64a5044631820c6)] ?_
  decide +kernel

theorem step35919 : Forces 14 118 11 [1,7,0,0,5,9,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step68160 : Forces 14 118 12 [1,7,10,0,5,9,0,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step68161 : Forces 14 118 12 [1,7,10,11,5,9,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step68162 : Forces 14 118 12 [1,7,10,0,5,9,11,3,0,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68163 : Forces 14 118 12 [1,7,10,0,5,9,0,3,11,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step114614 : Forces 14 118 13 [1,7,10,0,5,9,0,3,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114615 : Forces 14 118 13 [1,7,10,12,5,9,0,3,0,11,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step114616 : Forces 14 118 13 [1,7,10,0,5,9,12,3,0,11,0,4,2] [] Required := by
  refine priced 10003 [(187,p 0x1b356a366a50292714930a49488e41862083102),(748,p 0x6cd5a8a94940949c68a41842082102),(654,p 0x1b316a2a52502527162106)] ?_
  decide +kernel

theorem step114617 : Forces 14 118 13 [1,7,10,0,5,9,0,3,12,11,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114618 : Forces 14 118 13 [1,7,10,0,5,9,0,3,0,11,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step68164 : Forces 14 118 12 [1,7,10,0,5,9,0,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step114614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114615⟩, True.intro⟩, True.intro⟩, step114616⟩, True.intro⟩, step114617⟩, True.intro⟩, step114618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68165 : Forces 14 118 12 [1,7,10,0,5,9,0,3,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35920 : Forces 14 118 11 [1,7,10,0,5,9,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68161⟩, True.intro⟩, True.intro⟩, step68162⟩, True.intro⟩, step68163⟩, step68164⟩, step68165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35921 : Forces 14 118 11 [1,7,0,10,5,9,0,3,0,0,0,4,2] [] Required := by
  refine priced 10001 [(645,p 0x6db6cc4a0a92730939441c834618830c2),(323,p 0x36daa52504c839841ca2c418820c2),(322,p 0x2e5294)] ?_
  decide +kernel

theorem step35922 : Forces 14 118 11 [1,7,0,0,5,9,10,3,0,0,0,4,2] [] Required := by
  refine priced 9996 [(165,p 0x6db6cd4a06a4e2d2614929344818840c2),(827,p 0x1b6d5292812938d24418820c2),(82,p 0x1b655292812938d24318818c2),(248,p 0x1b5d5292812938b24318818c2),(248,p 0x1b5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step35923 : Forces 14 118 11 [1,7,0,0,5,9,0,3,10,0,0,4,2] [] Required := by
  refine priced 9997 [(78,p 0x6db35491aa41728e614729134618830c2),(155,p 0x6db35491aa41528e612729134618830c2),(312,p 0x6db35491aa41524e612729134618830c2),(155,p 0x6db35491aa41524e612728d34618830c2),(506,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step68166 : Forces 14 118 12 [1,7,0,0,5,9,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114619 : Forces 14 118 13 [1,7,11,0,5,9,0,3,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114620 : Forces 14 118 13 [1,7,11,12,5,9,0,3,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114621 : Forces 14 118 13 [1,7,11,0,5,9,12,3,0,10,0,4,2] [] Required := by
  refine priced 10003 [(187,p 0x1b356a366a50292714930a49488e41862083102),(748,p 0x6cd5a8a94940949c68a41842082102),(654,p 0x1b316a2a52502527162106)] ?_
  decide +kernel

theorem step114622 : Forces 14 118 13 [1,7,11,0,5,9,0,3,12,10,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114623 : Forces 14 118 13 [1,7,11,0,5,9,0,3,0,10,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step68167 : Forces 14 118 12 [1,7,11,0,5,9,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step114619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114620⟩, True.intro⟩, True.intro⟩, step114621⟩, True.intro⟩, step114622⟩, True.intro⟩, step114623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68168 : Forces 14 118 12 [1,7,0,11,5,9,0,3,0,10,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad46cd4a0a94730939441c834618830c2),(278,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a525044839841ca24418820c2)] ?_
  decide +kernel

theorem step68169 : Forces 14 118 12 [1,7,0,0,5,9,11,3,0,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68170 : Forces 14 118 12 [1,7,0,0,5,9,0,3,11,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step68171 : Forces 14 118 12 [1,7,0,0,5,9,0,3,0,10,11,4,2] [] Required := by
  refine priced 10006 [(455,p 0xd9a941524e612729134618830c2),(909,p 0xa94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step35924 : Forces 14 118 11 [1,7,0,0,5,9,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68167⟩, step68168⟩, True.intro⟩, True.intro⟩, step68169⟩, True.intro⟩, step68170⟩, True.intro⟩, step68171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35925 : Forces 14 118 11 [1,7,0,0,5,9,0,3,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step19025 : Forces 14 118 10 [1,7,0,0,5,9,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35920⟩, step35921⟩, True.intro⟩, True.intro⟩, step35922⟩, True.intro⟩, step35923⟩, step35924⟩, step35925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35926 : Forces 14 118 11 [1,7,0,0,5,0,9,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step68172 : Forces 14 118 12 [1,7,10,0,5,0,9,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step68173 : Forces 14 118 12 [1,7,10,11,5,0,9,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step68174 : Forces 14 118 12 [1,7,10,0,5,11,9,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xdb6a94940949c68a41842082102),(1,p 0x36baa52502527162106)] ?_
  decide +kernel

theorem step68175 : Forces 14 118 12 [1,7,10,0,5,0,9,3,11,0,0,4,2] [] Required := by
  refine priced 49 [(3,p 0x36d9aa48d520528e4c931488c41852082902),(1,p 0x36d96a48a520528e4c831468a41852082902),(1,p 0x3652943c63142908),(1,p 0x3652943463142908)] ?_
  decide +kernel

theorem step151070 : Forces 14 118 14 [1,7,10,0,5,0,9,3,0,11,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step151071 : Forces 14 118 14 [1,7,10,13,5,0,9,3,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step151072 : Forces 14 118 14 [1,7,10,0,5,13,9,3,0,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step151073 : Forces 14 118 14 [1,7,10,0,5,0,9,3,13,11,0,4,2] [] Required := by
  refine priced 3334 [(196,p 0x1b356a1ab48d5a05ace54931488c41852082902),(22,p 0xd9ab50d5a46ad04c831468a41852082902),(87,p 0x366ad444831468a41852082902)] ?_
  decide +kernel

theorem step151074 : Forces 14 118 14 [1,7,10,0,5,0,9,3,0,11,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step114624 : Forces 14 118 13 [1,7,10,0,5,0,9,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step151070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151071⟩, True.intro⟩, step151072⟩, True.intro⟩, True.intro⟩, step151073⟩, True.intro⟩, step151074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68176 : Forces 14 118 12 [1,7,10,0,5,0,9,3,0,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step114624
  decide +kernel

theorem step68177 : Forces 14 118 12 [1,7,10,0,5,0,9,3,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35927 : Forces 14 118 11 [1,7,10,0,5,0,9,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68173⟩, True.intro⟩, step68174⟩, True.intro⟩, True.intro⟩, step68175⟩, step68176⟩, step68177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35928 : Forces 14 118 11 [1,7,0,10,5,0,9,3,0,0,0,4,2] [] Required := by
  refine priced 10002 [(256,p 0x6db6cc4a0524e4c8314418834518828c2),(513,p 0x6db64b4a0524e4c831441882c518828c2),(257,p 0x6db54a4a04a4e44831431882c518828c2),(256,p 0xdaa992940631820c6)] ?_
  decide +kernel

theorem step35929 : Forces 14 118 11 [1,7,0,0,5,10,9,3,0,0,0,4,2] [] Required := by
  refine priced 9996 [(165,p 0x6db6cd4a06a4e2d2614929344818840c2),(827,p 0x1b6d5292812938d24418820c2),(82,p 0x1b655292812938d24318818c2),(248,p 0x1b5d5292812938b24318818c2),(248,p 0x1b5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step35930 : Forces 14 118 11 [1,7,0,0,5,0,9,3,10,0,0,4,2] [] Required := by
  refine priced 9999 [(233,p 0x6db35491aa40a51c992629134518828c2),(232,p 0x6db314916a40a51c992628d2c518828c2),(465,p 0x6db2d4916a40a51c992628d2c518828c2),(465,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step68178 : Forces 14 118 12 [1,7,0,0,5,0,9,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step151075 : Forces 14 118 14 [1,7,11,0,5,0,9,3,0,10,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step151076 : Forces 14 118 14 [1,7,11,13,5,0,9,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step151077 : Forces 14 118 14 [1,7,11,0,5,13,9,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step151078 : Forces 14 118 14 [1,7,11,0,5,0,9,3,13,10,0,4,2] [] Required := by
  refine priced 3334 [(196,p 0x1b356a1ab48d5a05ace54931488c41852082902),(22,p 0xd9ab50d5a46ad04c831468a41852082902),(87,p 0x366ad444831468a41852082902)] ?_
  decide +kernel

theorem step151079 : Forces 14 118 14 [1,7,11,0,5,0,9,3,0,10,13,4,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step114625 : Forces 14 118 13 [1,7,11,0,5,0,9,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step151075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151076⟩, True.intro⟩, step151077⟩, True.intro⟩, True.intro⟩, step151078⟩, True.intro⟩, step151079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68179 : Forces 14 118 12 [1,7,11,0,5,0,9,3,0,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step114625
  decide +kernel

theorem step68180 : Forces 14 118 12 [1,7,0,11,5,0,9,3,0,10,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad464b4a0524e4c831441882c518828c2),(555,p 0x366ad45cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step68181 : Forces 14 118 12 [1,7,0,0,5,11,9,3,0,10,0,4,2] [] Required := by
  refine priced 9997 [(104,p 0x366ad46cd4a0624e292614929134618830c2),(417,p 0x1b356a2a5250292712930d2c418820c2),(833,p 0xd9ab515292812938d24418820c2),(208,p 0xd98b515292812938b24318818c2)] ?_
  decide +kernel

theorem step68182 : Forces 14 118 12 [1,7,0,0,5,0,9,3,11,10,0,4,2] [] Required := by
  refine priced 9997 [(462,p 0x366ad435691ab40b59ca94629134618830c2),(307,p 0x366ad435691ab40b59c990628d2c518828c2)] ?_
  decide +kernel

theorem step151080 : Forces 14 118 14 [1,7,0,0,5,0,9,3,0,10,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step151081 : Forces 14 118 14 [1,7,13,0,5,0,9,3,0,10,11,4,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step151082 : Forces 14 118 14 [1,7,0,13,5,0,9,3,0,10,11,4,2] [] Required := by
  refine priced 10003 [(364,p 0x6cd4a0524e4c831441882c518828c2),(181,p 0x64b4a0524e44831431882c518828c2),(728,p 0x54a4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step151083 : Forces 14 118 14 [1,7,0,0,5,13,9,3,0,10,11,4,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step151084 : Forces 14 118 14 [1,7,0,0,5,0,9,3,13,10,11,4,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step114626 : Forces 14 118 13 [1,7,0,0,5,0,9,3,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step151080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151081⟩, step151082⟩, True.intro⟩, step151083⟩, True.intro⟩, True.intro⟩, step151084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68183 : Forces 14 118 12 [1,7,0,0,5,0,9,3,0,10,11,4,2] [] Required := by
  refine advance 6 8 ?_ step114626
  decide +kernel

theorem step35931 : Forces 14 118 11 [1,7,0,0,5,0,9,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68179⟩, step68180⟩, True.intro⟩, step68181⟩, True.intro⟩, True.intro⟩, step68182⟩, True.intro⟩, step68183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68184 : Forces 14 118 12 [1,7,0,0,5,0,9,3,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step68185 : Forces 14 118 12 [1,7,11,0,5,0,9,3,0,0,10,4,2] [] Required := by
  refine priced 4 [(1,p 0xba64a503c63142908),(1,p 0x2a99294063182908),(1,p 0x5294)] ?_
  decide +kernel

theorem step68186 : Forces 14 118 12 [1,7,0,11,5,0,9,3,0,0,10,4,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step68187 : Forces 14 118 12 [1,7,0,0,5,11,9,3,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step68188 : Forces 14 118 12 [1,7,0,0,5,0,9,3,11,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step151085 : Forces 14 118 14 [1,7,0,0,5,0,9,3,0,11,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step151086 : Forces 14 118 14 [1,7,13,0,5,0,9,3,0,11,10,4,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step151087 : Forces 14 118 14 [1,7,0,13,5,0,9,3,0,11,10,4,2] [] Required := by
  refine priced 10003 [(364,p 0x6cd4a0524e4c831441882c518828c2),(181,p 0x64b4a0524e44831431882c518828c2),(728,p 0x54a4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step151088 : Forces 14 118 14 [1,7,0,0,5,13,9,3,0,11,10,4,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step151089 : Forces 14 118 14 [1,7,0,0,5,0,9,3,13,11,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step114627 : Forces 14 118 13 [1,7,0,0,5,0,9,3,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step151085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151086⟩, step151087⟩, True.intro⟩, step151088⟩, True.intro⟩, True.intro⟩, step151089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68189 : Forces 14 118 12 [1,7,0,0,5,0,9,3,0,11,10,4,2] [] Required := by
  refine advance 6 8 ?_ step114627
  decide +kernel

theorem step35932 : Forces 14 118 11 [1,7,0,0,5,0,9,3,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step68184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68185⟩, step68186⟩, True.intro⟩, step68187⟩, True.intro⟩, True.intro⟩, step68188⟩, step68189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19026 : Forces 14 118 10 [1,7,0,0,5,0,9,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35927⟩, step35928⟩, True.intro⟩, step35929⟩, True.intro⟩, True.intro⟩, step35930⟩, step35931⟩, step35932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19027 : Forces 14 118 10 [1,7,0,0,5,0,0,3,9,0,0,4,2] [] Required := by
  refine priced 10003 [(278,p 0xdb66a9235482a99262913c618830c2),(463,p 0xdb66a9235482a992628f34518828c2),(370,p 0x1b294a2268c628b1c318818c2),(556,p 0x739c18c6)] ?_
  decide +kernel

theorem step35933 : Forces 14 118 11 [1,7,0,0,5,0,0,3,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step68190 : Forces 14 118 12 [1,7,10,0,5,0,0,3,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step68191 : Forces 14 118 12 [1,7,10,11,5,0,0,3,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step114628 : Forces 14 118 13 [1,7,10,0,5,11,0,3,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114629 : Forces 14 118 13 [1,7,10,12,5,11,0,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step114630 : Forces 14 118 13 [1,7,10,0,5,11,12,3,0,9,0,4,2] [] Required := by
  refine priced 9998 [(333,p 0x1b356a366a50292714930949488c41862083102),(584,p 0x6cd5a8a94940949c68a41842082102),(416,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step114631 : Forces 14 118 13 [1,7,10,0,5,11,0,3,12,9,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114632 : Forces 14 118 13 [1,7,10,0,5,11,0,3,0,9,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step68192 : Forces 14 118 12 [1,7,10,0,5,11,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step114628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114629⟩, True.intro⟩, True.intro⟩, step114630⟩, True.intro⟩, step114631⟩, True.intro⟩, step114632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114633 : Forces 14 118 13 [1,7,10,0,5,0,11,3,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step114634 : Forces 14 118 13 [1,7,10,12,5,0,11,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step114635 : Forces 14 118 13 [1,7,10,0,5,12,11,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step114636 : Forces 14 118 13 [1,7,10,0,5,0,11,3,12,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step114637 : Forces 14 118 13 [1,7,10,0,5,0,11,3,0,9,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step68193 : Forces 14 118 12 [1,7,10,0,5,0,11,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step114633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114634⟩, True.intro⟩, step114635⟩, True.intro⟩, True.intro⟩, step114636⟩, True.intro⟩, step114637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68194 : Forces 14 118 12 [1,7,10,0,5,0,0,3,11,9,0,4,2] [] Required := by
  refine priced 10005 [(81,p 0x366ad435691ab41554931478c41862083102),(326,p 0x366ad435691ab41554931468c41852082902),(569,p 0x366ad4316916b4154c831468c41852082902),(162,p 0x22318c)] ?_
  decide +kernel

theorem step68195 : Forces 14 118 12 [1,7,10,0,5,0,0,3,0,9,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35934 : Forces 14 118 11 [1,7,10,0,5,0,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step68190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68191⟩, True.intro⟩, step68192⟩, step68193⟩, True.intro⟩, step68194⟩, True.intro⟩, step68195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35935 : Forces 14 118 11 [1,7,0,10,5,0,0,3,0,9,0,4,2] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a8d9a94154c8314418834518828c2),(278,p 0x6cd5a8d9894154c8314418834518828c2),(277,p 0x6cd5a8b94941344831431882c518828c2),(278,p 0x6cd5a8a94941344831431882c418820c2)] ?_
  decide +kernel

theorem step68196 : Forces 14 118 12 [1,7,0,0,5,10,0,3,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114638 : Forces 14 118 13 [1,7,11,0,5,10,0,3,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114639 : Forces 14 118 13 [1,7,11,12,5,10,0,3,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114640 : Forces 14 118 13 [1,7,11,0,5,10,12,3,0,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step114641 : Forces 14 118 13 [1,7,11,0,5,10,0,3,12,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step114642 : Forces 14 118 13 [1,7,11,0,5,10,0,3,0,9,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step68197 : Forces 14 118 12 [1,7,11,0,5,10,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step114638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114639⟩, True.intro⟩, True.intro⟩, step114640⟩, True.intro⟩, step114641⟩, True.intro⟩, step114642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68198 : Forces 14 118 12 [1,7,0,11,5,10,0,3,0,9,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad46cd4a0a94730939441c834618830c2),(278,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a525044839841ca24418820c2)] ?_
  decide +kernel

theorem step68199 : Forces 14 118 12 [1,7,0,0,5,10,11,3,0,9,0,4,2] [] Required := by
  refine priced 9997 [(104,p 0x366ad46cd4a0624e292614929134618830c2),(417,p 0x1b356a2a5250292712930d2c418820c2),(833,p 0xd9ab515292812938d24418820c2),(208,p 0xd98b515292812938b24318818c2)] ?_
  decide +kernel

theorem step68200 : Forces 14 118 12 [1,7,0,0,5,10,0,3,11,9,0,4,2] [] Required := by
  refine priced 10000 [(462,p 0x366ad435691ab41728e614729134618830c2),(307,p 0x366ad435691ab41724e610728d2c518828c2)] ?_
  decide +kernel

theorem step68201 : Forces 14 118 12 [1,7,0,0,5,10,0,3,0,9,11,4,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step35936 : Forces 14 118 11 [1,7,0,0,5,10,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step68196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68197⟩, step68198⟩, True.intro⟩, True.intro⟩, step68199⟩, True.intro⟩, step68200⟩, True.intro⟩, step68201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68202 : Forces 14 118 12 [1,7,0,0,5,0,10,3,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114643 : Forces 14 118 13 [1,7,11,0,5,0,10,3,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step114644 : Forces 14 118 13 [1,7,11,12,5,0,10,3,0,9,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step114645 : Forces 14 118 13 [1,7,11,0,5,12,10,3,0,9,0,4,2] [] Required := by
  refine priced 9998 [(333,p 0x1b356a366a50292714930949488c41862083102),(584,p 0x6cd5a8a94940949c68a41842082102),(416,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step114646 : Forces 14 118 13 [1,7,11,0,5,0,10,3,12,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step114647 : Forces 14 118 13 [1,7,11,0,5,0,10,3,0,9,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step68203 : Forces 14 118 12 [1,7,11,0,5,0,10,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step114643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114644⟩, True.intro⟩, step114645⟩, True.intro⟩, True.intro⟩, step114646⟩, True.intro⟩, step114647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68204 : Forces 14 118 12 [1,7,0,11,5,0,10,3,0,9,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad464b4a0524e4c831441882c518828c2),(555,p 0x366ad45cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step68205 : Forces 14 118 12 [1,7,0,0,5,11,10,3,0,9,0,4,2] [] Required := by
  refine priced 9997 [(104,p 0x366ad46cd4a0624e292614929134618830c2),(417,p 0x1b356a2a5250292712930d2c418820c2),(833,p 0xd9ab515292812938d24418820c2),(208,p 0xd98b515292812938b24318818c2)] ?_
  decide +kernel

theorem step68206 : Forces 14 118 12 [1,7,0,0,5,0,10,3,11,9,0,4,2] [] Required := by
  refine priced 9997 [(462,p 0x366ad435691ab40b59ca94629134618830c2),(307,p 0x366ad435691ab40b59c990628d2c518828c2)] ?_
  decide +kernel

theorem step68207 : Forces 14 118 12 [1,7,0,0,5,0,10,3,0,9,11,4,2] [] Required := by
  refine priced 10001 [(227,p 0xd9a940a49c990629134518828c2),(341,p 0xc96940a49c890628d2c518828c2),(341,p 0xa94940949c890628d2c418820c2),(455,p 0xa94940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step35937 : Forces 14 118 11 [1,7,0,0,5,0,10,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step68202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68203⟩, step68204⟩, True.intro⟩, step68205⟩, True.intro⟩, True.intro⟩, step68206⟩, True.intro⟩, step68207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35938 : Forces 14 118 11 [1,7,0,0,5,0,0,3,10,9,0,4,2] [] Required := by
  refine priced 115 [(3,p 0x6cd5a86ad235682ea94629134618830c2),(2,p 0x6cd5a86ad235682e990628f34518828c2),(3,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step35939 : Forces 14 118 11 [1,7,0,0,5,0,0,3,0,9,10,4,2] [] Required := by
  refine priced 10001 [(513,p 0x1b35282a990629134518828c2),(256,p 0x15292826890628d2c418820c2),(513,p 0x1325282278c628b1c318818c2),(513,p 0x1325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step19028 : Forces 14 118 10 [1,7,0,0,5,0,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step35933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35934⟩, step35935⟩, True.intro⟩, step35936⟩, step35937⟩, True.intro⟩, step35938⟩, True.intro⟩, step35939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35940 : Forces 14 118 11 [1,7,0,0,5,0,0,3,0,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step35941 : Forces 14 118 11 [1,7,10,0,5,0,0,3,0,0,9,4,2] [] Required := by
  refine priced 4 [(1,p 0xba64a5044d18c5162106),(1,p 0x2a99294113463142108)] ?_
  decide +kernel

theorem step35942 : Forces 14 118 11 [1,7,0,10,5,0,0,3,0,0,9,4,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step35943 : Forces 14 118 11 [1,7,0,0,5,10,0,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step35944 : Forces 14 118 11 [1,7,0,0,5,0,10,3,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step35945 : Forces 14 118 11 [1,7,0,0,5,0,0,3,10,0,9,4,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step35946 : Forces 14 118 11 [1,7,0,0,5,0,0,3,0,10,9,4,2] [] Required := by
  refine priced 10001 [(513,p 0x1b35282a990629134518828c2),(256,p 0x15292826890628d2c418820c2),(513,p 0x1325282278c628b1c318818c2),(513,p 0x1325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step19029 : Forces 14 118 10 [1,7,0,0,5,0,0,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step35940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35941⟩, step35942⟩, True.intro⟩, step35943⟩, step35944⟩, True.intro⟩, step35945⟩, step35946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9903 : Forces 14 118 9 [1,7,0,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step19022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19023⟩, step19024⟩, True.intro⟩, step19025⟩, step19026⟩, True.intro⟩, step19027⟩, step19028⟩, step19029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4203 : Forces 14 118 8 [1,7,0,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9903
  decide +kernel

end Pure14L118
