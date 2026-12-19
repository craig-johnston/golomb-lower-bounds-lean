import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30581 : Forces 14 118 11 [1,3,0,0,7,0,0,9,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step56604 : Forces 14 118 12 [1,3,10,0,7,0,0,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step56605 : Forces 14 118 12 [1,3,10,11,7,0,0,9,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step97165 : Forces 14 118 13 [1,3,10,0,7,11,0,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97166 : Forces 14 118 13 [1,3,10,12,7,11,0,9,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175133 : Forces 14 118 16 [1,3,10,0,7,11,12,9,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175134 : Forces 14 118 16 [1,3,10,15,7,11,12,9,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step181691 : Forces 14 118 17 [1,3,10,0,7,11,12,9,15,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181692 : Forces 14 118 17 [1,3,10,16,7,11,12,9,15,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step181693 : Forces 14 118 17 [1,3,10,0,7,11,12,9,15,5,16,6,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step175135 : Forces 14 118 16 [1,3,10,0,7,11,12,9,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step181691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175136 : Forces 14 118 16 [1,3,10,0,7,11,12,9,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step164411 : Forces 14 118 15 [1,3,10,0,7,11,12,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175135⟩, True.intro⟩, step175136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138542 : Forces 14 118 14 [1,3,10,0,7,11,12,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164411
  decide +kernel

theorem step97167 : Forces 14 118 13 [1,3,10,0,7,11,12,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138542
  decide +kernel

theorem step175137 : Forces 14 118 16 [1,3,10,0,7,11,0,9,12,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step175138 : Forces 14 118 16 [1,3,10,15,7,11,0,9,12,5,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0a94730839439c8)] ?_
  decide +kernel

theorem step175139 : Forces 14 118 16 [1,3,10,0,7,11,15,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step175140 : Forces 14 118 16 [1,3,10,0,7,11,0,9,12,5,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step164412 : Forces 14 118 15 [1,3,10,0,7,11,0,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step175137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175138⟩, True.intro⟩, True.intro⟩, step175139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138543 : Forces 14 118 14 [1,3,10,0,7,11,0,9,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164412
  decide +kernel

theorem step97168 : Forces 14 118 13 [1,3,10,0,7,11,0,9,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138543
  decide +kernel

theorem step97169 : Forces 14 118 13 [1,3,10,0,7,11,0,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56606 : Forces 14 118 12 [1,3,10,0,7,11,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97166⟩, True.intro⟩, True.intro⟩, step97167⟩, True.intro⟩, step97168⟩, True.intro⟩, step97169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97170 : Forces 14 118 13 [1,3,10,0,7,0,11,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97171 : Forces 14 118 13 [1,3,10,12,7,0,11,9,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step175141 : Forces 14 118 16 [1,3,10,0,7,12,11,9,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175142 : Forces 14 118 16 [1,3,10,15,7,12,11,9,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step175143 : Forces 14 118 16 [1,3,10,0,7,12,11,9,15,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175144 : Forces 14 118 16 [1,3,10,0,7,12,11,9,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step164413 : Forces 14 118 15 [1,3,10,0,7,12,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175143⟩, True.intro⟩, step175144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138544 : Forces 14 118 14 [1,3,10,0,7,12,11,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164413
  decide +kernel

theorem step97172 : Forces 14 118 13 [1,3,10,0,7,12,11,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138544
  decide +kernel

theorem step97173 : Forces 14 118 13 [1,3,10,0,7,0,11,9,12,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831468a41852082902),(555,p 0x6cd5a862d244831468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step97174 : Forces 14 118 13 [1,3,10,0,7,0,11,9,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56607 : Forces 14 118 12 [1,3,10,0,7,0,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97171⟩, True.intro⟩, step97172⟩, True.intro⟩, True.intro⟩, step97173⟩, True.intro⟩, step97174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56608 : Forces 14 118 12 [1,3,10,0,7,0,0,9,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468a41852082902),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step56609 : Forces 14 118 12 [1,3,10,0,7,0,0,9,0,5,11,6,2] [] Required := by
  refine priced 8 [(1,p 0xa94941144731458841842082102),(1,p 0x2a525044f18c5162106)] ?_
  decide +kernel

theorem step30582 : Forces 14 118 11 [1,3,10,0,7,0,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56605⟩, True.intro⟩, step56606⟩, step56607⟩, True.intro⟩, step56608⟩, True.intro⟩, step56609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30583 : Forces 14 118 11 [1,3,0,10,7,0,0,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(175,p 0x6cd5a8d9694154c8314418834618830c2),(702,p 0x6cd5a8d96941544831439882c518828c2),(176,p 0x6cd5a8b94941344831439882c518828c2),(351,p 0x1e318c)] ?_
  decide +kernel

theorem step56610 : Forces 14 118 12 [1,3,0,0,7,10,0,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step97175 : Forces 14 118 13 [1,3,11,0,7,10,0,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97176 : Forces 14 118 13 [1,3,11,12,7,10,0,9,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138545 : Forces 14 118 14 [1,3,11,0,7,10,12,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138546 : Forces 14 118 14 [1,3,11,13,7,10,12,9,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step138547 : Forces 14 118 14 [1,3,11,0,7,10,12,9,13,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step138548 : Forces 14 118 14 [1,3,11,0,7,10,12,9,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97177 : Forces 14 118 13 [1,3,11,0,7,10,12,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138547⟩, True.intro⟩, step138548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97178 : Forces 14 118 13 [1,3,11,0,7,10,0,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97179 : Forces 14 118 13 [1,3,11,0,7,10,0,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56611 : Forces 14 118 12 [1,3,11,0,7,10,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97176⟩, True.intro⟩, True.intro⟩, step97177⟩, True.intro⟩, step97178⟩, True.intro⟩, step97179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97180 : Forces 14 118 13 [1,3,0,11,7,10,0,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97181 : Forces 14 118 13 [1,3,12,11,7,10,0,9,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138549 : Forces 14 118 14 [1,3,0,11,7,10,12,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138550 : Forces 14 118 14 [1,3,13,11,7,10,12,9,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step138551 : Forces 14 118 14 [1,3,0,11,7,10,12,9,13,5,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step138552 : Forces 14 118 14 [1,3,0,11,7,10,12,9,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97182 : Forces 14 118 13 [1,3,0,11,7,10,12,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138551⟩, True.intro⟩, step138552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97183 : Forces 14 118 13 [1,3,0,11,7,10,0,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97184 : Forces 14 118 13 [1,3,0,11,7,10,0,9,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step56612 : Forces 14 118 12 [1,3,0,11,7,10,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97182⟩, True.intro⟩, step97183⟩, True.intro⟩, step97184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97185 : Forces 14 118 13 [1,3,0,0,7,10,11,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138553 : Forces 14 118 14 [1,3,12,0,7,10,11,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138554 : Forces 14 118 14 [1,3,12,13,7,10,11,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step164414 : Forces 14 118 15 [1,3,12,0,7,10,11,9,13,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step164415 : Forces 14 118 15 [1,3,12,14,7,10,11,9,13,5,0,6,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step164416 : Forces 14 118 15 [1,3,12,0,7,10,11,9,13,5,14,6,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step138555 : Forces 14 118 14 [1,3,12,0,7,10,11,9,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step164414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138556 : Forces 14 118 14 [1,3,12,0,7,10,11,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97186 : Forces 14 118 13 [1,3,12,0,7,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138555⟩, True.intro⟩, step138556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138557 : Forces 14 118 14 [1,3,0,12,7,10,11,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138558 : Forces 14 118 14 [1,3,13,12,7,10,11,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138559 : Forces 14 118 14 [1,3,0,12,7,10,11,9,13,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138560 : Forces 14 118 14 [1,3,0,12,7,10,11,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97187 : Forces 14 118 13 [1,3,0,12,7,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138559⟩, True.intro⟩, step138560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97188 : Forces 14 118 13 [1,3,0,0,7,10,11,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97189 : Forces 14 118 13 [1,3,0,0,7,10,11,9,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56613 : Forces 14 118 12 [1,3,0,0,7,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97186⟩, step97187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97188⟩, True.intro⟩, step97189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56614 : Forces 14 118 12 [1,3,0,0,7,10,0,9,11,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56615 : Forces 14 118 12 [1,3,0,0,7,10,0,9,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30584 : Forces 14 118 11 [1,3,0,0,7,10,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56611⟩, step56612⟩, True.intro⟩, True.intro⟩, step56613⟩, True.intro⟩, step56614⟩, True.intro⟩, step56615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56616 : Forces 14 118 12 [1,3,0,0,7,0,10,9,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step97190 : Forces 14 118 13 [1,3,11,0,7,0,10,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97191 : Forces 14 118 13 [1,3,11,12,7,0,10,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97192 : Forces 14 118 13 [1,3,11,0,7,12,10,9,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step138561 : Forces 14 118 14 [1,3,11,0,7,0,10,9,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step138562 : Forces 14 118 14 [1,3,11,13,7,0,10,9,12,5,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step181694 : Forces 14 118 17 [1,3,11,0,7,13,10,9,12,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181695 : Forces 14 118 17 [1,3,11,16,7,13,10,9,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 10 36 ?_
  decide +kernel

theorem step181696 : Forces 14 118 17 [1,3,11,0,7,13,10,9,12,5,16,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step175145 : Forces 14 118 16 [1,3,11,0,7,13,10,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step181694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164417 : Forces 14 118 15 [1,3,11,0,7,13,10,9,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175145
  decide +kernel

theorem step138563 : Forces 14 118 14 [1,3,11,0,7,13,10,9,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164417
  decide +kernel

theorem step138564 : Forces 14 118 14 [1,3,11,0,7,0,10,9,12,5,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step97193 : Forces 14 118 13 [1,3,11,0,7,0,10,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138562⟩, True.intro⟩, step138563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97194 : Forces 14 118 13 [1,3,11,0,7,0,10,9,0,5,12,6,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56617 : Forces 14 118 12 [1,3,11,0,7,0,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97191⟩, True.intro⟩, step97192⟩, True.intro⟩, True.intro⟩, step97193⟩, True.intro⟩, step97194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56618 : Forces 14 118 12 [1,3,0,11,7,0,10,9,0,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad46cb4a0524e44831439882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step97195 : Forces 14 118 13 [1,3,0,0,7,11,10,9,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138565 : Forces 14 118 14 [1,3,12,0,7,11,10,9,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138566 : Forces 14 118 14 [1,3,12,13,7,11,10,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138567 : Forces 14 118 14 [1,3,12,0,7,11,10,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138568 : Forces 14 118 14 [1,3,12,0,7,11,10,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97196 : Forces 14 118 13 [1,3,12,0,7,11,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138567⟩, True.intro⟩, step138568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97197 : Forces 14 118 13 [1,3,0,12,7,11,10,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97198 : Forces 14 118 13 [1,3,0,0,7,11,10,9,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step97199 : Forces 14 118 13 [1,3,0,0,7,11,10,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56619 : Forces 14 118 12 [1,3,0,0,7,11,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97196⟩, step97197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97198⟩, True.intro⟩, step97199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97200 : Forces 14 118 13 [1,3,0,0,7,0,10,9,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step97201 : Forces 14 118 13 [1,3,12,0,7,0,10,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step97202 : Forces 14 118 13 [1,3,0,12,7,0,10,9,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97203 : Forces 14 118 13 [1,3,0,0,7,12,10,9,11,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97204 : Forces 14 118 13 [1,3,0,0,7,0,10,9,11,5,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step56620 : Forces 14 118 12 [1,3,0,0,7,0,10,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97201⟩, step97202⟩, True.intro⟩, step97203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56621 : Forces 14 118 12 [1,3,0,0,7,0,10,9,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30585 : Forces 14 118 11 [1,3,0,0,7,0,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56617⟩, step56618⟩, True.intro⟩, step56619⟩, True.intro⟩, True.intro⟩, step56620⟩, True.intro⟩, step56621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30586 : Forces 14 118 11 [1,3,0,0,7,0,0,9,10,5,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step30587 : Forces 14 118 11 [1,3,0,0,7,0,0,9,0,5,10,6,2] [] Required := by
  refine priced 10002 [(526,p 0x1b2d282a890628f2c518828c2),(176,p 0x1b2d282a890628d2c518828c2),(351,p 0x1529282288e628d24418820c2),(526,p 0x1525282288c628b1c318818c2)] ?_
  decide +kernel

theorem step16582 : Forces 14 118 10 [1,3,0,0,7,0,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30582⟩, step30583⟩, True.intro⟩, step30584⟩, step30585⟩, True.intro⟩, step30586⟩, True.intro⟩, step30587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30588 : Forces 14 118 11 [1,3,0,0,7,0,0,0,9,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step30589 : Forces 14 118 11 [1,3,10,0,7,0,0,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step30590 : Forces 14 118 11 [1,3,0,10,7,0,0,0,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step56622 : Forces 14 118 12 [1,3,0,0,7,10,0,0,9,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step56623 : Forces 14 118 12 [1,3,11,0,7,10,0,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step56624 : Forces 14 118 12 [1,3,0,11,7,10,0,0,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step97205 : Forces 14 118 13 [1,3,0,0,7,10,11,0,9,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step138569 : Forces 14 118 14 [1,3,12,0,7,10,11,0,9,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138570 : Forces 14 118 14 [1,3,12,13,7,10,11,0,9,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step186509 : Forces 14 118 19 [1,3,12,0,7,10,11,13,9,5,0,6,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186510 : Forces 14 118 19 [1,3,12,18,7,10,11,13,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step186511 : Forces 14 118 19 [1,3,12,0,7,10,11,13,9,5,18,6,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step185277 : Forces 14 118 18 [1,3,12,0,7,10,11,13,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step186509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181697 : Forces 14 118 17 [1,3,12,0,7,10,11,13,9,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step185277
  decide +kernel

theorem step175146 : Forces 14 118 16 [1,3,12,0,7,10,11,13,9,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step181697
  decide +kernel

theorem step164418 : Forces 14 118 15 [1,3,12,0,7,10,11,13,9,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step175146
  decide +kernel

theorem step138571 : Forces 14 118 14 [1,3,12,0,7,10,11,13,9,5,0,6,2] [] Required := by
  refine advance 8 10 ?_ step164418
  decide +kernel

theorem step138572 : Forces 14 118 14 [1,3,12,0,7,10,11,0,9,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97206 : Forces 14 118 13 [1,3,12,0,7,10,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step138569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138571⟩, True.intro⟩, True.intro⟩, step138572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97207 : Forces 14 118 13 [1,3,0,12,7,10,11,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97208 : Forces 14 118 13 [1,3,0,0,7,10,11,12,9,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step97209 : Forces 14 118 13 [1,3,0,0,7,10,11,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56625 : Forces 14 118 12 [1,3,0,0,7,10,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step97205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97206⟩, step97207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97208⟩, True.intro⟩, True.intro⟩, step97209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56626 : Forces 14 118 12 [1,3,0,0,7,10,0,11,9,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56627 : Forces 14 118 12 [1,3,0,0,7,10,0,0,9,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30591 : Forces 14 118 11 [1,3,0,0,7,10,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step56622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56623⟩, step56624⟩, True.intro⟩, True.intro⟩, step56625⟩, step56626⟩, True.intro⟩, True.intro⟩, step56627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56628 : Forces 14 118 12 [1,3,0,0,7,0,10,0,9,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56629 : Forces 14 118 12 [1,3,11,0,7,0,10,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step56630 : Forces 14 118 12 [1,3,0,11,7,0,10,0,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step97210 : Forces 14 118 13 [1,3,0,0,7,11,10,0,9,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step138573 : Forces 14 118 14 [1,3,12,0,7,11,10,0,9,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138574 : Forces 14 118 14 [1,3,12,13,7,11,10,0,9,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step185278 : Forces 14 118 18 [1,3,12,0,7,11,10,13,9,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185279 : Forces 14 118 18 [1,3,12,17,7,11,10,13,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step185280 : Forces 14 118 18 [1,3,12,0,7,11,10,13,9,5,17,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step181698 : Forces 14 118 17 [1,3,12,0,7,11,10,13,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step185278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175147 : Forces 14 118 16 [1,3,12,0,7,11,10,13,9,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step181698
  decide +kernel

theorem step164419 : Forces 14 118 15 [1,3,12,0,7,11,10,13,9,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step175147
  decide +kernel

theorem step138575 : Forces 14 118 14 [1,3,12,0,7,11,10,13,9,5,0,6,2] [] Required := by
  refine advance 8 10 ?_ step164419
  decide +kernel

theorem step138576 : Forces 14 118 14 [1,3,12,0,7,11,10,0,9,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97211 : Forces 14 118 13 [1,3,12,0,7,11,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step138573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138575⟩, True.intro⟩, True.intro⟩, step138576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97212 : Forces 14 118 13 [1,3,0,12,7,11,10,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97213 : Forces 14 118 13 [1,3,0,0,7,11,10,12,9,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step97214 : Forces 14 118 13 [1,3,0,0,7,11,10,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56631 : Forces 14 118 12 [1,3,0,0,7,11,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step97210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97211⟩, step97212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97213⟩, True.intro⟩, True.intro⟩, step97214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56632 : Forces 14 118 12 [1,3,0,0,7,0,10,11,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a90628f2c518828c2)] ?_
  decide +kernel

theorem step56633 : Forces 14 118 12 [1,3,0,0,7,0,10,0,9,5,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30592 : Forces 14 118 11 [1,3,0,0,7,0,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step56628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56629⟩, step56630⟩, True.intro⟩, step56631⟩, True.intro⟩, step56632⟩, True.intro⟩, True.intro⟩, step56633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30593 : Forces 14 118 11 [1,3,0,0,7,0,0,10,9,5,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step30594 : Forces 14 118 11 [1,3,0,0,7,0,0,0,9,5,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step16583 : Forces 14 118 10 [1,3,0,0,7,0,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step30588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30589⟩, step30590⟩, True.intro⟩, step30591⟩, step30592⟩, step30593⟩, True.intro⟩, True.intro⟩, step30594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16584 : Forces 14 118 10 [1,3,0,0,7,0,0,0,0,5,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step16585 : Forces 14 118 10 [1,3,0,0,0,7,0,0,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step30595 : Forces 14 118 11 [1,3,9,0,0,7,0,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step30596 : Forces 14 118 11 [1,3,9,10,0,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a8daea9473111ca40c51862883142),(223,p 0x6cd5a8daa990730f18a40a51852882942),(555,p 0xd9ab51555320e61e3148),(222,p 0xd9ab51555120e61e3148),(556,p 0x9a239ce)] ?_
  decide +kernel

theorem step56634 : Forces 14 118 12 [1,3,9,0,10,7,0,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step56635 : Forces 14 118 12 [1,3,9,11,10,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step56636 : Forces 14 118 12 [1,3,9,0,10,7,11,0,0,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step164420 : Forces 14 118 15 [1,3,9,0,10,7,0,11,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step164421 : Forces 14 118 15 [1,3,9,14,10,7,0,11,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step175148 : Forces 14 118 16 [1,3,9,0,10,7,14,11,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175149 : Forces 14 118 16 [1,3,9,15,10,7,14,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step175150 : Forces 14 118 16 [1,3,9,0,10,7,14,11,15,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step175151 : Forces 14 118 16 [1,3,9,0,10,7,14,11,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step164422 : Forces 14 118 15 [1,3,9,0,10,7,14,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175150⟩, True.intro⟩, step175151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175152 : Forces 14 118 16 [1,3,9,0,10,7,0,11,14,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step175153 : Forces 14 118 16 [1,3,9,15,10,7,0,11,14,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step181699 : Forces 14 118 17 [1,3,9,0,10,7,15,11,14,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181700 : Forces 14 118 17 [1,3,9,16,10,7,15,11,14,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step181701 : Forces 14 118 17 [1,3,9,0,10,7,15,11,14,5,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step175154 : Forces 14 118 16 [1,3,9,0,10,7,15,11,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step181699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175155 : Forces 14 118 16 [1,3,9,0,10,7,0,11,14,5,15,6,2] [] Required := by
  refine priced 7 [(1,p 0x890730739468a41842082102)] ?_
  decide +kernel

theorem step164423 : Forces 14 118 15 [1,3,9,0,10,7,0,11,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step175152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175153⟩, True.intro⟩, True.intro⟩, step175154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164424 : Forces 14 118 15 [1,3,9,0,10,7,0,11,0,5,14,6,2] [] Required := by
  refine priced 5 [(1,p 0x5ca4a0890730739458841842082102)] ?_
  decide +kernel

theorem step138577 : Forces 14 118 14 [1,3,9,0,10,7,0,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164421⟩, True.intro⟩, True.intro⟩, step164422⟩, True.intro⟩, step164423⟩, True.intro⟩, step164424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97215 : Forces 14 118 13 [1,3,9,0,10,7,0,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138577
  decide +kernel

theorem step56637 : Forces 14 118 12 [1,3,9,0,10,7,0,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step97215
  decide +kernel

theorem step56638 : Forces 14 118 12 [1,3,9,0,10,7,0,0,11,5,0,6,2] [] Required := by
  refine priced 9997 [(612,p 0x366ad435692aa92730839478c41862083102),(204,p 0x366ad435692a990730739468c41852082902),(2653,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step56639 : Forces 14 118 12 [1,3,9,0,10,7,0,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30597 : Forces 14 118 11 [1,3,9,0,10,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56635⟩, True.intro⟩, True.intro⟩, step56636⟩, step56637⟩, step56638⟩, True.intro⟩, step56639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56640 : Forces 14 118 12 [1,3,9,0,0,7,10,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step56641 : Forces 14 118 12 [1,3,9,11,0,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 10001 [(833,p 0x6cd5a8aaa4a0e21061e3148),(834,p 0x3662d455121071a2948),(833,p 0x5ad6548420294a),(2500,p 0x4c8420294a)] ?_
  decide +kernel

theorem step56642 : Forces 14 118 12 [1,3,9,0,11,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step56643 : Forces 14 118 12 [1,3,9,0,0,7,10,11,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529281e58841842082102),(1666,p 0x2529162108),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step56644 : Forces 14 118 12 [1,3,9,0,0,7,10,0,11,5,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad42d692a4a0e21061e68841842082102),(1,p 0x366ad42d692a420e21061e58841842082102),(2,p 0x325ad421081a2108),(7,p 0x2108162108)] ?_
  decide +kernel

theorem step56645 : Forces 14 118 12 [1,3,9,0,0,7,10,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30598 : Forces 14 118 11 [1,3,9,0,0,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56641⟩, step56642⟩, True.intro⟩, True.intro⟩, step56643⟩, step56644⟩, True.intro⟩, step56645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56646 : Forces 14 118 12 [1,3,9,0,0,7,0,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step56647 : Forces 14 118 12 [1,3,9,11,0,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step164425 : Forces 14 118 15 [1,3,9,0,11,7,0,10,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step164426 : Forces 14 118 15 [1,3,9,14,11,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step175156 : Forces 14 118 16 [1,3,9,0,11,7,14,10,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175157 : Forces 14 118 16 [1,3,9,15,11,7,14,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step181702 : Forces 14 118 17 [1,3,9,0,11,7,14,10,15,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181703 : Forces 14 118 17 [1,3,9,16,11,7,14,10,15,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step181704 : Forces 14 118 17 [1,3,9,0,11,7,14,10,15,5,16,6,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step175158 : Forces 14 118 16 [1,3,9,0,11,7,14,10,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step181702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175159 : Forces 14 118 16 [1,3,9,0,11,7,14,10,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step164427 : Forces 14 118 15 [1,3,9,0,11,7,14,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175158⟩, True.intro⟩, step175159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175160 : Forces 14 118 16 [1,3,9,0,11,7,0,10,14,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step175161 : Forces 14 118 16 [1,3,9,15,11,7,0,10,14,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step181705 : Forces 14 118 17 [1,3,9,0,11,7,15,10,14,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181706 : Forces 14 118 17 [1,3,9,16,11,7,15,10,14,5,0,6,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step181707 : Forces 14 118 17 [1,3,9,0,11,7,15,10,14,5,16,6,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step175162 : Forces 14 118 16 [1,3,9,0,11,7,15,10,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step181705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175163 : Forces 14 118 16 [1,3,9,0,11,7,0,10,14,5,15,6,2] [] Required := by
  refine priced 5 [(1,p 0x890730739458841842082102)] ?_
  decide +kernel

theorem step164428 : Forces 14 118 15 [1,3,9,0,11,7,0,10,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step175160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175161⟩, True.intro⟩, True.intro⟩, step175162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164429 : Forces 14 118 15 [1,3,9,0,11,7,0,10,0,5,14,6,2] [] Required := by
  refine priced 5 [(1,p 0x5ca4a0890730739458841842082102)] ?_
  decide +kernel

theorem step138578 : Forces 14 118 14 [1,3,9,0,11,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164426⟩, True.intro⟩, True.intro⟩, step164427⟩, True.intro⟩, step164428⟩, True.intro⟩, step164429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97216 : Forces 14 118 13 [1,3,9,0,11,7,0,10,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138578
  decide +kernel

theorem step56648 : Forces 14 118 12 [1,3,9,0,11,7,0,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step97216
  decide +kernel

theorem step56649 : Forces 14 118 12 [1,3,9,0,0,7,11,10,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529281e58841842082102),(1666,p 0x2529162108),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step56650 : Forces 14 118 12 [1,3,9,0,0,7,0,10,11,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step56651 : Forces 14 118 12 [1,3,9,0,0,7,0,10,0,5,11,6,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step30599 : Forces 14 118 11 [1,3,9,0,0,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56647⟩, step56648⟩, True.intro⟩, step56649⟩, True.intro⟩, step56650⟩, True.intro⟩, step56651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30600 : Forces 14 118 11 [1,3,9,0,0,7,0,0,10,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step30601 : Forces 14 118 11 [1,3,9,0,0,7,0,0,0,5,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x174d11ce61e58841842082102),(1666,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step16586 : Forces 14 118 10 [1,3,9,0,0,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30596⟩, step30597⟩, True.intro⟩, step30598⟩, step30599⟩, step30600⟩, True.intro⟩, step30601⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
