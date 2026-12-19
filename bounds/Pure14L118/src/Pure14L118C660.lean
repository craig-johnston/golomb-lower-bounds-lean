import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35650 : Forces 14 118 11 [1,4,0,0,7,0,0,3,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step67707 : Forces 14 118 12 [1,4,10,0,7,0,0,3,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step67708 : Forces 14 118 12 [1,4,10,11,7,0,0,3,0,9,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step114136 : Forces 14 118 13 [1,4,10,0,7,11,0,3,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114137 : Forces 14 118 13 [1,4,10,12,7,11,0,3,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114138 : Forces 14 118 13 [1,4,10,0,7,11,12,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114139 : Forces 14 118 13 [1,4,10,0,7,11,0,3,12,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step114140 : Forces 14 118 13 [1,4,10,0,7,11,0,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step67709 : Forces 14 118 12 [1,4,10,0,7,11,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step114136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114137⟩, True.intro⟩, True.intro⟩, step114138⟩, True.intro⟩, step114139⟩, True.intro⟩, step114140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67710 : Forces 14 118 12 [1,4,10,0,7,0,11,3,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67711 : Forces 14 118 12 [1,4,10,0,7,0,0,3,11,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step67712 : Forces 14 118 12 [1,4,10,0,7,0,0,3,0,9,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step35651 : Forces 14 118 11 [1,4,10,0,7,0,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step67707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67708⟩, True.intro⟩, step67709⟩, step67710⟩, True.intro⟩, step67711⟩, True.intro⟩, step67712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35652 : Forces 14 118 11 [1,4,0,10,7,0,0,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a8d9a94154c8314418834518828c2),(278,p 0x6cd5a8d9894154c8314418834518828c2),(277,p 0x6cd5a8b94941344831431882c518828c2),(278,p 0x6cd5a8a94941344831431882c418820c2)] ?_
  decide +kernel

theorem step67713 : Forces 14 118 12 [1,4,0,0,7,10,0,3,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114141 : Forces 14 118 13 [1,4,11,0,7,10,0,3,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114142 : Forces 14 118 13 [1,4,11,12,7,10,0,3,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114143 : Forces 14 118 13 [1,4,11,0,7,10,12,3,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step114144 : Forces 14 118 13 [1,4,11,0,7,10,0,3,12,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step150930 : Forces 14 118 14 [1,4,11,0,7,10,0,3,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150931 : Forces 14 118 14 [1,4,11,13,7,10,0,3,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step150932 : Forces 14 118 14 [1,4,11,0,7,10,13,3,0,9,12,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step150933 : Forces 14 118 14 [1,4,11,0,7,10,0,3,13,9,12,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step114145 : Forces 14 118 13 [1,4,11,0,7,10,0,3,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step150930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150931⟩, True.intro⟩, True.intro⟩, step150932⟩, True.intro⟩, step150933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67714 : Forces 14 118 12 [1,4,11,0,7,10,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step114141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114142⟩, True.intro⟩, True.intro⟩, step114143⟩, True.intro⟩, step114144⟩, True.intro⟩, step114145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67715 : Forces 14 118 12 [1,4,0,11,7,10,0,3,0,9,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad46cd4a0a92730939441c834618830c2),(527,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step114146 : Forces 14 118 13 [1,4,0,0,7,10,11,3,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step114147 : Forces 14 118 13 [1,4,12,0,7,10,11,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step114148 : Forces 14 118 13 [1,4,0,12,7,10,11,3,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114149 : Forces 14 118 13 [1,4,0,0,7,10,11,3,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step114150 : Forces 14 118 13 [1,4,0,0,7,10,11,3,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step67716 : Forces 14 118 12 [1,4,0,0,7,10,11,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step114146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114147⟩, step114148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114149⟩, True.intro⟩, step114150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67717 : Forces 14 118 12 [1,4,0,0,7,10,0,3,11,9,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step67718 : Forces 14 118 12 [1,4,0,0,7,10,0,3,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step35653 : Forces 14 118 11 [1,4,0,0,7,10,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step67713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67714⟩, step67715⟩, True.intro⟩, True.intro⟩, step67716⟩, True.intro⟩, step67717⟩, True.intro⟩, step67718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67719 : Forces 14 118 12 [1,4,0,0,7,0,10,3,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114151 : Forces 14 118 13 [1,4,11,0,7,0,10,3,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step114152 : Forces 14 118 13 [1,4,11,12,7,0,10,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x366ad45ca4a0524e4c83143988),(794,p 0x1b356a2e5250292722418a),(159,p 0x1b356a2a4a50252722418a)] ?_
  decide +kernel

theorem step168492 : Forces 14 118 15 [1,4,11,0,7,12,10,3,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step168493 : Forces 14 118 15 [1,4,11,14,7,12,10,3,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step168494 : Forces 14 118 15 [1,4,11,0,7,12,10,3,14,9,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0x366ad435691ab40b59c88c41862083102),(715,p 0x5ad6)] ?_
  decide +kernel

theorem step168495 : Forces 14 118 15 [1,4,11,0,7,12,10,3,0,9,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step150934 : Forces 14 118 14 [1,4,11,0,7,12,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step168492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168494⟩, True.intro⟩, step168495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114153 : Forces 14 118 13 [1,4,11,0,7,12,10,3,0,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step150934
  decide +kernel

theorem step114154 : Forces 14 118 13 [1,4,11,0,7,0,10,3,12,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step168496 : Forces 14 118 15 [1,4,11,0,7,0,10,3,0,9,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step168497 : Forces 14 118 15 [1,4,11,14,7,0,10,3,0,9,12,6,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step168498 : Forces 14 118 15 [1,4,11,0,7,14,10,3,0,9,12,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step168499 : Forces 14 118 15 [1,4,11,0,7,0,10,3,14,9,12,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step150935 : Forces 14 118 14 [1,4,11,0,7,0,10,3,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step168496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168497⟩, True.intro⟩, step168498⟩, True.intro⟩, True.intro⟩, step168499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114155 : Forces 14 118 13 [1,4,11,0,7,0,10,3,0,9,12,6,2] [] Required := by
  refine advance 6 8 ?_ step150935
  decide +kernel

theorem step67720 : Forces 14 118 12 [1,4,11,0,7,0,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step114151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114152⟩, True.intro⟩, step114153⟩, True.intro⟩, True.intro⟩, step114154⟩, True.intro⟩, step114155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67721 : Forces 14 118 12 [1,4,0,11,7,0,10,3,0,9,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad464b4a0524e4c831441882c518828c2),(555,p 0x366ad45cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step114156 : Forces 14 118 13 [1,4,0,0,7,11,10,3,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step168500 : Forces 14 118 15 [1,4,12,0,7,11,10,3,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step168501 : Forces 14 118 15 [1,4,12,14,7,11,10,3,0,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step168502 : Forces 14 118 15 [1,4,12,0,7,11,10,3,14,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step168503 : Forces 14 118 15 [1,4,12,0,7,11,10,3,0,9,14,6,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step150936 : Forces 14 118 14 [1,4,12,0,7,11,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step168500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168502⟩, True.intro⟩, step168503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114157 : Forces 14 118 13 [1,4,12,0,7,11,10,3,0,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step150936
  decide +kernel

theorem step114158 : Forces 14 118 13 [1,4,0,12,7,11,10,3,0,9,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8d96940a49c4a4c2c518828c2),(741,p 0x6cd5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step114159 : Forces 14 118 13 [1,4,0,0,7,11,10,3,12,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step114160 : Forces 14 118 13 [1,4,0,0,7,11,10,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step67722 : Forces 14 118 12 [1,4,0,0,7,11,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step114156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114157⟩, step114158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114159⟩, True.intro⟩, step114160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67723 : Forces 14 118 12 [1,4,0,0,7,0,10,3,11,9,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x1b356a16b48b5a0990628d2c518820c2)] ?_
  decide +kernel

theorem step114161 : Forces 14 118 13 [1,4,0,0,7,0,10,3,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114162 : Forces 14 118 13 [1,4,12,0,7,0,10,3,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114163 : Forces 14 118 13 [1,4,0,12,7,0,10,3,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step114164 : Forces 14 118 13 [1,4,0,0,7,12,10,3,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step114165 : Forces 14 118 13 [1,4,0,0,7,0,10,3,12,9,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step67724 : Forces 14 118 12 [1,4,0,0,7,0,10,3,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step114161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114162⟩, step114163⟩, True.intro⟩, step114164⟩, True.intro⟩, True.intro⟩, step114165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35654 : Forces 14 118 11 [1,4,0,0,7,0,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step67719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67720⟩, step67721⟩, True.intro⟩, step67722⟩, True.intro⟩, True.intro⟩, step67723⟩, True.intro⟩, step67724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35655 : Forces 14 118 11 [1,4,0,0,7,0,0,3,10,9,0,6,2] [] Required := by
  refine priced 115 [(3,p 0x6cd5a86ad235682ea94629134618830c2),(2,p 0x6cd5a86ad235682e990628f34518828c2),(3,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step67725 : Forces 14 118 12 [1,4,0,0,7,0,0,3,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step67726 : Forces 14 118 12 [1,4,11,0,7,0,0,3,0,9,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step67727 : Forces 14 118 12 [1,4,0,11,7,0,0,3,0,9,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step67728 : Forces 14 118 12 [1,4,0,0,7,11,0,3,0,9,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step114166 : Forces 14 118 13 [1,4,0,0,7,0,11,3,0,9,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114167 : Forces 14 118 13 [1,4,12,0,7,0,11,3,0,9,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step114168 : Forces 14 118 13 [1,4,0,12,7,0,11,3,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step114169 : Forces 14 118 13 [1,4,0,0,7,12,11,3,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step114170 : Forces 14 118 13 [1,4,0,0,7,0,11,3,12,9,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step67729 : Forces 14 118 12 [1,4,0,0,7,0,11,3,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step114166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114167⟩, step114168⟩, True.intro⟩, step114169⟩, True.intro⟩, True.intro⟩, step114170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67730 : Forces 14 118 12 [1,4,0,0,7,0,0,3,11,9,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step35656 : Forces 14 118 11 [1,4,0,0,7,0,0,3,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step67725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67726⟩, step67727⟩, True.intro⟩, step67728⟩, step67729⟩, True.intro⟩, step67730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18900 : Forces 14 118 10 [1,4,0,0,7,0,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step35650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35651⟩, step35652⟩, True.intro⟩, step35653⟩, step35654⟩, True.intro⟩, step35655⟩, True.intro⟩, step35656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35657 : Forces 14 118 11 [1,4,0,0,7,0,0,3,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step35658 : Forces 14 118 11 [1,4,10,0,7,0,0,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step35659 : Forces 14 118 11 [1,4,0,10,7,0,0,3,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step35660 : Forces 14 118 11 [1,4,0,0,7,10,0,3,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step67731 : Forces 14 118 12 [1,4,0,0,7,0,10,3,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step67732 : Forces 14 118 12 [1,4,11,0,7,0,10,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114171 : Forces 14 118 13 [1,4,0,11,7,0,10,3,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114172 : Forces 14 118 13 [1,4,12,11,7,0,10,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168504 : Forces 14 118 15 [1,4,0,11,7,12,10,3,0,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step168505 : Forces 14 118 15 [1,4,14,11,7,12,10,3,0,0,9,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step168506 : Forces 14 118 15 [1,4,0,11,7,12,10,3,14,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step168507 : Forces 14 118 15 [1,4,0,11,7,12,10,3,0,14,9,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step150937 : Forces 14 118 14 [1,4,0,11,7,12,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step168504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168506⟩, step168507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114173 : Forces 14 118 13 [1,4,0,11,7,12,10,3,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150937
  decide +kernel

theorem step114174 : Forces 14 118 13 [1,4,0,11,7,0,10,3,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step168508 : Forces 14 118 15 [1,4,0,11,7,0,10,3,0,12,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168509 : Forces 14 118 15 [1,4,14,11,7,0,10,3,0,12,9,6,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step168510 : Forces 14 118 15 [1,4,0,11,7,14,10,3,0,12,9,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step168511 : Forces 14 118 15 [1,4,0,11,7,0,10,3,14,12,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step150938 : Forces 14 118 14 [1,4,0,11,7,0,10,3,0,12,9,6,2] [] Required := by
  refine splitGap ?_ step168508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168509⟩, True.intro⟩, True.intro⟩, step168510⟩, True.intro⟩, True.intro⟩, step168511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114175 : Forces 14 118 13 [1,4,0,11,7,0,10,3,0,12,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150938
  decide +kernel

theorem step67733 : Forces 14 118 12 [1,4,0,11,7,0,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step114171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114172⟩, True.intro⟩, True.intro⟩, step114173⟩, True.intro⟩, True.intro⟩, step114174⟩, step114175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67734 : Forces 14 118 12 [1,4,0,0,7,11,10,3,0,0,9,6,2] [] Required := by
  refine priced 11 [(1,p 0x6d5292812938d24318818c2),(2,p 0x2e992940b1c318818c2),(1,p 0x55325281618c6)] ?_
  decide +kernel

theorem step67735 : Forces 14 118 12 [1,4,0,0,7,0,10,3,11,0,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(1,p 0xa52878c628b1c318818c2),(1,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step114176 : Forces 14 118 13 [1,4,0,0,7,0,10,3,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114177 : Forces 14 118 13 [1,4,12,0,7,0,10,3,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168512 : Forces 14 118 15 [1,4,0,12,7,0,10,3,0,11,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168513 : Forces 14 118 15 [1,4,14,12,7,0,10,3,0,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step183388 : Forces 14 118 17 [1,4,0,12,7,14,10,3,0,11,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step183389 : Forces 14 118 17 [1,4,16,12,7,14,10,3,0,11,9,6,2] [] Required := by
  refine collision 2 4 9 13 28 ?_
  decide +kernel

theorem step183390 : Forces 14 118 17 [1,4,0,12,7,14,10,3,16,11,9,6,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step177794 : Forces 14 118 16 [1,4,0,12,7,14,10,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step183388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168514 : Forces 14 118 15 [1,4,0,12,7,14,10,3,0,11,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177794
  decide +kernel

theorem step168515 : Forces 14 118 15 [1,4,0,12,7,0,10,3,14,11,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step150939 : Forces 14 118 14 [1,4,0,12,7,0,10,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step168512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168513⟩, True.intro⟩, True.intro⟩, step168514⟩, True.intro⟩, True.intro⟩, step168515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114178 : Forces 14 118 13 [1,4,0,12,7,0,10,3,0,11,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150939
  decide +kernel

theorem step114179 : Forces 14 118 13 [1,4,0,0,7,12,10,3,0,11,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x15292812938d24418820c2),(1,p 0x15292812938d24318818c2)] ?_
  decide +kernel

theorem step114180 : Forces 14 118 13 [1,4,0,0,7,0,10,3,12,11,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67736 : Forces 14 118 12 [1,4,0,0,7,0,10,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step114176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114177⟩, step114178⟩, True.intro⟩, step114179⟩, True.intro⟩, True.intro⟩, step114180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35661 : Forces 14 118 11 [1,4,0,0,7,0,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step67731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67732⟩, step67733⟩, True.intro⟩, step67734⟩, True.intro⟩, True.intro⟩, step67735⟩, step67736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35662 : Forces 14 118 11 [1,4,0,0,7,0,0,3,10,0,9,6,2] [] Required := by
  refine priced 9998 [(163,p 0x366a9235482e992629334618830c2),(109,p 0x366a9235482e992628f34618830c2),(271,p 0x366a9235482e992628f34518828c2),(109,p 0x366a9235482a992628f34518828c2),(978,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step67737 : Forces 14 118 12 [1,4,0,0,7,0,0,3,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step67738 : Forces 14 118 12 [1,4,11,0,7,0,0,3,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114181 : Forces 14 118 13 [1,4,0,11,7,0,0,3,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step114182 : Forces 14 118 13 [1,4,12,11,7,0,0,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114183 : Forces 14 118 13 [1,4,0,11,7,12,0,3,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step114184 : Forces 14 118 13 [1,4,0,11,7,0,12,3,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114185 : Forces 14 118 13 [1,4,0,11,7,0,0,3,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67739 : Forces 14 118 12 [1,4,0,11,7,0,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step114181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114182⟩, True.intro⟩, True.intro⟩, step114183⟩, step114184⟩, True.intro⟩, step114185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114186 : Forces 14 118 13 [1,4,0,0,7,11,0,3,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114187 : Forces 14 118 13 [1,4,12,0,7,11,0,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114188 : Forces 14 118 13 [1,4,0,12,7,11,0,3,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step114189 : Forces 14 118 13 [1,4,0,0,7,11,12,3,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114190 : Forces 14 118 13 [1,4,0,0,7,11,0,3,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67740 : Forces 14 118 12 [1,4,0,0,7,11,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step114186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114187⟩, step114188⟩, True.intro⟩, True.intro⟩, step114189⟩, True.intro⟩, step114190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114191 : Forces 14 118 13 [1,4,0,0,7,0,11,3,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step114192 : Forces 14 118 13 [1,4,12,0,7,0,11,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114193 : Forces 14 118 13 [1,4,0,12,7,0,11,3,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step114194 : Forces 14 118 13 [1,4,0,0,7,12,11,3,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step114195 : Forces 14 118 13 [1,4,0,0,7,0,11,3,12,10,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67741 : Forces 14 118 12 [1,4,0,0,7,0,11,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step114191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114192⟩, step114193⟩, True.intro⟩, step114194⟩, True.intro⟩, True.intro⟩, step114195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67742 : Forces 14 118 12 [1,4,0,0,7,0,0,3,11,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step35663 : Forces 14 118 11 [1,4,0,0,7,0,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step67737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67738⟩, step67739⟩, True.intro⟩, step67740⟩, step67741⟩, True.intro⟩, step67742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18901 : Forces 14 118 10 [1,4,0,0,7,0,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step35657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35658⟩, step35659⟩, True.intro⟩, step35660⟩, step35661⟩, True.intro⟩, step35662⟩, step35663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18902 : Forces 14 118 10 [1,4,0,0,0,7,0,3,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step35664 : Forces 14 118 11 [1,4,9,0,0,7,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step35665 : Forces 14 118 11 [1,4,9,10,0,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(122,p 0x6db54a4a0992731118a40c51852882942),(244,p 0x1b6d529282641cc3c62902946),(488,p 0x1b6d529282641cc3462902946),(487,p 0x1b5d529282641cc3462902946),(244,p 0xdaea94941320e61a3148),(488,p 0xdaea9494111ce61a2948)] ?_
  decide +kernel

theorem step67743 : Forces 14 118 12 [1,4,9,0,10,7,0,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step67744 : Forces 14 118 12 [1,4,9,11,10,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step67745 : Forces 14 118 12 [1,4,9,0,10,7,11,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67746 : Forces 14 118 12 [1,4,9,0,10,7,0,3,11,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step114196 : Forces 14 118 13 [1,4,9,0,10,7,0,3,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114197 : Forces 14 118 13 [1,4,9,12,10,7,0,3,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114198 : Forces 14 118 13 [1,4,9,0,10,7,12,3,0,11,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8a94940949c68a41842082102),(1,p 0x5ad64c94a02108),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step114199 : Forces 14 118 13 [1,4,9,0,10,7,0,3,12,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step177795 : Forces 14 118 16 [1,4,9,0,10,7,0,3,0,11,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step177796 : Forces 14 118 16 [1,4,9,15,10,7,0,3,0,11,12,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step177797 : Forces 14 118 16 [1,4,9,0,10,7,15,3,0,11,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step177798 : Forces 14 118 16 [1,4,9,0,10,7,0,3,15,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step168516 : Forces 14 118 15 [1,4,9,0,10,7,0,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step177795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177796⟩, True.intro⟩, True.intro⟩, step177797⟩, True.intro⟩, step177798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150940 : Forces 14 118 14 [1,4,9,0,10,7,0,3,0,11,12,6,2] [] Required := by
  refine advance 0 3 ?_ step168516
  decide +kernel

theorem step114200 : Forces 14 118 13 [1,4,9,0,10,7,0,3,0,11,12,6,2] [] Required := by
  refine advance 1 3 ?_ step150940
  decide +kernel

theorem step67747 : Forces 14 118 12 [1,4,9,0,10,7,0,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step114196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114197⟩, True.intro⟩, True.intro⟩, step114198⟩, True.intro⟩, step114199⟩, True.intro⟩, step114200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67748 : Forces 14 118 12 [1,4,9,0,10,7,0,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step35666 : Forces 14 118 11 [1,4,9,0,10,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67744⟩, True.intro⟩, True.intro⟩, step67745⟩, True.intro⟩, step67746⟩, step67747⟩, step67748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35667 : Forces 14 118 11 [1,4,9,0,0,7,10,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step35668 : Forces 14 118 11 [1,4,9,0,0,7,0,3,10,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step67749 : Forces 14 118 12 [1,4,9,0,0,7,0,3,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67750 : Forces 14 118 12 [1,4,9,11,0,7,0,3,0,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282641cc3c62902946),(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step114201 : Forces 14 118 13 [1,4,9,0,11,7,0,3,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114202 : Forces 14 118 13 [1,4,9,12,11,7,0,3,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114203 : Forces 14 118 13 [1,4,9,0,11,7,12,3,0,10,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8a94940949c68a41842082102),(1,p 0x5ad64c94a02108),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step114204 : Forces 14 118 13 [1,4,9,0,11,7,0,3,12,10,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114205 : Forces 14 118 13 [1,4,9,0,11,7,0,3,0,10,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step67751 : Forces 14 118 12 [1,4,9,0,11,7,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step114201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114202⟩, True.intro⟩, True.intro⟩, step114203⟩, True.intro⟩, step114204⟩, True.intro⟩, step114205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67752 : Forces 14 118 12 [1,4,9,0,0,7,11,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67753 : Forces 14 118 12 [1,4,9,0,0,7,0,3,11,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step67754 : Forces 14 118 12 [1,4,9,0,0,7,0,3,0,10,11,6,2] [] Required := by
  refine priced 10001 [(588,p 0xb94941320e61e68841842082102),(588,p 0xb94941120e61a58841842082102),(589,p 0xa94941120e61a58841842082102),(588,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step35669 : Forces 14 118 11 [1,4,9,0,0,7,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step67749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67750⟩, step67751⟩, True.intro⟩, step67752⟩, True.intro⟩, step67753⟩, True.intro⟩, step67754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35670 : Forces 14 118 11 [1,4,9,0,0,7,0,3,0,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2e992940839c6922106)] ?_
  decide +kernel

theorem step18903 : Forces 14 118 10 [1,4,9,0,0,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35665⟩, step35666⟩, True.intro⟩, step35667⟩, True.intro⟩, step35668⟩, step35669⟩, step35670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35671 : Forces 14 118 11 [1,4,0,9,0,7,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step35672 : Forces 14 118 11 [1,4,10,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(122,p 0x6db54a4a0992731118a40c51852882942),(244,p 0x1b6d529282641cc3c62902946),(488,p 0x1b6d529282641cc3462902946),(487,p 0x1b5d529282641cc3462902946),(244,p 0xdaea94941320e61a3148),(488,p 0xdaea9494111ce61a2948)] ?_
  decide +kernel

theorem step35673 : Forces 14 118 11 [1,4,0,9,10,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x6db6cc4a0a92730939441c834618830c2),(323,p 0x36daa52504c839841ca2c418820c2),(322,p 0x2e5294)] ?_
  decide +kernel

theorem step35674 : Forces 14 118 11 [1,4,0,9,0,7,10,3,0,0,0,6,2] [] Required := by
  refine priced 10001 [(85,p 0x6db5ca4a04a4e25262241482c518828c2),(599,p 0x6db5ca4a04a4e252622394824418820c2),(85,p 0x6db54a4a04a4e252622394824418820c2),(428,p 0x6db54a4a04a4e25261e314824418820c2),(427,p 0x36caa525025271e314824418820c2)] ?_
  decide +kernel

theorem step67755 : Forces 14 118 12 [1,4,0,9,0,7,0,3,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step67756 : Forces 14 118 12 [1,4,11,9,0,7,0,3,10,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x6d7294914a41320e61a3148),(1428,p 0x1b54a524529020e71a2948)] ?_
  decide +kernel

theorem step67757 : Forces 14 118 12 [1,4,0,9,11,7,0,3,10,0,0,6,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step67758 : Forces 14 118 12 [1,4,0,9,0,7,11,3,10,0,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0x36d9aa48d5205a8e294626494834618830c2),(371,p 0xdb6529229481e314824418820c2),(555,p 0xdae529229481a314824418820c2),(741,p 0x5ad6)] ?_
  decide +kernel

theorem step67759 : Forces 14 118 12 [1,4,0,9,0,7,0,3,10,11,0,6,2] [] Required := by
  refine priced 10002 [(38,p 0x366ad435691ab41728e622414834618830c2),(537,p 0x366ad435691ab41528e622414834618830c2),(38,p 0x366ad435691ab41528e62241482c518828c2),(153,p 0x366ad4316916b41524e61a314824418820c2),(307,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step114206 : Forces 14 118 13 [1,4,0,9,0,7,0,3,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114207 : Forces 14 118 13 [1,4,12,9,0,7,0,3,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114208 : Forces 14 118 13 [1,4,0,9,12,7,0,3,10,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step114209 : Forces 14 118 13 [1,4,0,9,0,7,12,3,10,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step114210 : Forces 14 118 13 [1,4,0,9,0,7,0,3,10,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67760 : Forces 14 118 12 [1,4,0,9,0,7,0,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step114206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114207⟩, True.intro⟩, step114208⟩, True.intro⟩, step114209⟩, True.intro⟩, True.intro⟩, step114210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35675 : Forces 14 118 11 [1,4,0,9,0,7,0,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step67755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67756⟩, True.intro⟩, step67757⟩, True.intro⟩, step67758⟩, True.intro⟩, True.intro⟩, step67759⟩, step67760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35676 : Forces 14 118 11 [1,4,0,9,0,7,0,3,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step67761 : Forces 14 118 12 [1,4,0,9,0,7,0,3,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67762 : Forces 14 118 12 [1,4,11,9,0,7,0,3,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step67763 : Forces 14 118 12 [1,4,0,9,11,7,0,3,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step67764 : Forces 14 118 12 [1,4,0,9,0,7,11,3,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step114211 : Forces 14 118 13 [1,4,0,9,0,7,0,3,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114212 : Forces 14 118 13 [1,4,12,9,0,7,0,3,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step114213 : Forces 14 118 13 [1,4,0,9,12,7,0,3,11,0,10,6,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48d520a92730939441c834618830c2),(257,p 0x41ce1c318818c2)] ?_
  decide +kernel

theorem step114214 : Forces 14 118 13 [1,4,0,9,0,7,12,3,11,0,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x365292294822314824418820c2)] ?_
  decide +kernel

theorem step114215 : Forces 14 118 13 [1,4,0,9,0,7,0,3,11,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67765 : Forces 14 118 12 [1,4,0,9,0,7,0,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step114211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114212⟩, True.intro⟩, step114213⟩, True.intro⟩, step114214⟩, True.intro⟩, True.intro⟩, step114215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114216 : Forces 14 118 13 [1,4,0,9,0,7,0,3,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step114217 : Forces 14 118 13 [1,4,12,9,0,7,0,3,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step114218 : Forces 14 118 13 [1,4,0,9,12,7,0,3,0,11,10,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step114219 : Forces 14 118 13 [1,4,0,9,0,7,12,3,0,11,10,6,2] [] Required := by
  refine priced 10000 [(217,p 0x6cd4a05a4e292626414834518828c2),(1305,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step114220 : Forces 14 118 13 [1,4,0,9,0,7,0,3,12,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67766 : Forces 14 118 12 [1,4,0,9,0,7,0,3,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step114216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114217⟩, True.intro⟩, step114218⟩, True.intro⟩, step114219⟩, True.intro⟩, step114220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35677 : Forces 14 118 11 [1,4,0,9,0,7,0,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step67761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67762⟩, True.intro⟩, step67763⟩, True.intro⟩, step67764⟩, True.intro⟩, step67765⟩, step67766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18904 : Forces 14 118 10 [1,4,0,9,0,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35672⟩, True.intro⟩, step35673⟩, True.intro⟩, step35674⟩, True.intro⟩, step35675⟩, step35676⟩, step35677⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
