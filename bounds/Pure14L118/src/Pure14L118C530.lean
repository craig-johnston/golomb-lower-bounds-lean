import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33114 : Forces 14 118 11 [1,3,0,0,8,0,0,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step63216 : Forces 14 118 12 [1,3,10,0,8,0,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step63217 : Forces 14 118 12 [1,3,10,11,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step109818 : Forces 14 118 13 [1,3,10,0,8,11,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step109819 : Forces 14 118 13 [1,3,10,12,8,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177193 : Forces 14 118 16 [1,3,10,0,8,11,12,9,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177194 : Forces 14 118 16 [1,3,10,15,8,11,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step177195 : Forces 14 118 16 [1,3,10,0,8,11,12,9,15,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177196 : Forces 14 118 16 [1,3,10,0,8,11,12,9,0,6,15,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step167421 : Forces 14 118 15 [1,3,10,0,8,11,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177195⟩, True.intro⟩, step177196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148710 : Forces 14 118 14 [1,3,10,0,8,11,12,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167421
  decide +kernel

theorem step109820 : Forces 14 118 13 [1,3,10,0,8,11,12,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148710
  decide +kernel

theorem step177197 : Forces 14 118 16 [1,3,10,0,8,11,0,9,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177198 : Forces 14 118 16 [1,3,10,15,8,11,0,9,12,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad24c839839ca)] ?_
  decide +kernel

theorem step182997 : Forces 14 118 17 [1,3,10,0,8,11,15,9,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182998 : Forces 14 118 17 [1,3,10,16,8,11,15,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step182999 : Forces 14 118 17 [1,3,10,0,8,11,15,9,12,6,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step177199 : Forces 14 118 16 [1,3,10,0,8,11,15,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step182997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177200 : Forces 14 118 16 [1,3,10,0,8,11,0,9,12,6,15,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step167422 : Forces 14 118 15 [1,3,10,0,8,11,0,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177198⟩, True.intro⟩, True.intro⟩, step177199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148711 : Forces 14 118 14 [1,3,10,0,8,11,0,9,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167422
  decide +kernel

theorem step109821 : Forces 14 118 13 [1,3,10,0,8,11,0,9,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148711
  decide +kernel

theorem step109822 : Forces 14 118 13 [1,3,10,0,8,11,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63218 : Forces 14 118 12 [1,3,10,0,8,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109819⟩, True.intro⟩, True.intro⟩, step109820⟩, True.intro⟩, step109821⟩, True.intro⟩, step109822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109823 : Forces 14 118 13 [1,3,10,0,8,0,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step109824 : Forces 14 118 13 [1,3,10,12,8,0,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109825 : Forces 14 118 13 [1,3,10,0,8,12,11,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step109826 : Forces 14 118 13 [1,3,10,0,8,0,11,9,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step109827 : Forces 14 118 13 [1,3,10,0,8,0,11,9,0,6,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step63219 : Forces 14 118 12 [1,3,10,0,8,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109824⟩, True.intro⟩, step109825⟩, True.intro⟩, True.intro⟩, step109826⟩, True.intro⟩, step109827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109828 : Forces 14 118 13 [1,3,10,0,8,0,0,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step109829 : Forces 14 118 13 [1,3,10,12,8,0,0,9,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step109830 : Forces 14 118 13 [1,3,10,0,8,12,0,9,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step109831 : Forces 14 118 13 [1,3,10,0,8,0,12,9,11,6,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad244731468a41852082902),(1852,p 0x318c)] ?_
  decide +kernel

theorem step109832 : Forces 14 118 13 [1,3,10,0,8,0,0,9,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63220 : Forces 14 118 12 [1,3,10,0,8,0,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109829⟩, True.intro⟩, step109830⟩, step109831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63221 : Forces 14 118 12 [1,3,10,0,8,0,0,9,0,6,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step33115 : Forces 14 118 11 [1,3,10,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63217⟩, True.intro⟩, step63218⟩, step63219⟩, True.intro⟩, step63220⟩, True.intro⟩, step63221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63222 : Forces 14 118 12 [1,3,0,10,8,0,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step63223 : Forces 14 118 12 [1,3,11,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step109833 : Forces 14 118 13 [1,3,0,10,8,11,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109834 : Forces 14 118 13 [1,3,12,10,8,11,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148712 : Forces 14 118 14 [1,3,0,10,8,11,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148713 : Forces 14 118 14 [1,3,13,10,8,11,12,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step148714 : Forces 14 118 14 [1,3,0,10,8,11,12,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148715 : Forces 14 118 14 [1,3,0,10,8,11,12,9,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step109835 : Forces 14 118 13 [1,3,0,10,8,11,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148714⟩, True.intro⟩, step148715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109836 : Forces 14 118 13 [1,3,0,10,8,11,0,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step109837 : Forces 14 118 13 [1,3,0,10,8,11,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63224 : Forces 14 118 12 [1,3,0,10,8,11,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109835⟩, True.intro⟩, step109836⟩, True.intro⟩, step109837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109838 : Forces 14 118 13 [1,3,0,10,8,0,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step109839 : Forces 14 118 13 [1,3,12,10,8,0,11,9,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step109840 : Forces 14 118 13 [1,3,0,10,8,12,11,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step109841 : Forces 14 118 13 [1,3,0,10,8,0,11,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step109842 : Forces 14 118 13 [1,3,0,10,8,0,11,9,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step63225 : Forces 14 118 12 [1,3,0,10,8,0,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109839⟩, True.intro⟩, True.intro⟩, step109840⟩, True.intro⟩, True.intro⟩, step109841⟩, True.intro⟩, step109842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63226 : Forces 14 118 12 [1,3,0,10,8,0,0,9,11,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step63227 : Forces 14 118 12 [1,3,0,10,8,0,0,9,0,6,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step33116 : Forces 14 118 11 [1,3,0,10,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63223⟩, True.intro⟩, True.intro⟩, step63224⟩, step63225⟩, True.intro⟩, step63226⟩, True.intro⟩, step63227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63228 : Forces 14 118 12 [1,3,0,0,8,10,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step109843 : Forces 14 118 13 [1,3,11,0,8,10,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step109844 : Forces 14 118 13 [1,3,11,12,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148716 : Forces 14 118 14 [1,3,11,0,8,10,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148717 : Forces 14 118 14 [1,3,11,13,8,10,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148718 : Forces 14 118 14 [1,3,11,0,8,10,12,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step148719 : Forces 14 118 14 [1,3,11,0,8,10,12,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step109845 : Forces 14 118 13 [1,3,11,0,8,10,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148718⟩, True.intro⟩, step148719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109846 : Forces 14 118 13 [1,3,11,0,8,10,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step109847 : Forces 14 118 13 [1,3,11,0,8,10,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step63229 : Forces 14 118 12 [1,3,11,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109844⟩, True.intro⟩, True.intro⟩, step109845⟩, True.intro⟩, step109846⟩, True.intro⟩, step109847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109848 : Forces 14 118 13 [1,3,0,11,8,10,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109849 : Forces 14 118 13 [1,3,12,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148720 : Forces 14 118 14 [1,3,0,11,8,10,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148721 : Forces 14 118 14 [1,3,13,11,8,10,12,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step148722 : Forces 14 118 14 [1,3,0,11,8,10,12,9,13,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step148723 : Forces 14 118 14 [1,3,0,11,8,10,12,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step109850 : Forces 14 118 13 [1,3,0,11,8,10,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148722⟩, True.intro⟩, step148723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109851 : Forces 14 118 13 [1,3,0,11,8,10,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step109852 : Forces 14 118 13 [1,3,0,11,8,10,0,9,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step63230 : Forces 14 118 12 [1,3,0,11,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109850⟩, True.intro⟩, step109851⟩, True.intro⟩, step109852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109853 : Forces 14 118 13 [1,3,0,0,8,10,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step148724 : Forces 14 118 14 [1,3,12,0,8,10,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148725 : Forces 14 118 14 [1,3,12,13,8,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step167423 : Forces 14 118 15 [1,3,12,0,8,10,11,9,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167424 : Forces 14 118 15 [1,3,12,14,8,10,11,9,13,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step167425 : Forces 14 118 15 [1,3,12,0,8,10,11,9,13,6,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step148726 : Forces 14 118 14 [1,3,12,0,8,10,11,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148727 : Forces 14 118 14 [1,3,12,0,8,10,11,9,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step109854 : Forces 14 118 13 [1,3,12,0,8,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148726⟩, True.intro⟩, step148727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109855 : Forces 14 118 13 [1,3,0,12,8,10,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109856 : Forces 14 118 13 [1,3,0,0,8,10,11,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step109857 : Forces 14 118 13 [1,3,0,0,8,10,11,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step63231 : Forces 14 118 12 [1,3,0,0,8,10,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109854⟩, step109855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109856⟩, True.intro⟩, step109857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109858 : Forces 14 118 13 [1,3,0,0,8,10,0,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step148728 : Forces 14 118 14 [1,3,12,0,8,10,0,9,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step148729 : Forces 14 118 14 [1,3,12,13,8,10,0,9,11,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730939439c8)] ?_
  decide +kernel

theorem step167426 : Forces 14 118 15 [1,3,12,0,8,10,13,9,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167427 : Forces 14 118 15 [1,3,12,14,8,10,13,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step167428 : Forces 14 118 15 [1,3,12,0,8,10,13,9,11,6,14,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step148730 : Forces 14 118 14 [1,3,12,0,8,10,13,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148731 : Forces 14 118 14 [1,3,12,0,8,10,0,9,11,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step109859 : Forces 14 118 13 [1,3,12,0,8,10,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148729⟩, True.intro⟩, True.intro⟩, step148730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109860 : Forces 14 118 13 [1,3,0,12,8,10,0,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step148732 : Forces 14 118 14 [1,3,0,0,8,10,12,9,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step148733 : Forces 14 118 14 [1,3,13,0,8,10,12,9,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148734 : Forces 14 118 14 [1,3,0,13,8,10,12,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148735 : Forces 14 118 14 [1,3,0,0,8,10,12,9,11,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step109861 : Forces 14 118 13 [1,3,0,0,8,10,12,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148733⟩, step148734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109862 : Forces 14 118 13 [1,3,0,0,8,10,0,9,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63232 : Forces 14 118 12 [1,3,0,0,8,10,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109859⟩, step109860⟩, True.intro⟩, True.intro⟩, step109861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63233 : Forces 14 118 12 [1,3,0,0,8,10,0,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33117 : Forces 14 118 11 [1,3,0,0,8,10,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63229⟩, step63230⟩, True.intro⟩, True.intro⟩, step63231⟩, True.intro⟩, step63232⟩, True.intro⟩, step63233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63234 : Forces 14 118 12 [1,3,0,0,8,0,10,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step109863 : Forces 14 118 13 [1,3,11,0,8,0,10,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step109864 : Forces 14 118 13 [1,3,11,12,8,0,10,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step148736 : Forces 14 118 14 [1,3,11,0,8,12,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148737 : Forces 14 118 14 [1,3,11,13,8,12,10,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step148738 : Forces 14 118 14 [1,3,11,0,8,12,10,9,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148739 : Forces 14 118 14 [1,3,11,0,8,12,10,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109865 : Forces 14 118 13 [1,3,11,0,8,12,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148738⟩, True.intro⟩, step148739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148740 : Forces 14 118 14 [1,3,11,0,8,0,10,9,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step148741 : Forces 14 118 14 [1,3,11,13,8,0,10,9,12,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step148742 : Forces 14 118 14 [1,3,11,0,8,13,10,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step148743 : Forces 14 118 14 [1,3,11,0,8,0,10,9,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109866 : Forces 14 118 13 [1,3,11,0,8,0,10,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148741⟩, True.intro⟩, step148742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109867 : Forces 14 118 13 [1,3,11,0,8,0,10,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63235 : Forces 14 118 12 [1,3,11,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109864⟩, True.intro⟩, step109865⟩, True.intro⟩, True.intro⟩, step109866⟩, True.intro⟩, step109867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63236 : Forces 14 118 12 [1,3,0,11,8,0,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step63237 : Forces 14 118 12 [1,3,0,0,8,11,10,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step109868 : Forces 14 118 13 [1,3,0,0,8,0,10,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step148744 : Forces 14 118 14 [1,3,12,0,8,0,10,9,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step148745 : Forces 14 118 14 [1,3,12,13,8,0,10,9,11,6,0,5,2] [] Required := by
  refine collision 1 5 6 10 36 ?_
  decide +kernel

theorem step167429 : Forces 14 118 15 [1,3,12,0,8,13,10,9,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167430 : Forces 14 118 15 [1,3,12,14,8,13,10,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step167431 : Forces 14 118 15 [1,3,12,0,8,13,10,9,11,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step148746 : Forces 14 118 14 [1,3,12,0,8,13,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148747 : Forces 14 118 14 [1,3,12,0,8,0,10,9,11,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step109869 : Forces 14 118 13 [1,3,12,0,8,0,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148745⟩, True.intro⟩, step148746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109870 : Forces 14 118 13 [1,3,0,12,8,0,10,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step109871 : Forces 14 118 13 [1,3,0,0,8,12,10,9,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step109872 : Forces 14 118 13 [1,3,0,0,8,0,10,9,11,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63238 : Forces 14 118 12 [1,3,0,0,8,0,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109869⟩, step109870⟩, True.intro⟩, step109871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63239 : Forces 14 118 12 [1,3,0,0,8,0,10,9,0,6,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step33118 : Forces 14 118 11 [1,3,0,0,8,0,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63235⟩, step63236⟩, True.intro⟩, step63237⟩, True.intro⟩, True.intro⟩, step63238⟩, True.intro⟩, step63239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63240 : Forces 14 118 12 [1,3,0,0,8,0,0,9,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step109873 : Forces 14 118 13 [1,3,11,0,8,0,0,9,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step109874 : Forces 14 118 13 [1,3,11,12,8,0,0,9,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a16b4954473143188)] ?_
  decide +kernel

theorem step148748 : Forces 14 118 14 [1,3,11,0,8,12,0,9,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step148749 : Forces 14 118 14 [1,3,11,13,8,12,0,9,10,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730939439c8)] ?_
  decide +kernel

theorem step148750 : Forces 14 118 14 [1,3,11,0,8,12,13,9,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step148751 : Forces 14 118 14 [1,3,11,0,8,12,0,9,10,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109875 : Forces 14 118 13 [1,3,11,0,8,12,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148749⟩, True.intro⟩, True.intro⟩, step148750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148752 : Forces 14 118 14 [1,3,11,0,8,0,12,9,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step148753 : Forces 14 118 14 [1,3,11,13,8,0,12,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148754 : Forces 14 118 14 [1,3,11,0,8,13,12,9,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step148755 : Forces 14 118 14 [1,3,11,0,8,0,12,9,10,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step109876 : Forces 14 118 13 [1,3,11,0,8,0,12,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148753⟩, True.intro⟩, step148754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109877 : Forces 14 118 13 [1,3,11,0,8,0,0,9,10,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63241 : Forces 14 118 12 [1,3,11,0,8,0,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109874⟩, True.intro⟩, step109875⟩, step109876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63242 : Forces 14 118 12 [1,3,0,11,8,0,0,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step63243 : Forces 14 118 12 [1,3,0,0,8,11,0,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step109878 : Forces 14 118 13 [1,3,0,0,8,0,11,9,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step109879 : Forces 14 118 13 [1,3,12,0,8,0,11,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109880 : Forces 14 118 13 [1,3,0,12,8,0,11,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step109881 : Forces 14 118 13 [1,3,0,0,8,12,11,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step109882 : Forces 14 118 13 [1,3,0,0,8,0,11,9,10,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63244 : Forces 14 118 12 [1,3,0,0,8,0,11,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109879⟩, step109880⟩, True.intro⟩, step109881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63245 : Forces 14 118 12 [1,3,0,0,8,0,0,9,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33119 : Forces 14 118 11 [1,3,0,0,8,0,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63241⟩, step63242⟩, True.intro⟩, step63243⟩, step63244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33120 : Forces 14 118 11 [1,3,0,0,8,0,0,9,0,6,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b2d2826890628f2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(667,p 0x3c63182108)] ?_
  decide +kernel

theorem step17605 : Forces 14 118 10 [1,3,0,0,8,0,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33115⟩, step33116⟩, True.intro⟩, step33117⟩, step33118⟩, True.intro⟩, step33119⟩, True.intro⟩, step33120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33121 : Forces 14 118 11 [1,3,0,0,8,0,0,0,9,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step33122 : Forces 14 118 11 [1,3,10,0,8,0,0,0,9,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5913c63182108)] ?_
  decide +kernel

theorem step33123 : Forces 14 118 11 [1,3,0,10,8,0,0,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step63246 : Forces 14 118 12 [1,3,0,0,8,10,0,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step63247 : Forces 14 118 12 [1,3,11,0,8,10,0,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63248 : Forces 14 118 12 [1,3,0,11,8,10,0,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step109883 : Forces 14 118 13 [1,3,0,0,8,10,11,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step109884 : Forces 14 118 13 [1,3,12,0,8,10,11,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109885 : Forces 14 118 13 [1,3,0,12,8,10,11,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step109886 : Forces 14 118 13 [1,3,0,0,8,10,11,12,9,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109887 : Forces 14 118 13 [1,3,0,0,8,10,11,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step63249 : Forces 14 118 12 [1,3,0,0,8,10,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step109883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109884⟩, step109885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109886⟩, True.intro⟩, True.intro⟩, step109887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109888 : Forces 14 118 13 [1,3,0,0,8,10,0,11,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step109889 : Forces 14 118 13 [1,3,12,0,8,10,0,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109890 : Forces 14 118 13 [1,3,0,12,8,10,0,11,9,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step148756 : Forces 14 118 14 [1,3,0,0,8,10,12,11,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step167432 : Forces 14 118 15 [1,3,13,0,8,10,12,11,9,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167433 : Forces 14 118 15 [1,3,13,14,8,10,12,11,9,6,0,5,2] [] Required := by
  refine collision 1 5 6 10 38 ?_
  decide +kernel

theorem step167434 : Forces 14 118 15 [1,3,13,0,8,10,12,11,9,6,14,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step148757 : Forces 14 118 14 [1,3,13,0,8,10,12,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step167432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148758 : Forces 14 118 14 [1,3,0,13,8,10,12,11,9,6,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148759 : Forces 14 118 14 [1,3,0,0,8,10,12,11,9,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step109891 : Forces 14 118 13 [1,3,0,0,8,10,12,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step148756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148757⟩, step148758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109892 : Forces 14 118 13 [1,3,0,0,8,10,0,11,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step63250 : Forces 14 118 12 [1,3,0,0,8,10,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step109888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109889⟩, step109890⟩, True.intro⟩, True.intro⟩, step109891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63251 : Forces 14 118 12 [1,3,0,0,8,10,0,0,9,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33124 : Forces 14 118 11 [1,3,0,0,8,10,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63247⟩, step63248⟩, True.intro⟩, True.intro⟩, step63249⟩, step63250⟩, True.intro⟩, True.intro⟩, step63251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63252 : Forces 14 118 12 [1,3,0,0,8,0,10,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step63253 : Forces 14 118 12 [1,3,11,0,8,0,10,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63254 : Forces 14 118 12 [1,3,0,11,8,0,10,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step109893 : Forces 14 118 13 [1,3,0,0,8,11,10,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step109894 : Forces 14 118 13 [1,3,12,0,8,11,10,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109895 : Forces 14 118 13 [1,3,0,12,8,11,10,0,9,6,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step109896 : Forces 14 118 13 [1,3,0,0,8,11,10,12,9,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step109897 : Forces 14 118 13 [1,3,0,0,8,11,10,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63255 : Forces 14 118 12 [1,3,0,0,8,11,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step109893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109894⟩, step109895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109896⟩, True.intro⟩, True.intro⟩, step109897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109898 : Forces 14 118 13 [1,3,0,0,8,0,10,11,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step109899 : Forces 14 118 13 [1,3,12,0,8,0,10,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109900 : Forces 14 118 13 [1,3,0,12,8,0,10,11,9,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step109901 : Forces 14 118 13 [1,3,0,0,8,12,10,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step109902 : Forces 14 118 13 [1,3,0,0,8,0,10,11,9,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step63256 : Forces 14 118 12 [1,3,0,0,8,0,10,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step109898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109899⟩, step109900⟩, True.intro⟩, step109901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63257 : Forces 14 118 12 [1,3,0,0,8,0,10,0,9,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33125 : Forces 14 118 11 [1,3,0,0,8,0,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63253⟩, step63254⟩, True.intro⟩, step63255⟩, True.intro⟩, step63256⟩, True.intro⟩, True.intro⟩, step63257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63258 : Forces 14 118 12 [1,3,0,0,8,0,0,10,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step63259 : Forces 14 118 12 [1,3,11,0,8,0,0,10,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63260 : Forces 14 118 12 [1,3,0,11,8,0,0,10,9,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step63261 : Forces 14 118 12 [1,3,0,0,8,11,0,10,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step109903 : Forces 14 118 13 [1,3,0,0,8,0,11,10,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step109904 : Forces 14 118 13 [1,3,12,0,8,0,11,10,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109905 : Forces 14 118 13 [1,3,0,12,8,0,11,10,9,6,0,5,2] [] Required := by
  refine priced 5001 [(95,p 0xd9ab50d5a46ad0549314418834618830c2),(286,p 0xd9ab50d5a45ad04c831439882c518828c2),(143,p 0x6cd5a85ad24c731431882c518828c2)] ?_
  decide +kernel

theorem step148760 : Forces 14 118 14 [1,3,0,0,8,12,11,10,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step167435 : Forces 14 118 15 [1,3,13,0,8,12,11,10,9,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167436 : Forces 14 118 15 [1,3,13,14,8,12,11,10,9,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step167437 : Forces 14 118 15 [1,3,13,0,8,12,11,10,9,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step148761 : Forces 14 118 14 [1,3,13,0,8,12,11,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step167435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148762 : Forces 14 118 14 [1,3,0,13,8,12,11,10,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148763 : Forces 14 118 14 [1,3,0,0,8,12,11,10,9,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109906 : Forces 14 118 13 [1,3,0,0,8,12,11,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step148760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148761⟩, step148762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109907 : Forces 14 118 13 [1,3,0,0,8,0,11,10,9,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63262 : Forces 14 118 12 [1,3,0,0,8,0,11,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step109903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109904⟩, step109905⟩, True.intro⟩, step109906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63263 : Forces 14 118 12 [1,3,0,0,8,0,0,10,9,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step33126 : Forces 14 118 11 [1,3,0,0,8,0,0,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63259⟩, step63260⟩, True.intro⟩, step63261⟩, step63262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33127 : Forces 14 118 11 [1,3,0,0,8,0,0,0,9,6,10,5,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step17606 : Forces 14 118 10 [1,3,0,0,8,0,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step33121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33122⟩, step33123⟩, True.intro⟩, step33124⟩, step33125⟩, step33126⟩, True.intro⟩, True.intro⟩, step33127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17607 : Forces 14 118 10 [1,3,0,0,8,0,0,0,0,6,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step17608 : Forces 14 118 10 [1,3,0,0,0,8,0,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
