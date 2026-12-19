import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30693 : Forces 14 118 11 [1,3,0,0,9,0,0,7,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step56916 : Forces 14 118 12 [1,3,10,0,9,0,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step56917 : Forces 14 118 12 [1,3,10,11,9,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step97688 : Forces 14 118 13 [1,3,10,0,9,11,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97689 : Forces 14 118 13 [1,3,10,12,9,11,0,7,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175251 : Forces 14 118 16 [1,3,10,0,9,11,12,7,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175252 : Forces 14 118 16 [1,3,10,15,9,11,12,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step175253 : Forces 14 118 16 [1,3,10,0,9,11,12,7,15,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step175254 : Forces 14 118 16 [1,3,10,0,9,11,12,7,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step164483 : Forces 14 118 15 [1,3,10,0,9,11,12,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175253⟩, True.intro⟩, step175254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138854 : Forces 14 118 14 [1,3,10,0,9,11,12,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164483
  decide +kernel

theorem step97690 : Forces 14 118 13 [1,3,10,0,9,11,12,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138854
  decide +kernel

theorem step175255 : Forces 14 118 16 [1,3,10,0,9,11,0,7,12,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step175256 : Forces 14 118 16 [1,3,10,15,9,11,0,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step181743 : Forces 14 118 17 [1,3,10,0,9,11,15,7,12,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181744 : Forces 14 118 17 [1,3,10,16,9,11,15,7,12,5,0,6,2] [] Required := by
  refine collision 0 5 6 10 39 ?_
  decide +kernel

theorem step181745 : Forces 14 118 17 [1,3,10,0,9,11,15,7,12,5,16,6,2] [] Required := by
  refine collision 7 10 10 13 24 ?_
  decide +kernel

theorem step175257 : Forces 14 118 16 [1,3,10,0,9,11,15,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step181743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175258 : Forces 14 118 16 [1,3,10,0,9,11,0,7,12,5,15,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step164484 : Forces 14 118 15 [1,3,10,0,9,11,0,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step175255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175256⟩, True.intro⟩, True.intro⟩, step175257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138855 : Forces 14 118 14 [1,3,10,0,9,11,0,7,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164484
  decide +kernel

theorem step97691 : Forces 14 118 13 [1,3,10,0,9,11,0,7,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138855
  decide +kernel

theorem step97692 : Forces 14 118 13 [1,3,10,0,9,11,0,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56918 : Forces 14 118 12 [1,3,10,0,9,11,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97689⟩, True.intro⟩, True.intro⟩, step97690⟩, True.intro⟩, step97691⟩, True.intro⟩, step97692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97693 : Forces 14 118 13 [1,3,10,0,9,0,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97694 : Forces 14 118 13 [1,3,10,12,9,0,11,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step175259 : Forces 14 118 16 [1,3,10,0,9,12,11,7,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175260 : Forces 14 118 16 [1,3,10,15,9,12,11,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step181746 : Forces 14 118 17 [1,3,10,0,9,12,11,7,15,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181747 : Forces 14 118 17 [1,3,10,16,9,12,11,7,15,5,0,6,2] [] Required := by
  refine collision 1 5 6 10 38 ?_
  decide +kernel

theorem step181748 : Forces 14 118 17 [1,3,10,0,9,12,11,7,15,5,16,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step175261 : Forces 14 118 16 [1,3,10,0,9,12,11,7,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step181746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175262 : Forces 14 118 16 [1,3,10,0,9,12,11,7,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step164485 : Forces 14 118 15 [1,3,10,0,9,12,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175261⟩, True.intro⟩, step175262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138856 : Forces 14 118 14 [1,3,10,0,9,12,11,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164485
  decide +kernel

theorem step97695 : Forces 14 118 13 [1,3,10,0,9,12,11,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138856
  decide +kernel

theorem step97696 : Forces 14 118 13 [1,3,10,0,9,0,11,7,12,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831468a41852082902),(555,p 0x6cd5a862d244831468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step97697 : Forces 14 118 13 [1,3,10,0,9,0,11,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56919 : Forces 14 118 12 [1,3,10,0,9,0,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97694⟩, True.intro⟩, step97695⟩, True.intro⟩, True.intro⟩, step97696⟩, True.intro⟩, step97697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56920 : Forces 14 118 12 [1,3,10,0,9,0,0,7,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468a41852082902),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step56921 : Forces 14 118 12 [1,3,10,0,9,0,0,7,0,5,11,6,2] [] Required := by
  refine priced 5 [(1,p 0xb9494113c631458841842082102),(2,p 0x39ce)] ?_
  decide +kernel

theorem step30694 : Forces 14 118 11 [1,3,10,0,9,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56917⟩, True.intro⟩, step56918⟩, step56919⟩, True.intro⟩, step56920⟩, True.intro⟩, step56921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56922 : Forces 14 118 12 [1,3,0,10,9,0,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step56923 : Forces 14 118 12 [1,3,11,10,9,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step97698 : Forces 14 118 13 [1,3,0,10,9,11,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97699 : Forces 14 118 13 [1,3,12,10,9,11,0,7,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step97700 : Forces 14 118 13 [1,3,0,10,9,11,12,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97701 : Forces 14 118 13 [1,3,0,10,9,11,0,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step97702 : Forces 14 118 13 [1,3,0,10,9,11,0,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56924 : Forces 14 118 12 [1,3,0,10,9,11,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97700⟩, True.intro⟩, step97701⟩, True.intro⟩, step97702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97703 : Forces 14 118 13 [1,3,0,10,9,0,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97704 : Forces 14 118 13 [1,3,12,10,9,0,11,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step138857 : Forces 14 118 14 [1,3,0,10,9,12,11,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138858 : Forces 14 118 14 [1,3,13,10,9,12,11,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step138859 : Forces 14 118 14 [1,3,0,10,9,12,11,7,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138860 : Forces 14 118 14 [1,3,0,10,9,12,11,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97705 : Forces 14 118 13 [1,3,0,10,9,12,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138859⟩, True.intro⟩, step138860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97706 : Forces 14 118 13 [1,3,0,10,9,0,11,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step97707 : Forces 14 118 13 [1,3,0,10,9,0,11,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56925 : Forces 14 118 12 [1,3,0,10,9,0,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97704⟩, True.intro⟩, True.intro⟩, step97705⟩, True.intro⟩, True.intro⟩, step97706⟩, True.intro⟩, step97707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56926 : Forces 14 118 12 [1,3,0,10,9,0,0,7,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step56927 : Forces 14 118 12 [1,3,0,10,9,0,0,7,0,5,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step30695 : Forces 14 118 11 [1,3,0,10,9,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56923⟩, True.intro⟩, True.intro⟩, step56924⟩, step56925⟩, True.intro⟩, step56926⟩, True.intro⟩, step56927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56928 : Forces 14 118 12 [1,3,0,0,9,10,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step97708 : Forces 14 118 13 [1,3,11,0,9,10,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97709 : Forces 14 118 13 [1,3,11,12,9,10,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step97710 : Forces 14 118 13 [1,3,11,0,9,10,12,7,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97711 : Forces 14 118 13 [1,3,11,0,9,10,0,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step97712 : Forces 14 118 13 [1,3,11,0,9,10,0,7,0,5,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56929 : Forces 14 118 12 [1,3,11,0,9,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97709⟩, True.intro⟩, True.intro⟩, step97710⟩, True.intro⟩, step97711⟩, True.intro⟩, step97712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97713 : Forces 14 118 13 [1,3,0,11,9,10,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97714 : Forces 14 118 13 [1,3,12,11,9,10,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step97715 : Forces 14 118 13 [1,3,0,11,9,10,12,7,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97716 : Forces 14 118 13 [1,3,0,11,9,10,0,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step97717 : Forces 14 118 13 [1,3,0,11,9,10,0,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56930 : Forces 14 118 12 [1,3,0,11,9,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97715⟩, True.intro⟩, step97716⟩, True.intro⟩, step97717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97718 : Forces 14 118 13 [1,3,0,0,9,10,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138861 : Forces 14 118 14 [1,3,12,0,9,10,11,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138862 : Forces 14 118 14 [1,3,12,13,9,10,11,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step138863 : Forces 14 118 14 [1,3,12,0,9,10,11,7,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138864 : Forces 14 118 14 [1,3,12,0,9,10,11,7,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97719 : Forces 14 118 13 [1,3,12,0,9,10,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138863⟩, True.intro⟩, step138864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97720 : Forces 14 118 13 [1,3,0,12,9,10,11,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step97721 : Forces 14 118 13 [1,3,0,0,9,10,11,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step97722 : Forces 14 118 13 [1,3,0,0,9,10,11,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56931 : Forces 14 118 12 [1,3,0,0,9,10,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97719⟩, step97720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97721⟩, True.intro⟩, step97722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56932 : Forces 14 118 12 [1,3,0,0,9,10,0,7,11,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56933 : Forces 14 118 12 [1,3,0,0,9,10,0,7,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step30696 : Forces 14 118 11 [1,3,0,0,9,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56929⟩, step56930⟩, True.intro⟩, True.intro⟩, step56931⟩, True.intro⟩, step56932⟩, True.intro⟩, step56933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56934 : Forces 14 118 12 [1,3,0,0,9,0,10,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step97723 : Forces 14 118 13 [1,3,11,0,9,0,10,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97724 : Forces 14 118 13 [1,3,11,12,9,0,10,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step138865 : Forces 14 118 14 [1,3,11,0,9,12,10,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138866 : Forces 14 118 14 [1,3,11,13,9,12,10,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step181749 : Forces 14 118 17 [1,3,11,0,9,12,10,7,13,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181750 : Forces 14 118 17 [1,3,11,16,9,12,10,7,13,5,0,6,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step181751 : Forces 14 118 17 [1,3,11,0,9,12,10,7,13,5,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step175263 : Forces 14 118 16 [1,3,11,0,9,12,10,7,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step181749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164486 : Forces 14 118 15 [1,3,11,0,9,12,10,7,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175263
  decide +kernel

theorem step138867 : Forces 14 118 14 [1,3,11,0,9,12,10,7,13,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164486
  decide +kernel

theorem step138868 : Forces 14 118 14 [1,3,11,0,9,12,10,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97725 : Forces 14 118 13 [1,3,11,0,9,12,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138867⟩, True.intro⟩, step138868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97726 : Forces 14 118 13 [1,3,11,0,9,0,10,7,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97727 : Forces 14 118 13 [1,3,11,0,9,0,10,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56935 : Forces 14 118 12 [1,3,11,0,9,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97724⟩, True.intro⟩, step97725⟩, True.intro⟩, True.intro⟩, step97726⟩, True.intro⟩, step97727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97728 : Forces 14 118 13 [1,3,0,11,9,0,10,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97729 : Forces 14 118 13 [1,3,12,11,9,0,10,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step138869 : Forces 14 118 14 [1,3,0,11,9,12,10,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138870 : Forces 14 118 14 [1,3,13,11,9,12,10,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138871 : Forces 14 118 14 [1,3,0,11,9,12,10,7,13,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step138872 : Forces 14 118 14 [1,3,0,11,9,12,10,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97730 : Forces 14 118 13 [1,3,0,11,9,12,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138871⟩, True.intro⟩, step138872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97731 : Forces 14 118 13 [1,3,0,11,9,0,10,7,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97732 : Forces 14 118 13 [1,3,0,11,9,0,10,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56936 : Forces 14 118 12 [1,3,0,11,9,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97729⟩, True.intro⟩, True.intro⟩, step97730⟩, True.intro⟩, True.intro⟩, step97731⟩, True.intro⟩, step97732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97733 : Forces 14 118 13 [1,3,0,0,9,11,10,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138873 : Forces 14 118 14 [1,3,12,0,9,11,10,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138874 : Forces 14 118 14 [1,3,12,13,9,11,10,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step138875 : Forces 14 118 14 [1,3,12,0,9,11,10,7,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step138876 : Forces 14 118 14 [1,3,12,0,9,11,10,7,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97734 : Forces 14 118 13 [1,3,12,0,9,11,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138875⟩, True.intro⟩, step138876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97735 : Forces 14 118 13 [1,3,0,12,9,11,10,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step97736 : Forces 14 118 13 [1,3,0,0,9,11,10,7,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97737 : Forces 14 118 13 [1,3,0,0,9,11,10,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56937 : Forces 14 118 12 [1,3,0,0,9,11,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97734⟩, step97735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97736⟩, True.intro⟩, step97737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56938 : Forces 14 118 12 [1,3,0,0,9,0,10,7,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a90628f2c518828c2)] ?_
  decide +kernel

theorem step56939 : Forces 14 118 12 [1,3,0,0,9,0,10,7,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30697 : Forces 14 118 11 [1,3,0,0,9,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56935⟩, step56936⟩, True.intro⟩, step56937⟩, True.intro⟩, True.intro⟩, step56938⟩, True.intro⟩, step56939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30698 : Forces 14 118 11 [1,3,0,0,9,0,0,7,10,5,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step30699 : Forces 14 118 11 [1,3,0,0,9,0,0,7,0,5,10,6,2] [] Required := by
  refine priced 10002 [(526,p 0x1b2d282a890628f2c518828c2),(176,p 0x1b2d282a890628d2c518828c2),(351,p 0x1529282288e628d24418820c2),(526,p 0x1525282288c628b1c318818c2)] ?_
  decide +kernel

theorem step16604 : Forces 14 118 10 [1,3,0,0,9,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30694⟩, step30695⟩, True.intro⟩, step30696⟩, step30697⟩, True.intro⟩, step30698⟩, True.intro⟩, step30699⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
