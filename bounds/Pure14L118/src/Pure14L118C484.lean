import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32561 : Forces 14 118 11 [1,3,9,0,8,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step32562 : Forces 14 118 11 [1,3,9,10,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step61404 : Forces 14 118 12 [1,3,9,0,8,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step61405 : Forces 14 118 12 [1,3,9,11,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step61406 : Forces 14 118 12 [1,3,9,0,8,10,11,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step61407 : Forces 14 118 12 [1,3,9,0,8,10,0,6,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step166600 : Forces 14 118 15 [1,3,9,0,8,10,0,6,0,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step166601 : Forces 14 118 15 [1,3,9,14,8,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0x366ad46cb4a0a94730839439c8),(550,p 0x366ad46cb4a0a92730839439c8),(31,p 0x1b356a36525054939841ca),(168,p 0x1b356a3252504c839839ca),(321,p 0x1b356a2a52504c839839ca),(107,p 0x1b356a2a525044839839ca),(31,p 0x29291e39cc),(351,p 0x39ce)] ?_
  decide +kernel

theorem step176702 : Forces 14 118 16 [1,3,9,0,8,10,14,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176703 : Forces 14 118 16 [1,3,9,15,8,10,14,6,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step176704 : Forces 14 118 16 [1,3,9,0,8,10,14,6,15,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step176705 : Forces 14 118 16 [1,3,9,0,8,10,14,6,0,11,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166602 : Forces 14 118 15 [1,3,9,0,8,10,14,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step176702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176704⟩, True.intro⟩, step176705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176706 : Forces 14 118 16 [1,3,9,0,8,10,0,6,14,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176707 : Forces 14 118 16 [1,3,9,15,8,10,0,6,14,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad44c839839ca)] ?_
  decide +kernel

theorem step176708 : Forces 14 118 16 [1,3,9,0,8,10,15,6,14,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step176709 : Forces 14 118 16 [1,3,9,0,8,10,0,6,14,11,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166603 : Forces 14 118 15 [1,3,9,0,8,10,0,6,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step176706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176707⟩, True.intro⟩, True.intro⟩, step176708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176710 : Forces 14 118 16 [1,3,9,0,8,10,0,6,0,11,14,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step176711 : Forces 14 118 16 [1,3,9,15,8,10,0,6,0,11,14,5,2] [] Required := by
  refine collision 2 5 9 13 32 ?_
  decide +kernel

theorem step176712 : Forces 14 118 16 [1,3,9,0,8,10,15,6,0,11,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step176713 : Forces 14 118 16 [1,3,9,0,8,10,0,6,15,11,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step166604 : Forces 14 118 15 [1,3,9,0,8,10,0,6,0,11,14,5,2] [] Required := by
  refine splitGap ?_ step176710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176711⟩, True.intro⟩, True.intro⟩, step176712⟩, True.intro⟩, step176713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145823 : Forces 14 118 14 [1,3,9,0,8,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step166600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166601⟩, True.intro⟩, True.intro⟩, step166602⟩, True.intro⟩, step166603⟩, True.intro⟩, step166604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106201 : Forces 14 118 13 [1,3,9,0,8,10,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step145823
  decide +kernel

theorem step61408 : Forces 14 118 12 [1,3,9,0,8,10,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step106201
  decide +kernel

theorem step61409 : Forces 14 118 12 [1,3,9,0,8,10,0,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32563 : Forces 14 118 11 [1,3,9,0,8,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61405⟩, True.intro⟩, True.intro⟩, step61406⟩, True.intro⟩, step61407⟩, step61408⟩, step61409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32564 : Forces 14 118 11 [1,3,9,0,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea9294863182108)] ?_
  decide +kernel

theorem step32565 : Forces 14 118 11 [1,3,9,0,8,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step61410 : Forces 14 118 12 [1,3,9,0,8,0,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step61411 : Forces 14 118 12 [1,3,9,11,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step166605 : Forces 14 118 15 [1,3,9,0,8,11,0,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step166606 : Forces 14 118 15 [1,3,9,14,8,11,0,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0x366ad46cb4a0a94730839439c8),(550,p 0x366ad46cb4a0a92730839439c8),(31,p 0x1b356a36525054939841ca),(168,p 0x1b356a3252504c839839ca),(321,p 0x1b356a2a52504c839839ca),(107,p 0x1b356a2a525044839839ca),(31,p 0x29291e39cc),(351,p 0x39ce)] ?_
  decide +kernel

theorem step176714 : Forces 14 118 16 [1,3,9,0,8,11,14,6,0,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176715 : Forces 14 118 16 [1,3,9,15,8,11,14,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step176716 : Forces 14 118 16 [1,3,9,0,8,11,14,6,15,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step176717 : Forces 14 118 16 [1,3,9,0,8,11,14,6,0,10,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166607 : Forces 14 118 15 [1,3,9,0,8,11,14,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step176714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176716⟩, True.intro⟩, step176717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176718 : Forces 14 118 16 [1,3,9,0,8,11,0,6,14,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176719 : Forces 14 118 16 [1,3,9,15,8,11,0,6,14,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step182605 : Forces 14 118 17 [1,3,9,0,8,11,15,6,14,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182606 : Forces 14 118 17 [1,3,9,16,8,11,15,6,14,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step182607 : Forces 14 118 17 [1,3,9,0,8,11,15,6,14,10,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step176720 : Forces 14 118 16 [1,3,9,0,8,11,15,6,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step182605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176721 : Forces 14 118 16 [1,3,9,0,8,11,0,6,14,10,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166608 : Forces 14 118 15 [1,3,9,0,8,11,0,6,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step176718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176719⟩, True.intro⟩, True.intro⟩, step176720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166609 : Forces 14 118 15 [1,3,9,0,8,11,0,6,0,10,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step145824 : Forces 14 118 14 [1,3,9,0,8,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step166605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166606⟩, True.intro⟩, True.intro⟩, step166607⟩, True.intro⟩, step166608⟩, True.intro⟩, step166609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106202 : Forces 14 118 13 [1,3,9,0,8,11,0,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step145824
  decide +kernel

theorem step61412 : Forces 14 118 12 [1,3,9,0,8,11,0,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step106202
  decide +kernel

theorem step61413 : Forces 14 118 12 [1,3,9,0,8,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step61414 : Forces 14 118 12 [1,3,9,0,8,0,0,6,11,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad63c63182108)] ?_
  decide +kernel

theorem step61415 : Forces 14 118 12 [1,3,9,0,8,0,0,6,0,10,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step32566 : Forces 14 118 11 [1,3,9,0,8,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61411⟩, True.intro⟩, step61412⟩, step61413⟩, True.intro⟩, step61414⟩, True.intro⟩, step61415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32567 : Forces 14 118 11 [1,3,9,0,8,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 9999 [(769,p 0x36a94941344731468a41852082902),(769,p 0x2e99294113463142108),(1539,p 0xba64a504463182108),(769,p 0xaa64a503c63182108)] ?_
  decide +kernel

theorem step17489 : Forces 14 118 10 [1,3,9,0,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32562⟩, True.intro⟩, step32563⟩, step32564⟩, True.intro⟩, step32565⟩, step32566⟩, step32567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32568 : Forces 14 118 11 [1,3,0,9,8,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step32569 : Forces 14 118 11 [1,3,10,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step61416 : Forces 14 118 12 [1,3,0,9,8,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step61417 : Forces 14 118 12 [1,3,11,9,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step61418 : Forces 14 118 12 [1,3,0,9,8,10,11,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step61419 : Forces 14 118 12 [1,3,0,9,8,10,0,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step106203 : Forces 14 118 13 [1,3,0,9,8,10,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106204 : Forces 14 118 13 [1,3,12,9,8,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106205 : Forces 14 118 13 [1,3,0,9,8,10,12,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106206 : Forces 14 118 13 [1,3,0,9,8,10,0,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step106207 : Forces 14 118 13 [1,3,0,9,8,10,0,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step61420 : Forces 14 118 12 [1,3,0,9,8,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106205⟩, True.intro⟩, step106206⟩, True.intro⟩, step106207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61421 : Forces 14 118 12 [1,3,0,9,8,10,0,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32570 : Forces 14 118 11 [1,3,0,9,8,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61418⟩, True.intro⟩, step61419⟩, step61420⟩, step61421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61422 : Forces 14 118 12 [1,3,0,9,8,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step61423 : Forces 14 118 12 [1,3,11,9,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step106208 : Forces 14 118 13 [1,3,0,9,8,11,10,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step106209 : Forces 14 118 13 [1,3,12,9,8,11,10,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step106210 : Forces 14 118 13 [1,3,0,9,8,11,10,6,12,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step145825 : Forces 14 118 14 [1,3,0,9,8,11,10,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145826 : Forces 14 118 14 [1,3,13,9,8,11,10,6,0,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145827 : Forces 14 118 14 [1,3,0,9,8,11,10,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step166610 : Forces 14 118 15 [1,3,0,9,8,11,10,6,0,12,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166611 : Forces 14 118 15 [1,3,14,9,8,11,10,6,0,12,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166612 : Forces 14 118 15 [1,3,0,9,8,11,10,6,14,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step145828 : Forces 14 118 14 [1,3,0,9,8,11,10,6,0,12,13,5,2] [] Required := by
  refine splitGap ?_ step166610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106211 : Forces 14 118 13 [1,3,0,9,8,11,10,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step145825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145827⟩, True.intro⟩, step145828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106212 : Forces 14 118 13 [1,3,0,9,8,11,10,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61424 : Forces 14 118 12 [1,3,0,9,8,11,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step106208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106210⟩, step106211⟩, step106212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61425 : Forces 14 118 12 [1,3,0,9,8,0,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step106213 : Forces 14 118 13 [1,3,0,9,8,0,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106214 : Forces 14 118 13 [1,3,12,9,8,0,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145829 : Forces 14 118 14 [1,3,0,9,8,12,10,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145830 : Forces 14 118 14 [1,3,13,9,8,12,10,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145831 : Forces 14 118 14 [1,3,0,9,8,12,10,6,13,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step145832 : Forces 14 118 14 [1,3,0,9,8,12,10,6,0,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106215 : Forces 14 118 13 [1,3,0,9,8,12,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145831⟩, True.intro⟩, step145832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145833 : Forces 14 118 14 [1,3,0,9,8,0,10,6,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145834 : Forces 14 118 14 [1,3,13,9,8,0,10,6,12,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145835 : Forces 14 118 14 [1,3,0,9,8,13,10,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step145836 : Forces 14 118 14 [1,3,0,9,8,0,10,6,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106216 : Forces 14 118 13 [1,3,0,9,8,0,10,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step145833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145834⟩, True.intro⟩, True.intro⟩, step145835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106217 : Forces 14 118 13 [1,3,0,9,8,0,10,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step61426 : Forces 14 118 12 [1,3,0,9,8,0,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106214⟩, True.intro⟩, True.intro⟩, step106215⟩, True.intro⟩, True.intro⟩, step106216⟩, True.intro⟩, step106217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61427 : Forces 14 118 12 [1,3,0,9,8,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32571 : Forces 14 118 11 [1,3,0,9,8,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61423⟩, True.intro⟩, True.intro⟩, step61424⟩, True.intro⟩, True.intro⟩, step61425⟩, step61426⟩, step61427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61428 : Forces 14 118 12 [1,3,0,9,8,0,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step61429 : Forces 14 118 12 [1,3,11,9,8,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step106218 : Forces 14 118 13 [1,3,0,9,8,11,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106219 : Forces 14 118 13 [1,3,12,9,8,11,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106220 : Forces 14 118 13 [1,3,0,9,8,11,12,6,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step106221 : Forces 14 118 13 [1,3,0,9,8,11,0,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step106222 : Forces 14 118 13 [1,3,0,9,8,11,0,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61430 : Forces 14 118 12 [1,3,0,9,8,11,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106220⟩, True.intro⟩, True.intro⟩, step106221⟩, step106222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61431 : Forces 14 118 12 [1,3,0,9,8,0,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step106223 : Forces 14 118 13 [1,3,0,9,8,0,0,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c8314398834518828c2),(2,p 0xd9ab513447314318824418820c2),(2,p 0xd5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step106224 : Forces 14 118 13 [1,3,12,9,8,0,0,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step106225 : Forces 14 118 13 [1,3,0,9,8,12,0,6,10,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step145837 : Forces 14 118 14 [1,3,0,9,8,0,12,6,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145838 : Forces 14 118 14 [1,3,13,9,8,0,12,6,10,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step145839 : Forces 14 118 14 [1,3,0,9,8,13,12,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145840 : Forces 14 118 14 [1,3,0,9,8,0,12,6,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106226 : Forces 14 118 13 [1,3,0,9,8,0,12,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step145837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145838⟩, True.intro⟩, True.intro⟩, step145839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106227 : Forces 14 118 13 [1,3,0,9,8,0,0,6,10,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step61432 : Forces 14 118 12 [1,3,0,9,8,0,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step106223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106224⟩, True.intro⟩, True.intro⟩, step106225⟩, step106226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61433 : Forces 14 118 12 [1,3,0,9,8,0,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32572 : Forces 14 118 11 [1,3,0,9,8,0,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61429⟩, True.intro⟩, True.intro⟩, step61430⟩, step61431⟩, True.intro⟩, True.intro⟩, step61432⟩, step61433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61434 : Forces 14 118 12 [1,3,0,9,8,0,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step61435 : Forces 14 118 12 [1,3,11,9,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step106228 : Forces 14 118 13 [1,3,0,9,8,11,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106229 : Forces 14 118 13 [1,3,12,9,8,11,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step145841 : Forces 14 118 14 [1,3,0,9,8,11,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145842 : Forces 14 118 14 [1,3,13,9,8,11,12,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step145843 : Forces 14 118 14 [1,3,0,9,8,11,12,6,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step145844 : Forces 14 118 14 [1,3,0,9,8,11,12,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106230 : Forces 14 118 13 [1,3,0,9,8,11,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step145841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145843⟩, True.intro⟩, step145844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106231 : Forces 14 118 13 [1,3,0,9,8,11,0,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step106232 : Forces 14 118 13 [1,3,0,9,8,11,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61436 : Forces 14 118 12 [1,3,0,9,8,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106230⟩, True.intro⟩, step106231⟩, True.intro⟩, step106232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61437 : Forces 14 118 12 [1,3,0,9,8,0,11,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step61438 : Forces 14 118 12 [1,3,0,9,8,0,0,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step106233 : Forces 14 118 13 [1,3,0,9,8,0,0,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106234 : Forces 14 118 13 [1,3,12,9,8,0,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145845 : Forces 14 118 14 [1,3,0,9,8,12,0,6,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145846 : Forces 14 118 14 [1,3,13,9,8,12,0,6,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step166613 : Forces 14 118 15 [1,3,0,9,8,12,13,6,0,10,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166614 : Forces 14 118 15 [1,3,14,9,8,12,13,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step166615 : Forces 14 118 15 [1,3,0,9,8,12,13,6,14,10,11,5,2] [] Required := by
  refine collision 3 7 8 13 42 ?_
  decide +kernel

theorem step145847 : Forces 14 118 14 [1,3,0,9,8,12,13,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step166613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145848 : Forces 14 118 14 [1,3,0,9,8,12,0,6,13,10,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step106235 : Forces 14 118 13 [1,3,0,9,8,12,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step145845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145847⟩, True.intro⟩, step145848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106236 : Forces 14 118 13 [1,3,0,9,8,0,12,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106237 : Forces 14 118 13 [1,3,0,9,8,0,0,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61439 : Forces 14 118 12 [1,3,0,9,8,0,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step106233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106234⟩, True.intro⟩, True.intro⟩, step106235⟩, step106236⟩, True.intro⟩, step106237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32573 : Forces 14 118 11 [1,3,0,9,8,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61435⟩, True.intro⟩, True.intro⟩, step61436⟩, step61437⟩, True.intro⟩, step61438⟩, True.intro⟩, step61439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32574 : Forces 14 118 11 [1,3,0,9,8,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17490 : Forces 14 118 10 [1,3,0,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32569⟩, True.intro⟩, True.intro⟩, step32570⟩, step32571⟩, True.intro⟩, step32572⟩, step32573⟩, step32574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32575 : Forces 14 118 11 [1,3,0,0,8,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step61440 : Forces 14 118 12 [1,3,10,0,8,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step61441 : Forces 14 118 12 [1,3,10,11,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step61442 : Forces 14 118 12 [1,3,10,0,8,9,11,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step61443 : Forces 14 118 12 [1,3,10,0,8,9,0,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step106238 : Forces 14 118 13 [1,3,10,0,8,9,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step106239 : Forces 14 118 13 [1,3,10,12,8,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step176722 : Forces 14 118 16 [1,3,10,0,8,9,12,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176723 : Forces 14 118 16 [1,3,10,15,8,9,12,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step176724 : Forces 14 118 16 [1,3,10,0,8,9,12,6,15,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step182608 : Forces 14 118 17 [1,3,10,0,8,9,12,6,0,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b2d2814938949878c41852082902),(2,p 0xa94940949c68841842082102),(2,p 0x4c94a02108)] ?_
  decide +kernel

theorem step182609 : Forces 14 118 17 [1,3,10,16,8,9,12,6,0,11,15,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step182610 : Forces 14 118 17 [1,3,10,0,8,9,12,6,16,11,15,5,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step176725 : Forces 14 118 16 [1,3,10,0,8,9,12,6,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step182608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166616 : Forces 14 118 15 [1,3,10,0,8,9,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step176722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176724⟩, True.intro⟩, step176725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145849 : Forces 14 118 14 [1,3,10,0,8,9,12,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166616
  decide +kernel

theorem step106240 : Forces 14 118 13 [1,3,10,0,8,9,12,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145849
  decide +kernel

theorem step176726 : Forces 14 118 16 [1,3,10,0,8,9,0,6,12,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176727 : Forces 14 118 16 [1,3,10,15,8,9,0,6,12,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step182611 : Forces 14 118 17 [1,3,10,0,8,9,15,6,12,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182612 : Forces 14 118 17 [1,3,10,16,8,9,15,6,12,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step182613 : Forces 14 118 17 [1,3,10,0,8,9,15,6,12,11,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176728 : Forces 14 118 16 [1,3,10,0,8,9,15,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step182611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182614 : Forces 14 118 17 [1,3,10,0,8,9,0,6,12,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step182615 : Forces 14 118 17 [1,3,10,16,8,9,0,6,12,11,15,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step182616 : Forces 14 118 17 [1,3,10,0,8,9,16,6,12,11,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step176729 : Forces 14 118 16 [1,3,10,0,8,9,0,6,12,11,15,5,2] [] Required := by
  refine splitGap ?_ step182614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182615⟩, True.intro⟩, True.intro⟩, step182616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166617 : Forces 14 118 15 [1,3,10,0,8,9,0,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step176726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176727⟩, True.intro⟩, True.intro⟩, step176728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145850 : Forces 14 118 14 [1,3,10,0,8,9,0,6,12,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166617
  decide +kernel

theorem step106241 : Forces 14 118 13 [1,3,10,0,8,9,0,6,12,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145850
  decide +kernel

theorem step106242 : Forces 14 118 13 [1,3,10,0,8,9,0,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61444 : Forces 14 118 12 [1,3,10,0,8,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106239⟩, True.intro⟩, True.intro⟩, step106240⟩, True.intro⟩, step106241⟩, True.intro⟩, step106242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61445 : Forces 14 118 12 [1,3,10,0,8,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step32576 : Forces 14 118 11 [1,3,10,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61441⟩, True.intro⟩, True.intro⟩, step61442⟩, True.intro⟩, step61443⟩, step61444⟩, step61445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61446 : Forces 14 118 12 [1,3,0,10,8,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step61447 : Forces 14 118 12 [1,3,11,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step61448 : Forces 14 118 12 [1,3,0,10,8,9,11,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step61449 : Forces 14 118 12 [1,3,0,10,8,9,0,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step106243 : Forces 14 118 13 [1,3,0,10,8,9,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106244 : Forces 14 118 13 [1,3,12,10,8,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106245 : Forces 14 118 13 [1,3,0,10,8,9,12,6,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106246 : Forces 14 118 13 [1,3,0,10,8,9,0,6,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step106247 : Forces 14 118 13 [1,3,0,10,8,9,0,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61450 : Forces 14 118 12 [1,3,0,10,8,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106245⟩, True.intro⟩, step106246⟩, True.intro⟩, step106247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61451 : Forces 14 118 12 [1,3,0,10,8,9,0,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32577 : Forces 14 118 11 [1,3,0,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61448⟩, True.intro⟩, step61449⟩, step61450⟩, step61451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61452 : Forces 14 118 12 [1,3,0,0,8,9,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step61453 : Forces 14 118 12 [1,3,11,0,8,9,10,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step61454 : Forces 14 118 12 [1,3,0,11,8,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step61455 : Forces 14 118 12 [1,3,0,0,8,9,10,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step106248 : Forces 14 118 13 [1,3,0,0,8,9,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step106249 : Forces 14 118 13 [1,3,12,0,8,9,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145851 : Forces 14 118 14 [1,3,0,12,8,9,10,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145852 : Forces 14 118 14 [1,3,13,12,8,9,10,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145853 : Forces 14 118 14 [1,3,0,12,8,9,10,6,13,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step145854 : Forces 14 118 14 [1,3,0,12,8,9,10,6,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106250 : Forces 14 118 13 [1,3,0,12,8,9,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145853⟩, True.intro⟩, step145854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145855 : Forces 14 118 14 [1,3,0,0,8,9,10,6,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step145856 : Forces 14 118 14 [1,3,13,0,8,9,10,6,12,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145857 : Forces 14 118 14 [1,3,0,13,8,9,10,6,12,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145858 : Forces 14 118 14 [1,3,0,0,8,9,10,6,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106251 : Forces 14 118 13 [1,3,0,0,8,9,10,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step145855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145856⟩, step145857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106252 : Forces 14 118 13 [1,3,0,0,8,9,10,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61456 : Forces 14 118 12 [1,3,0,0,8,9,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106249⟩, step106250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106251⟩, True.intro⟩, step106252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61457 : Forces 14 118 12 [1,3,0,0,8,9,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32578 : Forces 14 118 11 [1,3,0,0,8,9,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61453⟩, step61454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61455⟩, step61456⟩, step61457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61458 : Forces 14 118 12 [1,3,0,0,8,9,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step106253 : Forces 14 118 13 [1,3,11,0,8,9,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step106254 : Forces 14 118 13 [1,3,11,12,8,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step106255 : Forces 14 118 13 [1,3,11,0,8,9,12,6,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step145859 : Forces 14 118 14 [1,3,11,0,8,9,0,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step145860 : Forces 14 118 14 [1,3,11,13,8,9,0,6,10,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step145861 : Forces 14 118 14 [1,3,11,0,8,9,13,6,10,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145862 : Forces 14 118 14 [1,3,11,0,8,9,0,6,10,12,13,5,2] [] Required := by
  refine priced 9998 [(714,p 0xa92730939468c41862083102),(1429,p 0x839c2108)] ?_
  decide +kernel

theorem step106256 : Forces 14 118 13 [1,3,11,0,8,9,0,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step145859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145860⟩, True.intro⟩, True.intro⟩, step145861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106257 : Forces 14 118 13 [1,3,11,0,8,9,0,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61459 : Forces 14 118 12 [1,3,11,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106254⟩, True.intro⟩, True.intro⟩, step106255⟩, True.intro⟩, True.intro⟩, step106256⟩, step106257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106258 : Forces 14 118 13 [1,3,0,11,8,9,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106259 : Forces 14 118 13 [1,3,12,11,8,9,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106260 : Forces 14 118 13 [1,3,0,11,8,9,12,6,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step106261 : Forces 14 118 13 [1,3,0,11,8,9,0,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step106262 : Forces 14 118 13 [1,3,0,11,8,9,0,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61460 : Forces 14 118 12 [1,3,0,11,8,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106260⟩, True.intro⟩, True.intro⟩, step106261⟩, step106262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61461 : Forces 14 118 12 [1,3,0,0,8,9,11,6,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step106263 : Forces 14 118 13 [1,3,0,0,8,9,0,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step106264 : Forces 14 118 13 [1,3,12,0,8,9,0,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106265 : Forces 14 118 13 [1,3,0,12,8,9,0,6,10,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106266 : Forces 14 118 13 [1,3,0,0,8,9,12,6,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106267 : Forces 14 118 13 [1,3,0,0,8,9,0,6,10,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61462 : Forces 14 118 12 [1,3,0,0,8,9,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step106263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106264⟩, step106265⟩, True.intro⟩, True.intro⟩, step106266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61463 : Forces 14 118 12 [1,3,0,0,8,9,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32579 : Forces 14 118 11 [1,3,0,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61459⟩, step61460⟩, True.intro⟩, True.intro⟩, step61461⟩, True.intro⟩, True.intro⟩, step61462⟩, step61463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61464 : Forces 14 118 12 [1,3,0,0,8,9,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step106268 : Forces 14 118 13 [1,3,11,0,8,9,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step106269 : Forces 14 118 13 [1,3,11,12,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step145863 : Forces 14 118 14 [1,3,11,0,8,9,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step145864 : Forces 14 118 14 [1,3,11,13,8,9,12,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step145865 : Forces 14 118 14 [1,3,11,0,8,9,12,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145866 : Forces 14 118 14 [1,3,11,0,8,9,12,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106270 : Forces 14 118 13 [1,3,11,0,8,9,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step145863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145865⟩, True.intro⟩, step145866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145867 : Forces 14 118 14 [1,3,11,0,8,9,0,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step145868 : Forces 14 118 14 [1,3,11,13,8,9,0,6,12,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step145869 : Forces 14 118 14 [1,3,11,0,8,9,13,6,12,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145870 : Forces 14 118 14 [1,3,11,0,8,9,0,6,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106271 : Forces 14 118 13 [1,3,11,0,8,9,0,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step145867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145868⟩, True.intro⟩, True.intro⟩, step145869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106272 : Forces 14 118 13 [1,3,11,0,8,9,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step61465 : Forces 14 118 12 [1,3,11,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106269⟩, True.intro⟩, True.intro⟩, step106270⟩, True.intro⟩, step106271⟩, True.intro⟩, step106272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106273 : Forces 14 118 13 [1,3,0,11,8,9,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106274 : Forces 14 118 13 [1,3,12,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step145871 : Forces 14 118 14 [1,3,0,11,8,9,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145872 : Forces 14 118 14 [1,3,13,11,8,9,12,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step145873 : Forces 14 118 14 [1,3,0,11,8,9,12,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145874 : Forces 14 118 14 [1,3,0,11,8,9,12,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106275 : Forces 14 118 13 [1,3,0,11,8,9,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step145871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145873⟩, True.intro⟩, step145874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106276 : Forces 14 118 13 [1,3,0,11,8,9,0,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step106277 : Forces 14 118 13 [1,3,0,11,8,9,0,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61466 : Forces 14 118 12 [1,3,0,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106275⟩, True.intro⟩, step106276⟩, True.intro⟩, step106277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61467 : Forces 14 118 12 [1,3,0,0,8,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step61468 : Forces 14 118 12 [1,3,0,0,8,9,0,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step106278 : Forces 14 118 13 [1,3,0,0,8,9,0,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step106279 : Forces 14 118 13 [1,3,12,0,8,9,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145875 : Forces 14 118 14 [1,3,0,12,8,9,0,6,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145876 : Forces 14 118 14 [1,3,13,12,8,9,0,6,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145877 : Forces 14 118 14 [1,3,0,12,8,9,13,6,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step145878 : Forces 14 118 14 [1,3,0,12,8,9,0,6,13,10,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step106280 : Forces 14 118 13 [1,3,0,12,8,9,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step145875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145877⟩, True.intro⟩, step145878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106281 : Forces 14 118 13 [1,3,0,0,8,9,12,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106282 : Forces 14 118 13 [1,3,0,0,8,9,0,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61469 : Forces 14 118 12 [1,3,0,0,8,9,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step106278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106279⟩, step106280⟩, True.intro⟩, True.intro⟩, step106281⟩, True.intro⟩, step106282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32580 : Forces 14 118 11 [1,3,0,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61465⟩, step61466⟩, True.intro⟩, True.intro⟩, step61467⟩, True.intro⟩, step61468⟩, True.intro⟩, step61469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32581 : Forces 14 118 11 [1,3,0,0,8,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17491 : Forces 14 118 10 [1,3,0,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32576⟩, step32577⟩, True.intro⟩, True.intro⟩, step32578⟩, True.intro⟩, step32579⟩, step32580⟩, step32581⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
