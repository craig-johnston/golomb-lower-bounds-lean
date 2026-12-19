import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32596 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step61518 : Forces 14 118 12 [1,3,10,0,8,0,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step61519 : Forces 14 118 12 [1,3,10,11,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step106393 : Forces 14 118 13 [1,3,10,0,8,11,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step106394 : Forces 14 118 13 [1,3,10,12,8,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step176730 : Forces 14 118 16 [1,3,10,0,8,11,12,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176731 : Forces 14 118 16 [1,3,10,15,8,11,12,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step182617 : Forces 14 118 17 [1,3,10,0,8,11,12,6,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182618 : Forces 14 118 17 [1,3,10,16,8,11,12,6,15,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step182619 : Forces 14 118 17 [1,3,10,0,8,11,12,6,15,9,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step176732 : Forces 14 118 16 [1,3,10,0,8,11,12,6,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step182617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176733 : Forces 14 118 16 [1,3,10,0,8,11,12,6,0,9,15,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step166618 : Forces 14 118 15 [1,3,10,0,8,11,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176732⟩, True.intro⟩, step176733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145971 : Forces 14 118 14 [1,3,10,0,8,11,12,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166618
  decide +kernel

theorem step106395 : Forces 14 118 13 [1,3,10,0,8,11,12,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145971
  decide +kernel

theorem step176734 : Forces 14 118 16 [1,3,10,0,8,11,0,6,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step182620 : Forces 14 118 17 [1,3,10,15,8,11,0,6,12,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182621 : Forces 14 118 17 [1,3,10,15,8,11,16,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 10 27 ?_
  decide +kernel

theorem step182622 : Forces 14 118 17 [1,3,10,15,8,11,0,6,12,9,16,5,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step176735 : Forces 14 118 16 [1,3,10,15,8,11,0,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step182620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176736 : Forces 14 118 16 [1,3,10,0,8,11,15,6,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step182623 : Forces 14 118 17 [1,3,10,0,8,11,0,6,12,9,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step182624 : Forces 14 118 17 [1,3,10,16,8,11,0,6,12,9,15,5,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step182625 : Forces 14 118 17 [1,3,10,0,8,11,16,6,12,9,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step176737 : Forces 14 118 16 [1,3,10,0,8,11,0,6,12,9,15,5,2] [] Required := by
  refine splitGap ?_ step182623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182624⟩, True.intro⟩, True.intro⟩, step182625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166619 : Forces 14 118 15 [1,3,10,0,8,11,0,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176735⟩, True.intro⟩, True.intro⟩, step176736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145972 : Forces 14 118 14 [1,3,10,0,8,11,0,6,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166619
  decide +kernel

theorem step106396 : Forces 14 118 13 [1,3,10,0,8,11,0,6,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145972
  decide +kernel

theorem step106397 : Forces 14 118 13 [1,3,10,0,8,11,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61520 : Forces 14 118 12 [1,3,10,0,8,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106394⟩, True.intro⟩, True.intro⟩, step106395⟩, True.intro⟩, step106396⟩, True.intro⟩, step106397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106398 : Forces 14 118 13 [1,3,10,0,8,0,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step106399 : Forces 14 118 13 [1,3,10,12,8,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step176738 : Forces 14 118 16 [1,3,10,0,8,12,11,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176739 : Forces 14 118 16 [1,3,10,15,8,12,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step182626 : Forces 14 118 17 [1,3,10,0,8,12,11,6,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182627 : Forces 14 118 17 [1,3,10,16,8,12,11,6,15,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step182628 : Forces 14 118 17 [1,3,10,0,8,12,11,6,15,9,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step176740 : Forces 14 118 16 [1,3,10,0,8,12,11,6,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step182626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176741 : Forces 14 118 16 [1,3,10,0,8,12,11,6,0,9,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166620 : Forces 14 118 15 [1,3,10,0,8,12,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176740⟩, True.intro⟩, step176741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145973 : Forces 14 118 14 [1,3,10,0,8,12,11,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166620
  decide +kernel

theorem step106400 : Forces 14 118 13 [1,3,10,0,8,12,11,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145973
  decide +kernel

theorem step176742 : Forces 14 118 16 [1,3,10,0,8,0,11,6,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176743 : Forces 14 118 16 [1,3,10,15,8,0,11,6,12,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182629 : Forces 14 118 17 [1,3,10,0,8,15,11,6,12,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182630 : Forces 14 118 17 [1,3,10,16,8,15,11,6,12,9,0,5,2] [] Required := by
  refine collision 0 5 6 10 38 ?_
  decide +kernel

theorem step182631 : Forces 14 118 17 [1,3,10,0,8,15,11,6,12,9,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step176744 : Forces 14 118 16 [1,3,10,0,8,15,11,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step182629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176745 : Forces 14 118 16 [1,3,10,0,8,0,11,6,12,9,15,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step166621 : Forces 14 118 15 [1,3,10,0,8,0,11,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176743⟩, True.intro⟩, step176744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145974 : Forces 14 118 14 [1,3,10,0,8,0,11,6,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166621
  decide +kernel

theorem step106401 : Forces 14 118 13 [1,3,10,0,8,0,11,6,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145974
  decide +kernel

theorem step106402 : Forces 14 118 13 [1,3,10,0,8,0,11,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61521 : Forces 14 118 12 [1,3,10,0,8,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106399⟩, True.intro⟩, step106400⟩, True.intro⟩, True.intro⟩, step106401⟩, True.intro⟩, step106402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106403 : Forces 14 118 13 [1,3,10,0,8,0,0,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step106404 : Forces 14 118 13 [1,3,10,12,8,0,0,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step106405 : Forces 14 118 13 [1,3,10,0,8,12,0,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step176746 : Forces 14 118 16 [1,3,10,0,8,0,12,6,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176747 : Forces 14 118 16 [1,3,10,15,8,0,12,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182632 : Forces 14 118 17 [1,3,10,0,8,15,12,6,11,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182633 : Forces 14 118 17 [1,3,10,16,8,15,12,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step182634 : Forces 14 118 17 [1,3,10,0,8,15,12,6,11,9,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step176748 : Forces 14 118 16 [1,3,10,0,8,15,12,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step182632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176749 : Forces 14 118 16 [1,3,10,0,8,0,12,6,11,9,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166622 : Forces 14 118 15 [1,3,10,0,8,0,12,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step176746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176747⟩, True.intro⟩, step176748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145975 : Forces 14 118 14 [1,3,10,0,8,0,12,6,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166622
  decide +kernel

theorem step106406 : Forces 14 118 13 [1,3,10,0,8,0,12,6,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145975
  decide +kernel

theorem step106407 : Forces 14 118 13 [1,3,10,0,8,0,0,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61522 : Forces 14 118 12 [1,3,10,0,8,0,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106404⟩, True.intro⟩, step106405⟩, step106406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61523 : Forces 14 118 12 [1,3,10,0,8,0,0,6,0,9,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step32597 : Forces 14 118 11 [1,3,10,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61519⟩, True.intro⟩, step61520⟩, step61521⟩, True.intro⟩, step61522⟩, True.intro⟩, step61523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61524 : Forces 14 118 12 [1,3,0,10,8,0,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step61525 : Forces 14 118 12 [1,3,11,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(36,p 0x366ad46cd4a0daa518a20c40e61863083182),(572,p 0xd9ab51b2d282a99062873103186),(15,p 0x6cd5a8d9494154483143188),(483,p 0x6cd5a8a9494134473143188),(16,p 0x366ad454a4a09a2398a),(102,p 0x366ad45494a089e398a),(44,p 0x94a489a318a),(23,p 0x94a479a318a),(22,p 0x25291a318a)] ?_
  decide +kernel

theorem step106408 : Forces 14 118 13 [1,3,0,10,8,11,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106409 : Forces 14 118 13 [1,3,12,10,8,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106410 : Forces 14 118 13 [1,3,0,10,8,11,12,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106411 : Forces 14 118 13 [1,3,0,10,8,11,0,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step106412 : Forces 14 118 13 [1,3,0,10,8,11,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61526 : Forces 14 118 12 [1,3,0,10,8,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106410⟩, True.intro⟩, step106411⟩, True.intro⟩, step106412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106413 : Forces 14 118 13 [1,3,0,10,8,0,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106414 : Forces 14 118 13 [1,3,12,10,8,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step145976 : Forces 14 118 14 [1,3,0,10,8,12,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145977 : Forces 14 118 14 [1,3,13,10,8,12,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145978 : Forces 14 118 14 [1,3,0,10,8,12,11,6,13,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step145979 : Forces 14 118 14 [1,3,0,10,8,12,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106415 : Forces 14 118 13 [1,3,0,10,8,12,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145978⟩, True.intro⟩, step145979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106416 : Forces 14 118 13 [1,3,0,10,8,0,11,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step106417 : Forces 14 118 13 [1,3,0,10,8,0,11,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61527 : Forces 14 118 12 [1,3,0,10,8,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106414⟩, True.intro⟩, True.intro⟩, step106415⟩, True.intro⟩, True.intro⟩, step106416⟩, True.intro⟩, step106417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106418 : Forces 14 118 13 [1,3,0,10,8,0,0,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c8314398834518828c2),(2,p 0xd9ab513447314318824418820c2),(2,p 0xd5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step106419 : Forces 14 118 13 [1,3,12,10,8,0,0,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step106420 : Forces 14 118 13 [1,3,0,10,8,12,0,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106421 : Forces 14 118 13 [1,3,0,10,8,0,12,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106422 : Forces 14 118 13 [1,3,0,10,8,0,0,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61528 : Forces 14 118 12 [1,3,0,10,8,0,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106419⟩, True.intro⟩, True.intro⟩, step106420⟩, step106421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61529 : Forces 14 118 12 [1,3,0,10,8,0,0,6,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32598 : Forces 14 118 11 [1,3,0,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61525⟩, True.intro⟩, True.intro⟩, step61526⟩, step61527⟩, True.intro⟩, step61528⟩, True.intro⟩, step61529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61530 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step106423 : Forces 14 118 13 [1,3,11,0,8,10,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step106424 : Forces 14 118 13 [1,3,11,12,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106425 : Forces 14 118 13 [1,3,11,0,8,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106426 : Forces 14 118 13 [1,3,11,0,8,10,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step145980 : Forces 14 118 14 [1,3,11,0,8,10,0,6,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step145981 : Forces 14 118 14 [1,3,11,13,8,10,0,6,0,9,12,5,2] [] Required := by
  refine collision 0 4 9 13 28 ?_
  decide +kernel

theorem step145982 : Forces 14 118 14 [1,3,11,0,8,10,13,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step145983 : Forces 14 118 14 [1,3,11,0,8,10,0,6,13,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step106427 : Forces 14 118 13 [1,3,11,0,8,10,0,6,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step145980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145981⟩, True.intro⟩, True.intro⟩, step145982⟩, True.intro⟩, step145983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61531 : Forces 14 118 12 [1,3,11,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106424⟩, True.intro⟩, True.intro⟩, step106425⟩, True.intro⟩, step106426⟩, True.intro⟩, step106427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106428 : Forces 14 118 13 [1,3,0,11,8,10,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106429 : Forces 14 118 13 [1,3,12,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106430 : Forces 14 118 13 [1,3,0,11,8,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106431 : Forces 14 118 13 [1,3,0,11,8,10,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step106432 : Forces 14 118 13 [1,3,0,11,8,10,0,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61532 : Forces 14 118 12 [1,3,0,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106430⟩, True.intro⟩, step106431⟩, True.intro⟩, step106432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106433 : Forces 14 118 13 [1,3,0,0,8,10,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step145984 : Forces 14 118 14 [1,3,12,0,8,10,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step145985 : Forces 14 118 14 [1,3,12,13,8,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step166623 : Forces 14 118 15 [1,3,12,0,8,10,11,6,13,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166624 : Forces 14 118 15 [1,3,12,14,8,10,11,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step166625 : Forces 14 118 15 [1,3,12,0,8,10,11,6,13,9,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step145986 : Forces 14 118 14 [1,3,12,0,8,10,11,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step166623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145987 : Forces 14 118 14 [1,3,12,0,8,10,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step106434 : Forces 14 118 13 [1,3,12,0,8,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145986⟩, True.intro⟩, step145987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145988 : Forces 14 118 14 [1,3,0,12,8,10,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145989 : Forces 14 118 14 [1,3,13,12,8,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145990 : Forces 14 118 14 [1,3,0,12,8,10,11,6,13,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step145991 : Forces 14 118 14 [1,3,0,12,8,10,11,6,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106435 : Forces 14 118 13 [1,3,0,12,8,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145990⟩, True.intro⟩, step145991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106436 : Forces 14 118 13 [1,3,0,0,8,10,11,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106437 : Forces 14 118 13 [1,3,0,0,8,10,11,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61533 : Forces 14 118 12 [1,3,0,0,8,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106434⟩, step106435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106436⟩, True.intro⟩, step106437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106438 : Forces 14 118 13 [1,3,0,0,8,10,0,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step145992 : Forces 14 118 14 [1,3,12,0,8,10,0,6,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step145993 : Forces 14 118 14 [1,3,12,13,8,10,0,6,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step166626 : Forces 14 118 15 [1,3,12,0,8,10,13,6,11,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166627 : Forces 14 118 15 [1,3,12,14,8,10,13,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step166628 : Forces 14 118 15 [1,3,12,0,8,10,13,6,11,9,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step145994 : Forces 14 118 14 [1,3,12,0,8,10,13,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step166626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145995 : Forces 14 118 14 [1,3,12,0,8,10,0,6,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step106439 : Forces 14 118 13 [1,3,12,0,8,10,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step145992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145993⟩, True.intro⟩, True.intro⟩, step145994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106440 : Forces 14 118 13 [1,3,0,12,8,10,0,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step106441 : Forces 14 118 13 [1,3,0,0,8,10,12,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106442 : Forces 14 118 13 [1,3,0,0,8,10,0,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61534 : Forces 14 118 12 [1,3,0,0,8,10,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106439⟩, step106440⟩, True.intro⟩, True.intro⟩, step106441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61535 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32599 : Forces 14 118 11 [1,3,0,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61531⟩, step61532⟩, True.intro⟩, True.intro⟩, step61533⟩, True.intro⟩, step61534⟩, True.intro⟩, step61535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61536 : Forces 14 118 12 [1,3,0,0,8,0,10,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step106443 : Forces 14 118 13 [1,3,11,0,8,0,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step106444 : Forces 14 118 13 [1,3,11,12,8,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step145996 : Forces 14 118 14 [1,3,11,0,8,12,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step145997 : Forces 14 118 14 [1,3,11,13,8,12,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step145998 : Forces 14 118 14 [1,3,11,0,8,12,10,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step145999 : Forces 14 118 14 [1,3,11,0,8,12,10,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106445 : Forces 14 118 13 [1,3,11,0,8,12,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step145996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145998⟩, True.intro⟩, step145999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146000 : Forces 14 118 14 [1,3,11,0,8,0,10,6,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step146001 : Forces 14 118 14 [1,3,11,13,8,0,10,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146002 : Forces 14 118 14 [1,3,11,0,8,13,10,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146003 : Forces 14 118 14 [1,3,11,0,8,0,10,6,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106446 : Forces 14 118 13 [1,3,11,0,8,0,10,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step146000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146001⟩, True.intro⟩, step146002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106447 : Forces 14 118 13 [1,3,11,0,8,0,10,6,0,9,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step61537 : Forces 14 118 12 [1,3,11,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106444⟩, True.intro⟩, step106445⟩, True.intro⟩, True.intro⟩, step106446⟩, True.intro⟩, step106447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106448 : Forces 14 118 13 [1,3,0,11,8,0,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106449 : Forces 14 118 13 [1,3,12,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146004 : Forces 14 118 14 [1,3,0,11,8,12,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146005 : Forces 14 118 14 [1,3,13,11,8,12,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146006 : Forces 14 118 14 [1,3,0,11,8,12,10,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step146007 : Forces 14 118 14 [1,3,0,11,8,12,10,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106450 : Forces 14 118 13 [1,3,0,11,8,12,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146006⟩, True.intro⟩, step146007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146008 : Forces 14 118 14 [1,3,0,11,8,0,10,6,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146009 : Forces 14 118 14 [1,3,13,11,8,0,10,6,12,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step146010 : Forces 14 118 14 [1,3,0,11,8,13,10,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146011 : Forces 14 118 14 [1,3,0,11,8,0,10,6,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106451 : Forces 14 118 13 [1,3,0,11,8,0,10,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step146008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146009⟩, True.intro⟩, True.intro⟩, step146010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106452 : Forces 14 118 13 [1,3,0,11,8,0,10,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61538 : Forces 14 118 12 [1,3,0,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106449⟩, True.intro⟩, True.intro⟩, step106450⟩, True.intro⟩, True.intro⟩, step106451⟩, True.intro⟩, step106452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106453 : Forces 14 118 13 [1,3,0,0,8,11,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step106454 : Forces 14 118 13 [1,3,12,0,8,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146012 : Forces 14 118 14 [1,3,0,12,8,11,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146013 : Forces 14 118 14 [1,3,13,12,8,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146014 : Forces 14 118 14 [1,3,0,12,8,11,10,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146015 : Forces 14 118 14 [1,3,0,12,8,11,10,6,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106455 : Forces 14 118 13 [1,3,0,12,8,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146014⟩, True.intro⟩, step146015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106456 : Forces 14 118 13 [1,3,0,0,8,11,10,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step106457 : Forces 14 118 13 [1,3,0,0,8,11,10,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61539 : Forces 14 118 12 [1,3,0,0,8,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106454⟩, step106455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106456⟩, True.intro⟩, step106457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106458 : Forces 14 118 13 [1,3,0,0,8,0,10,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step106459 : Forces 14 118 13 [1,3,12,0,8,0,10,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step106460 : Forces 14 118 13 [1,3,0,12,8,0,10,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step106461 : Forces 14 118 13 [1,3,0,0,8,12,10,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106462 : Forces 14 118 13 [1,3,0,0,8,0,10,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61540 : Forces 14 118 12 [1,3,0,0,8,0,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106459⟩, step106460⟩, True.intro⟩, step106461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61541 : Forces 14 118 12 [1,3,0,0,8,0,10,6,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32600 : Forces 14 118 11 [1,3,0,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61537⟩, step61538⟩, True.intro⟩, step61539⟩, True.intro⟩, True.intro⟩, step61540⟩, True.intro⟩, step61541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61542 : Forces 14 118 12 [1,3,0,0,8,0,0,6,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step106463 : Forces 14 118 13 [1,3,11,0,8,0,0,6,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step106464 : Forces 14 118 13 [1,3,11,12,8,0,0,6,10,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab5134473143188)] ?_
  decide +kernel

theorem step146016 : Forces 14 118 14 [1,3,11,0,8,12,0,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step146017 : Forces 14 118 14 [1,3,11,13,8,12,0,6,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step146018 : Forces 14 118 14 [1,3,11,0,8,12,13,6,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step146019 : Forces 14 118 14 [1,3,11,0,8,12,0,6,10,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106465 : Forces 14 118 13 [1,3,11,0,8,12,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146017⟩, True.intro⟩, True.intro⟩, step146018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146020 : Forces 14 118 14 [1,3,11,0,8,0,12,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step146021 : Forces 14 118 14 [1,3,11,13,8,0,12,6,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step146022 : Forces 14 118 14 [1,3,11,0,8,13,12,6,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step146023 : Forces 14 118 14 [1,3,11,0,8,0,12,6,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step106466 : Forces 14 118 13 [1,3,11,0,8,0,12,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146021⟩, True.intro⟩, step146022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106467 : Forces 14 118 13 [1,3,11,0,8,0,0,6,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61543 : Forces 14 118 12 [1,3,11,0,8,0,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step106463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106464⟩, True.intro⟩, step106465⟩, step106466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61544 : Forces 14 118 12 [1,3,0,11,8,0,0,6,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step61545 : Forces 14 118 12 [1,3,0,0,8,11,0,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step106468 : Forces 14 118 13 [1,3,0,0,8,0,11,6,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step106469 : Forces 14 118 13 [1,3,12,0,8,0,11,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step146024 : Forces 14 118 14 [1,3,0,12,8,0,11,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146025 : Forces 14 118 14 [1,3,13,12,8,0,11,6,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step146026 : Forces 14 118 14 [1,3,0,12,8,13,11,6,10,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146027 : Forces 14 118 14 [1,3,0,12,8,0,11,6,10,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106470 : Forces 14 118 13 [1,3,0,12,8,0,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146025⟩, True.intro⟩, True.intro⟩, step146026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146028 : Forces 14 118 14 [1,3,0,0,8,12,11,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step146029 : Forces 14 118 14 [1,3,13,0,8,12,11,6,10,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146030 : Forces 14 118 14 [1,3,0,13,8,12,11,6,10,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146031 : Forces 14 118 14 [1,3,0,0,8,12,11,6,10,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106471 : Forces 14 118 13 [1,3,0,0,8,12,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146029⟩, step146030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106472 : Forces 14 118 13 [1,3,0,0,8,0,11,6,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61546 : Forces 14 118 12 [1,3,0,0,8,0,11,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step106468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106469⟩, step106470⟩, True.intro⟩, step106471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61547 : Forces 14 118 12 [1,3,0,0,8,0,0,6,10,9,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32601 : Forces 14 118 11 [1,3,0,0,8,0,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step61542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61543⟩, step61544⟩, True.intro⟩, step61545⟩, step61546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61548 : Forces 14 118 12 [1,3,0,0,8,0,0,6,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step61549 : Forces 14 118 12 [1,3,11,0,8,0,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step61550 : Forces 14 118 12 [1,3,0,11,8,0,0,6,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step61551 : Forces 14 118 12 [1,3,0,0,8,11,0,6,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step61552 : Forces 14 118 12 [1,3,0,0,8,0,11,6,0,9,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61553 : Forces 14 118 12 [1,3,0,0,8,0,0,6,11,9,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step32602 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step61548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61549⟩, step61550⟩, True.intro⟩, step61551⟩, step61552⟩, True.intro⟩, step61553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17494 : Forces 14 118 10 [1,3,0,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32597⟩, step32598⟩, True.intro⟩, step32599⟩, step32600⟩, True.intro⟩, step32601⟩, True.intro⟩, step32602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32603 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step32604 : Forces 14 118 11 [1,3,10,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step61554 : Forces 14 118 12 [1,3,0,10,8,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step61555 : Forces 14 118 12 [1,3,11,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step106473 : Forces 14 118 13 [1,3,0,10,8,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106474 : Forces 14 118 13 [1,3,12,10,8,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step106475 : Forces 14 118 13 [1,3,0,10,8,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106476 : Forces 14 118 13 [1,3,0,10,8,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step146032 : Forces 14 118 14 [1,3,0,10,8,11,0,6,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146033 : Forces 14 118 14 [1,3,13,10,8,11,0,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146034 : Forces 14 118 14 [1,3,0,10,8,11,13,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step146035 : Forces 14 118 14 [1,3,0,10,8,11,0,6,13,12,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step106477 : Forces 14 118 13 [1,3,0,10,8,11,0,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step146032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146034⟩, True.intro⟩, step146035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61556 : Forces 14 118 12 [1,3,0,10,8,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106475⟩, True.intro⟩, step106476⟩, step106477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106478 : Forces 14 118 13 [1,3,0,10,8,0,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106479 : Forces 14 118 13 [1,3,12,10,8,0,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146036 : Forces 14 118 14 [1,3,0,10,8,12,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146037 : Forces 14 118 14 [1,3,13,10,8,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146038 : Forces 14 118 14 [1,3,0,10,8,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step146039 : Forces 14 118 14 [1,3,0,10,8,12,11,6,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step106480 : Forces 14 118 13 [1,3,0,10,8,12,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step146036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146038⟩, step146039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106481 : Forces 14 118 13 [1,3,0,10,8,0,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step146040 : Forces 14 118 14 [1,3,0,10,8,0,11,6,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146041 : Forces 14 118 14 [1,3,13,10,8,0,11,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146042 : Forces 14 118 14 [1,3,0,10,8,13,11,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step146043 : Forces 14 118 14 [1,3,0,10,8,0,11,6,13,12,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step106482 : Forces 14 118 13 [1,3,0,10,8,0,11,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step146040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146041⟩, True.intro⟩, True.intro⟩, step146042⟩, True.intro⟩, True.intro⟩, step146043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61557 : Forces 14 118 12 [1,3,0,10,8,0,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106479⟩, True.intro⟩, True.intro⟩, step106480⟩, True.intro⟩, True.intro⟩, step106481⟩, step106482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106483 : Forces 14 118 13 [1,3,0,10,8,0,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step106484 : Forces 14 118 13 [1,3,12,10,8,0,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146044 : Forces 14 118 14 [1,3,0,10,8,12,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146045 : Forces 14 118 14 [1,3,13,10,8,12,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146046 : Forces 14 118 14 [1,3,0,10,8,12,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step146047 : Forces 14 118 14 [1,3,0,10,8,12,0,6,11,13,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step106485 : Forces 14 118 13 [1,3,0,10,8,12,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step146044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146046⟩, True.intro⟩, True.intro⟩, step146047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106486 : Forces 14 118 13 [1,3,0,10,8,0,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106487 : Forces 14 118 13 [1,3,0,10,8,0,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step61558 : Forces 14 118 12 [1,3,0,10,8,0,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step106483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106484⟩, True.intro⟩, True.intro⟩, step106485⟩, step106486⟩, True.intro⟩, True.intro⟩, step106487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106488 : Forces 14 118 13 [1,3,0,10,8,0,0,6,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106489 : Forces 14 118 13 [1,3,12,10,8,0,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step106490 : Forces 14 118 13 [1,3,0,10,8,12,0,6,0,11,9,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step106491 : Forces 14 118 13 [1,3,0,10,8,0,12,6,0,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step106492 : Forces 14 118 13 [1,3,0,10,8,0,0,6,12,11,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step61559 : Forces 14 118 12 [1,3,0,10,8,0,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step106488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106489⟩, True.intro⟩, True.intro⟩, step106490⟩, step106491⟩, True.intro⟩, step106492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32605 : Forces 14 118 11 [1,3,0,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step61554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61555⟩, True.intro⟩, True.intro⟩, step61556⟩, step61557⟩, True.intro⟩, step61558⟩, step61559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61560 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step61561 : Forces 14 118 12 [1,3,11,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step106493 : Forces 14 118 13 [1,3,0,11,8,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106494 : Forces 14 118 13 [1,3,12,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step106495 : Forces 14 118 13 [1,3,0,11,8,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106496 : Forces 14 118 13 [1,3,0,11,8,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step146048 : Forces 14 118 14 [1,3,0,11,8,10,0,6,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146049 : Forces 14 118 14 [1,3,13,11,8,10,0,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146050 : Forces 14 118 14 [1,3,0,11,8,10,13,6,0,12,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step146051 : Forces 14 118 14 [1,3,0,11,8,10,0,6,13,12,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step106497 : Forces 14 118 13 [1,3,0,11,8,10,0,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step146048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146050⟩, True.intro⟩, step146051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61562 : Forces 14 118 12 [1,3,0,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106495⟩, True.intro⟩, step106496⟩, step106497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106498 : Forces 14 118 13 [1,3,0,0,8,10,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step106499 : Forces 14 118 13 [1,3,12,0,8,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146052 : Forces 14 118 14 [1,3,0,12,8,10,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146053 : Forces 14 118 14 [1,3,13,12,8,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146054 : Forces 14 118 14 [1,3,0,12,8,10,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step146055 : Forces 14 118 14 [1,3,0,12,8,10,11,6,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step106500 : Forces 14 118 13 [1,3,0,12,8,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step146052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146054⟩, step146055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106501 : Forces 14 118 13 [1,3,0,0,8,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step106502 : Forces 14 118 13 [1,3,0,0,8,10,11,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step61563 : Forces 14 118 12 [1,3,0,0,8,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step106498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106499⟩, step106500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106501⟩, step106502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106503 : Forces 14 118 13 [1,3,0,0,8,10,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step106504 : Forces 14 118 13 [1,3,12,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146056 : Forces 14 118 14 [1,3,0,12,8,10,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146057 : Forces 14 118 14 [1,3,13,12,8,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146058 : Forces 14 118 14 [1,3,0,12,8,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step146059 : Forces 14 118 14 [1,3,0,12,8,10,0,6,11,13,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step106505 : Forces 14 118 13 [1,3,0,12,8,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step146056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146058⟩, True.intro⟩, True.intro⟩, step146059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106506 : Forces 14 118 13 [1,3,0,0,8,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106507 : Forces 14 118 13 [1,3,0,0,8,10,0,6,11,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x1524e610728f34518828c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step61564 : Forces 14 118 12 [1,3,0,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step106503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106504⟩, step106505⟩, True.intro⟩, True.intro⟩, step106506⟩, True.intro⟩, True.intro⟩, step106507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106508 : Forces 14 118 13 [1,3,0,0,8,10,0,6,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step106509 : Forces 14 118 13 [1,3,12,0,8,10,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step106510 : Forces 14 118 13 [1,3,0,12,8,10,0,6,0,11,9,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step106511 : Forces 14 118 13 [1,3,0,0,8,10,12,6,0,11,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106512 : Forces 14 118 13 [1,3,0,0,8,10,0,6,12,11,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step61565 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step106508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106509⟩, step106510⟩, True.intro⟩, True.intro⟩, step106511⟩, True.intro⟩, step106512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32606 : Forces 14 118 11 [1,3,0,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step61560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61561⟩, step61562⟩, True.intro⟩, True.intro⟩, step61563⟩, True.intro⟩, step61564⟩, step61565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32607 : Forces 14 118 11 [1,3,0,0,8,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step32608 : Forces 14 118 11 [1,3,0,0,8,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step61566 : Forces 14 118 12 [1,3,0,0,8,0,0,6,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step61567 : Forces 14 118 12 [1,3,11,0,8,0,0,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step61568 : Forces 14 118 12 [1,3,0,11,8,0,0,6,0,10,9,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step61569 : Forces 14 118 12 [1,3,0,0,8,11,0,6,0,10,9,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step106513 : Forces 14 118 13 [1,3,0,0,8,0,11,6,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step106514 : Forces 14 118 13 [1,3,12,0,8,0,11,6,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step146060 : Forces 14 118 14 [1,3,0,12,8,0,11,6,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146061 : Forces 14 118 14 [1,3,13,12,8,0,11,6,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step146062 : Forces 14 118 14 [1,3,0,12,8,13,11,6,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step146063 : Forces 14 118 14 [1,3,0,12,8,0,11,6,13,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step106515 : Forces 14 118 13 [1,3,0,12,8,0,11,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step146060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146061⟩, True.intro⟩, True.intro⟩, step146062⟩, True.intro⟩, True.intro⟩, step146063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106516 : Forces 14 118 13 [1,3,0,0,8,12,11,6,0,10,9,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step106517 : Forces 14 118 13 [1,3,0,0,8,0,11,6,12,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step61570 : Forces 14 118 12 [1,3,0,0,8,0,11,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step106513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106514⟩, step106515⟩, True.intro⟩, step106516⟩, True.intro⟩, True.intro⟩, step106517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61571 : Forces 14 118 12 [1,3,0,0,8,0,0,6,11,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step32609 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step61566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61567⟩, step61568⟩, True.intro⟩, step61569⟩, step61570⟩, True.intro⟩, step61571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17495 : Forces 14 118 10 [1,3,0,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32604⟩, step32605⟩, True.intro⟩, step32606⟩, step32607⟩, True.intro⟩, step32608⟩, step32609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17496 : Forces 14 118 10 [1,3,0,0,0,8,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
