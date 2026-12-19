import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29644 : Forces 14 118 11 [1,3,9,0,0,0,0,5,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step29645 : Forces 14 118 11 [1,3,9,10,0,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(405,p 0x6cd5a8b96941544f18a40a51852882942),(541,p 0x6cd5a8a94941544f18a40a51852882942),(135,p 0xd9ab51529282689e3148),(405,p 0xd9ab51529282689a2948),(271,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step54772 : Forces 14 118 12 [1,3,9,0,10,0,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step54773 : Forces 14 118 12 [1,3,9,11,10,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step163335 : Forces 14 118 15 [1,3,9,0,10,11,0,5,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step163336 : Forces 14 118 15 [1,3,9,14,10,11,0,5,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step174755 : Forces 14 118 16 [1,3,9,0,10,11,14,5,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174756 : Forces 14 118 16 [1,3,9,15,10,11,14,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step181388 : Forces 14 118 17 [1,3,9,0,10,11,14,5,15,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181389 : Forces 14 118 17 [1,3,9,16,10,11,14,5,15,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step181390 : Forces 14 118 17 [1,3,9,0,10,11,14,5,15,7,16,6,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step174757 : Forces 14 118 16 [1,3,9,0,10,11,14,5,15,7,0,6,2] [] Required := by
  refine splitGap ?_ step181388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174758 : Forces 14 118 16 [1,3,9,0,10,11,14,5,0,7,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step163337 : Forces 14 118 15 [1,3,9,0,10,11,14,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174757⟩, True.intro⟩, step174758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163338 : Forces 14 118 15 [1,3,9,0,10,11,0,5,14,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step163339 : Forces 14 118 15 [1,3,9,0,10,11,0,5,0,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137180 : Forces 14 118 14 [1,3,9,0,10,11,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163336⟩, True.intro⟩, True.intro⟩, step163337⟩, True.intro⟩, step163338⟩, True.intro⟩, step163339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94667 : Forces 14 118 13 [1,3,9,0,10,11,0,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step137180
  decide +kernel

theorem step54774 : Forces 14 118 12 [1,3,9,0,10,11,0,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step94667
  decide +kernel

theorem step54775 : Forces 14 118 12 [1,3,9,0,10,0,11,5,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step54776 : Forces 14 118 12 [1,3,9,0,10,0,0,5,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad63c63182108)] ?_
  decide +kernel

theorem step54777 : Forces 14 118 12 [1,3,9,0,10,0,0,5,0,7,11,6,2] [] Required := by
  refine priced 8 [(1,p 0xa94941144731458841842082102),(1,p 0x2a525044f18c5162106)] ?_
  decide +kernel

theorem step29646 : Forces 14 118 11 [1,3,9,0,10,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54773⟩, True.intro⟩, step54774⟩, step54775⟩, True.intro⟩, step54776⟩, True.intro⟩, step54777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54778 : Forces 14 118 12 [1,3,9,0,0,10,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step54779 : Forces 14 118 12 [1,3,9,11,0,10,0,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step163340 : Forces 14 118 15 [1,3,9,0,11,10,0,5,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step163341 : Forces 14 118 15 [1,3,9,14,11,10,0,5,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step174759 : Forces 14 118 16 [1,3,9,0,11,10,14,5,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174760 : Forces 14 118 16 [1,3,9,15,11,10,14,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step181391 : Forces 14 118 17 [1,3,9,0,11,10,14,5,15,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181392 : Forces 14 118 17 [1,3,9,16,11,10,14,5,15,7,0,6,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step181393 : Forces 14 118 17 [1,3,9,0,11,10,14,5,15,7,16,6,2] [] Required := by
  refine collision 5 7 10 13 24 ?_
  decide +kernel

theorem step174761 : Forces 14 118 16 [1,3,9,0,11,10,14,5,15,7,0,6,2] [] Required := by
  refine splitGap ?_ step181391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174762 : Forces 14 118 16 [1,3,9,0,11,10,14,5,0,7,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step163342 : Forces 14 118 15 [1,3,9,0,11,10,14,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174761⟩, True.intro⟩, step174762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163343 : Forces 14 118 15 [1,3,9,0,11,10,0,5,14,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step163344 : Forces 14 118 15 [1,3,9,0,11,10,0,5,0,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137181 : Forces 14 118 14 [1,3,9,0,11,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163341⟩, True.intro⟩, True.intro⟩, step163342⟩, True.intro⟩, step163343⟩, True.intro⟩, step163344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94668 : Forces 14 118 13 [1,3,9,0,11,10,0,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step137181
  decide +kernel

theorem step54780 : Forces 14 118 12 [1,3,9,0,11,10,0,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step94668
  decide +kernel

theorem step54781 : Forces 14 118 12 [1,3,9,0,0,10,11,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58841842082102),(1666,p 0x2529162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step54782 : Forces 14 118 12 [1,3,9,0,0,10,0,5,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step54783 : Forces 14 118 12 [1,3,9,0,0,10,0,5,0,7,11,6,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step29647 : Forces 14 118 11 [1,3,9,0,0,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54779⟩, step54780⟩, True.intro⟩, step54781⟩, True.intro⟩, step54782⟩, True.intro⟩, step54783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29648 : Forces 14 118 11 [1,3,9,0,0,0,10,5,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a46962108)] ?_
  decide +kernel

theorem step29649 : Forces 14 118 11 [1,3,9,0,0,0,0,5,10,7,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a86ad22d682aaa268a41852082902),(834,p 0x2d6b226962108),(833,p 0xb5ac6962108),(833,p 0x6962108)] ?_
  decide +kernel

theorem step29650 : Forces 14 118 11 [1,3,9,0,0,0,0,5,0,7,10,6,2] [] Required := by
  refine priced 10000 [(690,p 0x1729282689e68841842082102),(344,p 0x1529282689e68841842082102),(690,p 0x1529282679a58841842082102),(345,p 0x1325282279a2108)] ?_
  decide +kernel

theorem step15935 : Forces 14 118 10 [1,3,9,0,0,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step29644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29645⟩, step29646⟩, step29647⟩, step29648⟩, True.intro⟩, step29649⟩, True.intro⟩, step29650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29651 : Forces 14 118 11 [1,3,0,9,0,0,0,5,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step29652 : Forces 14 118 11 [1,3,10,9,0,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(405,p 0x6cd5a8b96941544f18a40a51852882942),(541,p 0x6cd5a8a94941544f18a40a51852882942),(135,p 0xd9ab51529282689e3148),(405,p 0xd9ab51529282689a2948),(271,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step54784 : Forces 14 118 12 [1,3,0,9,10,0,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54785 : Forces 14 118 12 [1,3,11,9,10,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step94669 : Forces 14 118 13 [1,3,0,9,10,11,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94670 : Forces 14 118 13 [1,3,12,9,10,11,0,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step137182 : Forces 14 118 14 [1,3,0,9,10,11,12,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137183 : Forces 14 118 14 [1,3,13,9,10,11,12,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step137184 : Forces 14 118 14 [1,3,0,9,10,11,12,5,13,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step137185 : Forces 14 118 14 [1,3,0,9,10,11,12,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94671 : Forces 14 118 13 [1,3,0,9,10,11,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137184⟩, True.intro⟩, step137185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94672 : Forces 14 118 13 [1,3,0,9,10,11,0,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step94673 : Forces 14 118 13 [1,3,0,9,10,11,0,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54786 : Forces 14 118 12 [1,3,0,9,10,11,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94671⟩, True.intro⟩, step94672⟩, True.intro⟩, step94673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94674 : Forces 14 118 13 [1,3,0,9,10,0,11,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94675 : Forces 14 118 13 [1,3,12,9,10,0,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step137186 : Forces 14 118 14 [1,3,0,9,10,12,11,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137187 : Forces 14 118 14 [1,3,13,9,10,12,11,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step137188 : Forces 14 118 14 [1,3,0,9,10,12,11,5,13,7,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad02c518828c2),(278,p 0x366ad42c518828c2)] ?_
  decide +kernel

theorem step137189 : Forces 14 118 14 [1,3,0,9,10,12,11,5,0,7,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94676 : Forces 14 118 13 [1,3,0,9,10,12,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137188⟩, True.intro⟩, step137189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94677 : Forces 14 118 13 [1,3,0,9,10,0,11,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step94678 : Forces 14 118 13 [1,3,0,9,10,0,11,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step54787 : Forces 14 118 12 [1,3,0,9,10,0,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94675⟩, True.intro⟩, True.intro⟩, step94676⟩, True.intro⟩, True.intro⟩, step94677⟩, True.intro⟩, step94678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54788 : Forces 14 118 12 [1,3,0,9,10,0,0,5,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54789 : Forces 14 118 12 [1,3,0,9,10,0,0,5,0,7,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step29653 : Forces 14 118 11 [1,3,0,9,10,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54785⟩, True.intro⟩, True.intro⟩, step54786⟩, step54787⟩, True.intro⟩, step54788⟩, True.intro⟩, step54789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54790 : Forces 14 118 12 [1,3,0,9,0,10,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54791 : Forces 14 118 12 [1,3,11,9,0,10,0,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step94679 : Forces 14 118 13 [1,3,0,9,11,10,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94680 : Forces 14 118 13 [1,3,12,9,11,10,0,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step137190 : Forces 14 118 14 [1,3,0,9,11,10,12,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137191 : Forces 14 118 14 [1,3,13,9,11,10,12,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step137192 : Forces 14 118 14 [1,3,0,9,11,10,12,5,13,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step137193 : Forces 14 118 14 [1,3,0,9,11,10,12,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94681 : Forces 14 118 13 [1,3,0,9,11,10,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137192⟩, True.intro⟩, step137193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94682 : Forces 14 118 13 [1,3,0,9,11,10,0,5,12,7,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step94683 : Forces 14 118 13 [1,3,0,9,11,10,0,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step54792 : Forces 14 118 12 [1,3,0,9,11,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94681⟩, True.intro⟩, step94682⟩, True.intro⟩, step94683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94684 : Forces 14 118 13 [1,3,0,9,0,10,11,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94685 : Forces 14 118 13 [1,3,12,9,0,10,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step94686 : Forces 14 118 13 [1,3,0,9,12,10,11,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94687 : Forces 14 118 13 [1,3,0,9,0,10,11,5,12,7,0,6,2] [] Required := by
  refine priced 102 [(5,p 0xd9ab50d5a46ad02d6726414834618830c2),(3,p 0x366ad42d691e314824418820c2),(4,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step94688 : Forces 14 118 13 [1,3,0,9,0,10,11,5,0,7,12,6,2] [] Required := by
  refine priced 5001 [(111,p 0x6cd4a05a4e29262241482c518828c2),(667,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step54793 : Forces 14 118 12 [1,3,0,9,0,10,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94685⟩, True.intro⟩, step94686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94687⟩, True.intro⟩, step94688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54794 : Forces 14 118 12 [1,3,0,9,0,10,0,5,11,7,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41728e626414834618830c2),(1,p 0x366ad435691ab41528e626414834618830c2),(2,p 0xd9ab51320e61a314824418820c2),(1,p 0xd98b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step54795 : Forces 14 118 12 [1,3,0,9,0,10,0,5,0,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29654 : Forces 14 118 11 [1,3,0,9,0,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54791⟩, True.intro⟩, step54792⟩, True.intro⟩, step54793⟩, True.intro⟩, step54794⟩, True.intro⟩, step54795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54796 : Forces 14 118 12 [1,3,0,9,0,0,10,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54797 : Forces 14 118 12 [1,3,11,9,0,0,10,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step94689 : Forces 14 118 13 [1,3,0,9,11,0,10,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94690 : Forces 14 118 13 [1,3,12,9,11,0,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step137194 : Forces 14 118 14 [1,3,0,9,11,12,10,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137195 : Forces 14 118 14 [1,3,13,9,11,12,10,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step137196 : Forces 14 118 14 [1,3,0,9,11,12,10,5,13,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step137197 : Forces 14 118 14 [1,3,0,9,11,12,10,5,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step94691 : Forces 14 118 13 [1,3,0,9,11,12,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137196⟩, True.intro⟩, step137197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94692 : Forces 14 118 13 [1,3,0,9,11,0,10,5,12,7,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step94693 : Forces 14 118 13 [1,3,0,9,11,0,10,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step54798 : Forces 14 118 12 [1,3,0,9,11,0,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94690⟩, True.intro⟩, True.intro⟩, step94691⟩, True.intro⟩, True.intro⟩, step94692⟩, True.intro⟩, step94693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94694 : Forces 14 118 13 [1,3,0,9,0,11,10,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94695 : Forces 14 118 13 [1,3,12,9,0,11,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94696 : Forces 14 118 13 [1,3,0,9,12,11,10,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94697 : Forces 14 118 13 [1,3,0,9,0,11,10,5,12,7,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94698 : Forces 14 118 13 [1,3,0,9,0,11,10,5,0,7,12,6,2] [] Required := by
  refine priced 5001 [(111,p 0x6cd4a05a4e29262241482c518828c2),(667,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step54799 : Forces 14 118 12 [1,3,0,9,0,11,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94695⟩, True.intro⟩, step94696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94697⟩, True.intro⟩, step94698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54800 : Forces 14 118 12 [1,3,0,9,0,0,10,5,11,7,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step54801 : Forces 14 118 12 [1,3,0,9,0,0,10,5,0,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step29655 : Forces 14 118 11 [1,3,0,9,0,0,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54797⟩, True.intro⟩, step54798⟩, step54799⟩, True.intro⟩, True.intro⟩, step54800⟩, True.intro⟩, step54801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29656 : Forces 14 118 11 [1,3,0,9,0,0,0,5,10,7,0,6,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step29657 : Forces 14 118 11 [1,3,0,9,0,0,0,5,0,7,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1729282689e314824418820c2)] ?_
  decide +kernel

theorem step15936 : Forces 14 118 10 [1,3,0,9,0,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step29651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29652⟩, True.intro⟩, step29653⟩, step29654⟩, step29655⟩, True.intro⟩, step29656⟩, True.intro⟩, step29657⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
