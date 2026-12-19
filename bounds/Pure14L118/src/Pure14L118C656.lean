import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9765 : Forces 14 118 9 [1,4,0,0,0,0,0,3,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step9766 : Forces 14 118 9 [1,4,8,0,0,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step35545 : Forces 14 118 11 [1,4,0,8,0,0,0,3,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step35546 : Forces 14 118 11 [1,4,10,8,0,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step67527 : Forces 14 118 12 [1,4,0,8,10,0,0,3,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67528 : Forces 14 118 12 [1,4,11,8,10,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113977 : Forces 14 118 13 [1,4,0,8,10,11,0,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step113978 : Forces 14 118 13 [1,4,12,8,10,11,0,3,0,0,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step113979 : Forces 14 118 13 [1,4,0,8,10,11,12,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113980 : Forces 14 118 13 [1,4,0,8,10,11,0,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step113981 : Forces 14 118 13 [1,4,0,8,10,11,0,3,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step67529 : Forces 14 118 12 [1,4,0,8,10,11,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step113977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113979⟩, True.intro⟩, step113980⟩, step113981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113982 : Forces 14 118 13 [1,4,0,8,10,0,11,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step113983 : Forces 14 118 13 [1,4,12,8,10,0,11,3,0,0,6,7,2] [] Required := by
  refine priced 10000 [(517,p 0x36d96940a49c99062873103186),(62,p 0x1b5ca4a04a4e4483143988),(445,p 0x1b5ca4a04a4e4473143188),(27,p 0x1b5c94a04a4e3c73143188),(10,p 0xca64a503c63143188),(99,p 0x5d325281e318a),(275,p 0x55325281e318a),(89,p 0x55325281a318a),(10,p 0x5494a4318c),(179,p 0x94a4318c)] ?_
  decide +kernel

theorem step183372 : Forces 14 118 17 [1,4,0,8,10,12,11,3,0,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step183373 : Forces 14 118 17 [1,4,16,8,10,12,11,3,0,0,6,7,2] [] Required := by
  refine priced 8 [(1,p 0xdaa4a50),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step183374 : Forces 14 118 17 [1,4,0,8,10,12,11,3,16,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step183375 : Forces 14 118 17 [1,4,0,8,10,12,11,3,0,16,6,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step177766 : Forces 14 118 16 [1,4,0,8,10,12,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step183372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183374⟩, step183375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168434 : Forces 14 118 15 [1,4,0,8,10,12,11,3,0,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177766
  decide +kernel

theorem step150850 : Forces 14 118 14 [1,4,0,8,10,12,11,3,0,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step168434
  decide +kernel

theorem step113984 : Forces 14 118 13 [1,4,0,8,10,12,11,3,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step150850
  decide +kernel

theorem step113985 : Forces 14 118 13 [1,4,0,8,10,0,11,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step113986 : Forces 14 118 13 [1,4,0,8,10,0,11,3,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step67530 : Forces 14 118 12 [1,4,0,8,10,0,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step113982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113983⟩, True.intro⟩, True.intro⟩, step113984⟩, True.intro⟩, True.intro⟩, step113985⟩, step113986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67531 : Forces 14 118 12 [1,4,0,8,10,0,0,3,11,0,6,7,2] [] Required := by
  refine priced 9996 [(526,p 0x1b35491aa4154c9314418834618830c2),(263,p 0x1b2d4916a41344731431882c518828c2),(88,p 0x294a22318c24318818c2),(965,p 0x529444631818c6)] ?_
  decide +kernel

theorem step67532 : Forces 14 118 12 [1,4,0,8,10,0,0,3,0,11,6,7,2] [] Required := by
  refine priced 10001 [(377,p 0xd9a94154c8314418834518828c2),(189,p 0xb96941344831431882c518828c2),(755,p 0xa949413447314318824418820c2)] ?_
  decide +kernel

theorem step35547 : Forces 14 118 11 [1,4,0,8,10,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step67527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67528⟩, True.intro⟩, True.intro⟩, step67529⟩, step67530⟩, True.intro⟩, step67531⟩, step67532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67533 : Forces 14 118 12 [1,4,0,8,0,10,0,3,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67534 : Forces 14 118 12 [1,4,11,8,0,10,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step113987 : Forces 14 118 13 [1,4,0,8,11,10,0,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step113988 : Forces 14 118 13 [1,4,12,8,11,10,0,3,0,0,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step113989 : Forces 14 118 13 [1,4,0,8,11,10,12,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113990 : Forces 14 118 13 [1,4,0,8,11,10,0,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step113991 : Forces 14 118 13 [1,4,0,8,11,10,0,3,0,12,6,7,2] [] Required := by
  refine priced 16 [(1,p 0x6cd4a0a92730839441c834518828c2),(1,p 0x1525282241cc24418820c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step67535 : Forces 14 118 12 [1,4,0,8,11,10,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step113987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113989⟩, True.intro⟩, step113990⟩, step113991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113992 : Forces 14 118 13 [1,4,0,8,0,10,11,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step113993 : Forces 14 118 13 [1,4,12,8,0,10,11,3,0,0,6,7,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step183376 : Forces 14 118 17 [1,4,0,8,12,10,11,3,0,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step183377 : Forces 14 118 17 [1,4,16,8,12,10,11,3,0,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step183378 : Forces 14 118 17 [1,4,0,8,12,10,11,3,16,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step183379 : Forces 14 118 17 [1,4,0,8,12,10,11,3,0,16,6,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step177767 : Forces 14 118 16 [1,4,0,8,12,10,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step183376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183378⟩, step183379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168435 : Forces 14 118 15 [1,4,0,8,12,10,11,3,0,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177767
  decide +kernel

theorem step150851 : Forces 14 118 14 [1,4,0,8,12,10,11,3,0,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step168435
  decide +kernel

theorem step113994 : Forces 14 118 13 [1,4,0,8,12,10,11,3,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step150851
  decide +kernel

theorem step113995 : Forces 14 118 13 [1,4,0,8,0,10,11,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step113996 : Forces 14 118 13 [1,4,0,8,0,10,11,3,0,12,6,7,2] [] Required := by
  refine priced 10000 [(217,p 0x6cd4a05a4e292626414834518828c2),(1305,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step67536 : Forces 14 118 12 [1,4,0,8,0,10,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step113992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113993⟩, True.intro⟩, step113994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113995⟩, step113996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113997 : Forces 14 118 13 [1,4,0,8,0,10,0,3,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step113998 : Forces 14 118 13 [1,4,12,8,0,10,0,3,11,0,6,7,2] [] Required := by
  refine priced 10001 [(1667,p 0xd94a49120e61a3148),(833,p 0x16a51120e61a3148)] ?_
  decide +kernel

theorem step113999 : Forces 14 118 13 [1,4,0,8,12,10,0,3,11,0,6,7,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step114000 : Forces 14 118 13 [1,4,0,8,0,10,12,3,11,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114001 : Forces 14 118 13 [1,4,0,8,0,10,0,3,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67537 : Forces 14 118 12 [1,4,0,8,0,10,0,3,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step113997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113998⟩, True.intro⟩, step113999⟩, True.intro⟩, step114000⟩, True.intro⟩, True.intro⟩, step114001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67538 : Forces 14 118 12 [1,4,0,8,0,10,0,3,0,11,6,7,2] [] Required := by
  refine priced 10002 [(357,p 0xd9a941524e622394834518828c2),(1072,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step35548 : Forces 14 118 11 [1,4,0,8,0,10,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step67533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67534⟩, True.intro⟩, step67535⟩, True.intro⟩, step67536⟩, True.intro⟩, step67537⟩, step67538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35549 : Forces 14 118 11 [1,4,0,8,0,0,10,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step35550 : Forces 14 118 11 [1,4,0,8,0,0,0,3,10,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step35551 : Forces 14 118 11 [1,4,0,8,0,0,0,3,0,10,6,7,2] [] Required := by
  refine priced 7 [(1,p 0x172d28268a231482c418820c2)] ?_
  decide +kernel

theorem step18875 : Forces 14 118 10 [1,4,0,8,0,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step35545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35546⟩, True.intro⟩, step35547⟩, step35548⟩, step35549⟩, True.intro⟩, step35550⟩, step35551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9767 : Forces 14 118 9 [1,4,0,8,0,0,0,3,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18875
  decide +kernel

theorem step35552 : Forces 14 118 11 [1,4,0,0,8,0,0,3,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step35553 : Forces 14 118 11 [1,4,10,0,8,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step67539 : Forces 14 118 12 [1,4,0,10,8,0,0,3,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67540 : Forces 14 118 12 [1,4,11,10,8,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114002 : Forces 14 118 13 [1,4,0,10,8,11,0,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114003 : Forces 14 118 13 [1,4,12,10,8,11,0,3,0,0,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step114004 : Forces 14 118 13 [1,4,0,10,8,11,12,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114005 : Forces 14 118 13 [1,4,0,10,8,11,0,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114006 : Forces 14 118 13 [1,4,0,10,8,11,0,3,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step67541 : Forces 14 118 12 [1,4,0,10,8,11,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step114002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114004⟩, True.intro⟩, step114005⟩, step114006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114007 : Forces 14 118 13 [1,4,0,10,8,0,11,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114008 : Forces 14 118 13 [1,4,12,10,8,0,11,3,0,0,6,7,2] [] Required := by
  refine priced 10000 [(517,p 0x36d96940a49c99062873103186),(62,p 0x1b5ca4a04a4e4483143988),(445,p 0x1b5ca4a04a4e4473143188),(27,p 0x1b5c94a04a4e3c73143188),(10,p 0xca64a503c63143188),(99,p 0x5d325281e318a),(275,p 0x55325281e318a),(89,p 0x55325281a318a),(10,p 0x5494a4318c),(179,p 0x94a4318c)] ?_
  decide +kernel

theorem step183380 : Forces 14 118 17 [1,4,0,10,8,12,11,3,0,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step183381 : Forces 14 118 17 [1,4,16,10,8,12,11,3,0,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step183382 : Forces 14 118 17 [1,4,0,10,8,12,11,3,16,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step183383 : Forces 14 118 17 [1,4,0,10,8,12,11,3,0,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177768 : Forces 14 118 16 [1,4,0,10,8,12,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step183380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183382⟩, step183383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168436 : Forces 14 118 15 [1,4,0,10,8,12,11,3,0,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177768
  decide +kernel

theorem step150852 : Forces 14 118 14 [1,4,0,10,8,12,11,3,0,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step168436
  decide +kernel

theorem step114009 : Forces 14 118 13 [1,4,0,10,8,12,11,3,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step150852
  decide +kernel

theorem step114010 : Forces 14 118 13 [1,4,0,10,8,0,11,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114011 : Forces 14 118 13 [1,4,0,10,8,0,11,3,0,12,6,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step67542 : Forces 14 118 12 [1,4,0,10,8,0,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step114007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114008⟩, True.intro⟩, True.intro⟩, step114009⟩, True.intro⟩, True.intro⟩, step114010⟩, step114011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67543 : Forces 14 118 12 [1,4,0,10,8,0,0,3,11,0,6,7,2] [] Required := by
  refine priced 9996 [(526,p 0x1b35491aa4154c9314418834618830c2),(263,p 0x1b2d4916a41344731431882c518828c2),(88,p 0x294a22318c24318818c2),(965,p 0x529444631818c6)] ?_
  decide +kernel

theorem step67544 : Forces 14 118 12 [1,4,0,10,8,0,0,3,0,11,6,7,2] [] Required := by
  refine priced 10003 [(455,p 0xd9a94154c8314418834518828c2),(227,p 0xc96941344831431882c518828c2),(1136,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step35554 : Forces 14 118 11 [1,4,0,10,8,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step67539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67540⟩, True.intro⟩, True.intro⟩, step67541⟩, step67542⟩, True.intro⟩, step67543⟩, step67544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67545 : Forces 14 118 12 [1,4,0,0,8,10,0,3,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67546 : Forces 14 118 12 [1,4,11,0,8,10,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114012 : Forces 14 118 13 [1,4,0,11,8,10,0,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114013 : Forces 14 118 13 [1,4,12,11,8,10,0,3,0,0,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step114014 : Forces 14 118 13 [1,4,0,11,8,10,12,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114015 : Forces 14 118 13 [1,4,0,11,8,10,0,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114016 : Forces 14 118 13 [1,4,0,11,8,10,0,3,0,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step67547 : Forces 14 118 12 [1,4,0,11,8,10,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step114012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114014⟩, True.intro⟩, step114015⟩, step114016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67548 : Forces 14 118 12 [1,4,0,0,8,10,11,3,0,0,6,7,2] [] Required := by
  refine priced 11 [(1,p 0x6d5292812938d24318818c2),(2,p 0x2e992940b1c318818c2),(1,p 0x55325281618c6)] ?_
  decide +kernel

theorem step67549 : Forces 14 118 12 [1,4,0,0,8,10,0,3,11,0,6,7,2] [] Required := by
  refine priced 10004 [(148,p 0x1b35491aa41724e612729134618830c2),(296,p 0x1b35491aa41724e612729134518828c2),(75,p 0x1b35491aa41524e612728f34518828c2),(74,p 0x1b35491aa41324e612728f34518828c2),(74,p 0x1b35491aa41324e610728d2c518828c2),(1037,p 0x294a10738b1c318818c2)] ?_
  decide +kernel

theorem step67550 : Forces 14 118 12 [1,4,0,0,8,10,0,3,0,11,6,7,2] [] Required := by
  refine priced 7 [(1,p 0xb96941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step35555 : Forces 14 118 11 [1,4,0,0,8,10,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step67545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67546⟩, step67547⟩, True.intro⟩, True.intro⟩, step67548⟩, True.intro⟩, step67549⟩, step67550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35556 : Forces 14 118 11 [1,4,0,0,8,0,10,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step35557 : Forces 14 118 11 [1,4,0,0,8,0,0,3,10,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step35558 : Forces 14 118 11 [1,4,0,0,8,0,0,3,0,10,6,7,2] [] Required := by
  refine priced 33 [(1,p 0x1b35282e99262912c518828c2),(2,p 0x1525282288c628b1c318818c2),(6,p 0x1325282268c628b1c318818c2),(2,p 0x63182108)] ?_
  decide +kernel

theorem step18876 : Forces 14 118 10 [1,4,0,0,8,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step35552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35553⟩, step35554⟩, True.intro⟩, step35555⟩, step35556⟩, True.intro⟩, step35557⟩, step35558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9768 : Forces 14 118 9 [1,4,0,0,8,0,0,3,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18876
  decide +kernel

theorem step35559 : Forces 14 118 11 [1,4,0,0,0,8,0,3,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step35560 : Forces 14 118 11 [1,4,10,0,0,8,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step67551 : Forces 14 118 12 [1,4,0,10,0,8,0,3,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67552 : Forces 14 118 12 [1,4,11,10,0,8,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114017 : Forces 14 118 13 [1,4,0,10,11,8,0,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114018 : Forces 14 118 13 [1,4,12,10,11,8,0,3,0,0,6,7,2] [] Required := by
  refine priced 9999 [(478,p 0x1b6cd4a0a92730939441c8),(192,p 0x1b6cb4a0992730839439c8),(239,p 0xdaa4a5044839839ca),(335,p 0x5d325282241cc)] ?_
  decide +kernel

theorem step114019 : Forces 14 118 13 [1,4,0,10,11,8,12,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114020 : Forces 14 118 13 [1,4,0,10,11,8,0,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114021 : Forces 14 118 13 [1,4,0,10,11,8,0,3,0,12,6,7,2] [] Required := by
  refine priced 9998 [(263,p 0x6cd4a0a92730839441c834618830c2),(263,p 0x6cd4a0a92730839441c834518828c2),(1053,p 0x1525282241cc24318818c2)] ?_
  decide +kernel

theorem step67553 : Forces 14 118 12 [1,4,0,10,11,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step114017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114019⟩, True.intro⟩, step114020⟩, step114021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67554 : Forces 14 118 12 [1,4,0,10,0,8,11,3,0,0,6,7,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5cb4a04a4e252622314824418820c2),(1667,p 0x5d325281a29481c318818c2)] ?_
  decide +kernel

theorem step114022 : Forces 14 118 13 [1,4,0,10,0,8,0,3,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114023 : Forces 14 118 13 [1,4,12,10,0,8,0,3,11,0,6,7,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x5294447398314a),(2,p 0xa528294a)] ?_
  decide +kernel

theorem step114024 : Forces 14 118 13 [1,4,0,10,12,8,0,3,11,0,6,7,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step114025 : Forces 14 118 13 [1,4,0,10,0,8,12,3,11,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114026 : Forces 14 118 13 [1,4,0,10,0,8,0,3,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67555 : Forces 14 118 12 [1,4,0,10,0,8,0,3,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step114022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114023⟩, True.intro⟩, step114024⟩, True.intro⟩, step114025⟩, True.intro⟩, True.intro⟩, step114026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67556 : Forces 14 118 12 [1,4,0,10,0,8,0,3,0,11,6,7,2] [] Required := by
  refine priced 10001 [(294,p 0xd9a941728e626414834618830c2),(588,p 0xa94941320e61e314824418820c2),(589,p 0xa94941120e61a314824418818c2)] ?_
  decide +kernel

theorem step35561 : Forces 14 118 11 [1,4,0,10,0,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step67551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67552⟩, True.intro⟩, step67553⟩, True.intro⟩, step67554⟩, True.intro⟩, step67555⟩, step67556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67557 : Forces 14 118 12 [1,4,0,0,10,8,0,3,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67558 : Forces 14 118 12 [1,4,11,0,10,8,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114027 : Forces 14 118 13 [1,4,0,11,10,8,0,3,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114028 : Forces 14 118 13 [1,4,12,11,10,8,0,3,0,0,6,7,2] [] Required := by
  refine priced 9999 [(478,p 0x1b6cd4a0a92730939441c8),(192,p 0x1b6cb4a0992730839439c8),(239,p 0xdaa4a5044839839ca),(335,p 0x5d325282241cc)] ?_
  decide +kernel

theorem step114029 : Forces 14 118 13 [1,4,0,11,10,8,12,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114030 : Forces 14 118 13 [1,4,0,11,10,8,0,3,12,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114031 : Forces 14 118 13 [1,4,0,11,10,8,0,3,0,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step67559 : Forces 14 118 12 [1,4,0,11,10,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step114027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114029⟩, True.intro⟩, step114030⟩, step114031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67560 : Forces 14 118 12 [1,4,0,0,10,8,11,3,0,0,6,7,2] [] Required := by
  refine priced 11 [(1,p 0x6d5292812938d24318818c2),(2,p 0x2e992940b1c318818c2),(1,p 0x55325281618c6)] ?_
  decide +kernel

theorem step67561 : Forces 14 118 12 [1,4,0,0,10,8,0,3,11,0,6,7,2] [] Required := by
  refine priced 10002 [(635,p 0x1b35491aa41724e612729134618830c2),(159,p 0xb52888e730b1c318818c2),(158,p 0x2d4a10738b1c318818c2),(477,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step67562 : Forces 14 118 12 [1,4,0,0,10,8,0,3,0,11,6,7,2] [] Required := by
  refine priced 7 [(1,p 0xb96941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step35562 : Forces 14 118 11 [1,4,0,0,10,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step67557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67558⟩, step67559⟩, True.intro⟩, True.intro⟩, step67560⟩, True.intro⟩, step67561⟩, step67562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35563 : Forces 14 118 11 [1,4,0,0,0,8,10,3,0,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step35564 : Forces 14 118 11 [1,4,0,0,0,8,0,3,10,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step35565 : Forces 14 118 11 [1,4,0,0,0,8,0,3,0,10,6,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x172d282641cc44d24418820c2),(556,p 0x1529282241cc34d24418820c2)] ?_
  decide +kernel

theorem step18877 : Forces 14 118 10 [1,4,0,0,0,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step35559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35560⟩, step35561⟩, step35562⟩, True.intro⟩, step35563⟩, True.intro⟩, step35564⟩, step35565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9769 : Forces 14 118 9 [1,4,0,0,0,8,0,3,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18877
  decide +kernel

theorem step9770 : Forces 14 118 9 [1,4,0,0,0,0,8,3,0,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x2e992940f2cb1c318818c2),(1,p 0x55325281a59218c6),(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step9771 : Forces 14 118 9 [1,4,0,0,0,0,0,3,8,0,6,7,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5246a9055344d2c518828c2),(3077,p 0x79a59218c6)] ?_
  decide +kernel

theorem step9772 : Forces 14 118 9 [1,4,0,0,0,0,0,3,0,8,6,7,2] [] Required := by
  refine priced 10003 [(323,p 0x366a5055144d2c518828c2),(967,p 0x2a52504d13cd24418820c2),(323,p 0x2a525044f34b24318818c2),(322,p 0x226962108),(968,p 0x294a)] ?_
  decide +kernel

theorem step4117 : Forces 14 118 8 [1,4,0,0,0,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step9765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9766⟩, step9767⟩, step9768⟩, step9769⟩, step9770⟩, True.intro⟩, step9771⟩, step9772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4118 : Forces 14 118 8 [1,4,0,0,0,0,0,3,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f34518828c2),(2,p 0x36daa52504d13cd24418820c2),(2,p 0x36aa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step18878 : Forces 14 118 10 [1,4,7,0,0,0,0,3,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a278c41852082902),(2,p 0x1b6d529282689e68841842082102),(2,p 0x1b55325282279a2108)] ?_
  decide +kernel

theorem step18879 : Forces 14 118 10 [1,4,7,9,0,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(222,p 0xdb6a94941344f18a40a51852882942),(667,p 0x1b65529282279a2948),(444,p 0x1b55325282279a2948),(667,p 0x1b55325282269a2948),(889,p 0x175532528226962948),(1111,p 0x5d54c94a089a294a)] ?_
  decide +kernel

theorem step18880 : Forces 14 118 10 [1,4,7,0,9,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xdb6b94941344831468a41852082902),(1,p 0x2eaa64a504463182108),(1,p 0x5d525291e318c),(1,p 0x175494a4318c)] ?_
  decide +kernel

theorem step35566 : Forces 14 118 11 [1,4,7,0,0,9,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step35567 : Forces 14 118 11 [1,4,7,10,0,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 9999 [(270,p 0x6db6cd4a0a94731320a40c51862883142),(406,p 0xdb6a94941320e61a3148),(135,p 0xdb2a94941320e61a3148),(405,p 0xdb2a94941120e61a3148),(541,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step35568 : Forces 14 118 11 [1,4,7,0,10,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 10001 [(385,p 0x6db5cb4a0a92730839468c41862083102),(384,p 0x6db54a4a0990730839468a41852082902),(1923,p 0xcaa992940839c2108),(770,p 0xbaa4a52),(1538,p 0x5294)] ?_
  decide +kernel

theorem step35569 : Forces 14 118 11 [1,4,7,0,0,9,10,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(351,p 0x6db54a4a0524e25262268a41852082902),(877,p 0x36daa525025271e68841842082102),(877,p 0x1b55325281a2108),(702,p 0x5532528162108)] ?_
  decide +kernel

theorem step35570 : Forces 14 118 11 [1,4,7,0,0,9,0,3,10,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6d7294914a41320e61a58841842082102),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step35571 : Forces 14 118 11 [1,4,7,0,0,9,0,3,0,10,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6cc5a8a94941320e61a58841842082102),(2,p 0x294a)] ?_
  decide +kernel

theorem step35572 : Forces 14 118 11 [1,4,7,0,0,9,0,3,0,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2e992940839c6922106)] ?_
  decide +kernel

theorem step18881 : Forces 14 118 10 [1,4,7,0,0,9,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35567⟩, step35568⟩, True.intro⟩, step35569⟩, True.intro⟩, step35570⟩, step35571⟩, step35572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18882 : Forces 14 118 10 [1,4,7,0,0,0,9,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step18883 : Forces 14 118 10 [1,4,7,0,0,0,0,3,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step18884 : Forces 14 118 10 [1,4,7,0,0,0,0,3,0,9,0,6,2] [] Required := by
  refine priced 9998 [(103,p 0xd9ab51b35282aaa668c41862083102),(412,p 0xd9ab5172928268a268a41852082902),(825,p 0xd9ab51529282689a58841842082102),(928,p 0x16b5932528226962108),(1546,p 0x1a294a)] ?_
  decide +kernel

theorem step18885 : Forces 14 118 10 [1,4,7,0,0,0,0,3,0,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x5d325282269a58a41842082102),(4,p 0x5d32528226962108)] ?_
  decide +kernel

theorem step9773 : Forces 14 118 9 [1,4,7,0,0,0,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18879⟩, step18880⟩, step18881⟩, step18882⟩, True.intro⟩, step18883⟩, step18884⟩, step18885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4119 : Forces 14 118 8 [1,4,7,0,0,0,0,3,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9773
  decide +kernel

theorem step18886 : Forces 14 118 10 [1,4,0,7,0,0,0,3,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step18887 : Forces 14 118 10 [1,4,9,7,0,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 10000 [(222,p 0xdb6a94941344f18a40a51852882942),(667,p 0x1b65529282279a2948),(444,p 0x1b55325282279a2948),(667,p 0x1b55325282269a2948),(889,p 0x175532528226962948),(1111,p 0x5d54c94a089a294a)] ?_
  decide +kernel

end Pure14L118
