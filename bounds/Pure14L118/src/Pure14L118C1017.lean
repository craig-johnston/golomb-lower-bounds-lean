import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42667 : Forces 14 118 11 [3,1,0,0,8,0,0,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step42668 : Forces 14 118 11 [3,1,10,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x6cd5a8d96941544831468c41852082902),(714,p 0x6cd5a8b94941344831468a41852082902),(1429,p 0x5ad625291e318c),(714,p 0x25291e318c)] ?_
  decide +kernel

theorem step42669 : Forces 14 118 11 [3,1,0,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 9998 [(301,p 0x6cd5a8d9a94154c8314418834618828c2),(181,p 0x6cd5a8d9694154c831441882c518828c2),(120,p 0x6cd5a8d96941544831439882c518828c2),(121,p 0x6cd5a8b94941344831439882c518828c2),(241,p 0x6cd5a8b94941344831439882c518820c2),(120,p 0x6cd5a8b94941344731431882c518820c2)] ?_
  decide +kernel

theorem step81524 : Forces 14 118 12 [3,1,0,0,8,10,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158960 : Forces 14 118 14 [3,1,11,0,8,10,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158961 : Forces 14 118 14 [3,1,11,13,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172807 : Forces 14 118 15 [3,1,11,0,8,10,13,6,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172808 : Forces 14 118 15 [3,1,11,14,8,10,13,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step172809 : Forces 14 118 15 [3,1,11,0,8,10,13,6,14,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step172810 : Forces 14 118 15 [3,1,11,0,8,10,13,6,0,9,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step158962 : Forces 14 118 14 [3,1,11,0,8,10,13,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step172807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172809⟩, True.intro⟩, step172810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172811 : Forces 14 118 15 [3,1,11,0,8,10,0,6,13,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step172812 : Forces 14 118 15 [3,1,11,14,8,10,0,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step184667 : Forces 14 118 17 [3,1,11,0,8,10,14,6,13,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184668 : Forces 14 118 17 [3,1,11,16,8,10,14,6,13,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step184669 : Forces 14 118 17 [3,1,11,0,8,10,14,6,13,9,16,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step180358 : Forces 14 118 16 [3,1,11,0,8,10,14,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step184667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172813 : Forces 14 118 15 [3,1,11,0,8,10,14,6,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180358
  decide +kernel

theorem step172814 : Forces 14 118 15 [3,1,11,0,8,10,0,6,13,9,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step158963 : Forces 14 118 14 [3,1,11,0,8,10,0,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step172811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172812⟩, True.intro⟩, True.intro⟩, step172813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158964 : Forces 14 118 14 [3,1,11,0,8,10,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step129655 : Forces 14 118 13 [3,1,11,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step158960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158961⟩, True.intro⟩, True.intro⟩, step158962⟩, True.intro⟩, step158963⟩, True.intro⟩, step158964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81525 : Forces 14 118 12 [3,1,11,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129655
  decide +kernel

theorem step81526 : Forces 14 118 12 [3,1,0,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839841ca24418820c2)] ?_
  decide +kernel

theorem step129656 : Forces 14 118 13 [3,1,0,0,8,10,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172815 : Forces 14 118 15 [3,1,12,0,8,10,11,6,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172816 : Forces 14 118 15 [3,1,12,14,8,10,11,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step172817 : Forces 14 118 15 [3,1,12,0,8,10,11,6,14,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step172818 : Forces 14 118 15 [3,1,12,0,8,10,11,6,0,9,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step158965 : Forces 14 118 14 [3,1,12,0,8,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step172815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172817⟩, True.intro⟩, step172818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129657 : Forces 14 118 13 [3,1,12,0,8,10,11,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158965
  decide +kernel

theorem step129658 : Forces 14 118 13 [3,1,0,12,8,10,11,6,0,9,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129659 : Forces 14 118 13 [3,1,0,0,8,10,11,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step129660 : Forces 14 118 13 [3,1,0,0,8,10,11,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step81527 : Forces 14 118 12 [3,1,0,0,8,10,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step129656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129657⟩, step129658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129659⟩, True.intro⟩, step129660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81528 : Forces 14 118 12 [3,1,0,0,8,10,0,6,11,9,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step81529 : Forces 14 118 12 [3,1,0,0,8,10,0,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step42670 : Forces 14 118 11 [3,1,0,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step81524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81525⟩, step81526⟩, True.intro⟩, True.intro⟩, step81527⟩, True.intro⟩, step81528⟩, True.intro⟩, step81529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81530 : Forces 14 118 12 [3,1,0,0,8,0,10,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81531 : Forces 14 118 12 [3,1,11,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step81532 : Forces 14 118 12 [3,1,0,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2)] ?_
  decide +kernel

theorem step129661 : Forces 14 118 13 [3,1,0,0,8,11,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129662 : Forces 14 118 13 [3,1,12,0,8,11,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129663 : Forces 14 118 13 [3,1,0,12,8,11,10,6,0,9,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129664 : Forces 14 118 13 [3,1,0,0,8,11,10,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step129665 : Forces 14 118 13 [3,1,0,0,8,11,10,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step81533 : Forces 14 118 12 [3,1,0,0,8,11,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step129661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129662⟩, step129663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129664⟩, True.intro⟩, step129665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81534 : Forces 14 118 12 [3,1,0,0,8,0,10,6,11,9,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81535 : Forces 14 118 12 [3,1,0,0,8,0,10,6,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42671 : Forces 14 118 11 [3,1,0,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step81530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81531⟩, step81532⟩, True.intro⟩, step81533⟩, True.intro⟩, True.intro⟩, step81534⟩, True.intro⟩, step81535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42672 : Forces 14 118 11 [3,1,0,0,8,0,0,6,10,9,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42673 : Forces 14 118 11 [3,1,0,0,8,0,0,6,0,9,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1b2d282a890628f2c518828c2),(476,p 0x1729282288e628d24418820c2),(953,p 0x1525282278c628b1c318818c2),(476,p 0x3c63182108)] ?_
  decide +kernel

theorem step22565 : Forces 14 118 10 [3,1,0,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42668⟩, step42669⟩, True.intro⟩, step42670⟩, step42671⟩, True.intro⟩, step42672⟩, True.intro⟩, step42673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42674 : Forces 14 118 11 [3,1,0,0,8,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step42675 : Forces 14 118 11 [3,1,10,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step81536 : Forces 14 118 12 [3,1,0,10,8,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81537 : Forces 14 118 12 [3,1,11,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db2d282a99062873103186),(2,p 0x36a9494134473143188),(2,p 0x154c94a089e318a)] ?_
  decide +kernel

theorem step129666 : Forces 14 118 13 [3,1,0,10,8,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129667 : Forces 14 118 13 [3,1,12,10,8,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129668 : Forces 14 118 13 [3,1,0,10,8,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step129669 : Forces 14 118 13 [3,1,0,10,8,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step158966 : Forces 14 118 14 [3,1,0,10,8,11,0,6,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step158967 : Forces 14 118 14 [3,1,13,10,8,11,0,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158968 : Forces 14 118 14 [3,1,0,10,8,11,13,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step158969 : Forces 14 118 14 [3,1,0,10,8,11,0,6,13,12,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step129670 : Forces 14 118 13 [3,1,0,10,8,11,0,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step158966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158968⟩, True.intro⟩, step158969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81538 : Forces 14 118 12 [3,1,0,10,8,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129668⟩, True.intro⟩, step129669⟩, step129670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129671 : Forces 14 118 13 [3,1,0,10,8,0,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129672 : Forces 14 118 13 [3,1,12,10,8,0,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158970 : Forces 14 118 14 [3,1,0,10,8,12,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158971 : Forces 14 118 14 [3,1,13,10,8,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158972 : Forces 14 118 14 [3,1,0,10,8,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158973 : Forces 14 118 14 [3,1,0,10,8,12,11,6,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129673 : Forces 14 118 13 [3,1,0,10,8,12,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158972⟩, step158973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129674 : Forces 14 118 13 [3,1,0,10,8,0,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step158974 : Forces 14 118 14 [3,1,0,10,8,0,11,6,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step158975 : Forces 14 118 14 [3,1,13,10,8,0,11,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158976 : Forces 14 118 14 [3,1,0,10,8,13,11,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step158977 : Forces 14 118 14 [3,1,0,10,8,0,11,6,13,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129675 : Forces 14 118 13 [3,1,0,10,8,0,11,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step158974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158975⟩, True.intro⟩, True.intro⟩, step158976⟩, True.intro⟩, True.intro⟩, step158977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81539 : Forces 14 118 12 [3,1,0,10,8,0,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129672⟩, True.intro⟩, True.intro⟩, step129673⟩, True.intro⟩, True.intro⟩, step129674⟩, step129675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81540 : Forces 14 118 12 [3,1,0,10,8,0,0,6,11,0,9,5,2] [] Required := by
  refine priced 9999 [(385,p 0x1b35491aa4154c9314418834618828c2),(384,p 0x1b354916a4154c831439882c518828c2),(769,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step81541 : Forces 14 118 12 [3,1,0,10,8,0,0,6,0,11,9,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step42676 : Forces 14 118 11 [3,1,0,10,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step81536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81537⟩, True.intro⟩, True.intro⟩, step81538⟩, step81539⟩, True.intro⟩, step81540⟩, step81541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81542 : Forces 14 118 12 [3,1,0,0,8,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step81543 : Forces 14 118 12 [3,1,11,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine priced 11 [(1,p 0x6d525282239cc2c420c2104),(2,p 0xba64a504473982108),(2,p 0x2a992940739c2108)] ?_
  decide +kernel

theorem step129676 : Forces 14 118 13 [3,1,0,11,8,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129677 : Forces 14 118 13 [3,1,12,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129678 : Forces 14 118 13 [3,1,0,11,8,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step129679 : Forces 14 118 13 [3,1,0,11,8,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step158978 : Forces 14 118 14 [3,1,0,11,8,10,0,6,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step158979 : Forces 14 118 14 [3,1,13,11,8,10,0,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158980 : Forces 14 118 14 [3,1,0,11,8,10,13,6,0,12,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158981 : Forces 14 118 14 [3,1,0,11,8,10,0,6,13,12,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step129680 : Forces 14 118 13 [3,1,0,11,8,10,0,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step158978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158980⟩, True.intro⟩, step158981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81544 : Forces 14 118 12 [3,1,0,11,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129678⟩, True.intro⟩, step129679⟩, step129680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129681 : Forces 14 118 13 [3,1,0,0,8,10,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step129682 : Forces 14 118 13 [3,1,12,0,8,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158982 : Forces 14 118 14 [3,1,0,12,8,10,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158983 : Forces 14 118 14 [3,1,13,12,8,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158984 : Forces 14 118 14 [3,1,0,12,8,10,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158985 : Forces 14 118 14 [3,1,0,12,8,10,11,6,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step129683 : Forces 14 118 13 [3,1,0,12,8,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158984⟩, step158985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129684 : Forces 14 118 13 [3,1,0,0,8,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step129685 : Forces 14 118 13 [3,1,0,0,8,10,11,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step81545 : Forces 14 118 12 [3,1,0,0,8,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129682⟩, step129683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129684⟩, step129685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81546 : Forces 14 118 12 [3,1,0,0,8,10,0,6,11,0,9,5,2] [] Required := by
  refine priced 9999 [(323,p 0x1b35491aa41524e612729134618828c2),(322,p 0x1b35491aa41524e612728f34618828c2),(645,p 0xb52888e730b1c318818c2),(323,p 0x294a10738b1c318818c2)] ?_
  decide +kernel

theorem step129686 : Forces 14 118 13 [3,1,0,0,8,10,0,6,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step129687 : Forces 14 118 13 [3,1,12,0,8,10,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129688 : Forces 14 118 13 [3,1,0,12,8,10,0,6,0,11,9,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step129689 : Forces 14 118 13 [3,1,0,0,8,10,12,6,0,11,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step129690 : Forces 14 118 13 [3,1,0,0,8,10,0,6,12,11,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step81547 : Forces 14 118 12 [3,1,0,0,8,10,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step129686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129687⟩, step129688⟩, True.intro⟩, True.intro⟩, step129689⟩, True.intro⟩, step129690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42677 : Forces 14 118 11 [3,1,0,0,8,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step81542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81543⟩, step81544⟩, True.intro⟩, True.intro⟩, step81545⟩, True.intro⟩, step81546⟩, step81547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42678 : Forces 14 118 11 [3,1,0,0,8,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step42679 : Forces 14 118 11 [3,1,0,0,8,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step42680 : Forces 14 118 11 [3,1,0,0,8,0,0,6,0,10,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1b2d282a890628f2c518828c2),(476,p 0x1729282288e628d24418820c2),(953,p 0x1525282278c628b1c318818c2),(476,p 0x3c63182108)] ?_
  decide +kernel

theorem step22566 : Forces 14 118 10 [3,1,0,0,8,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42675⟩, step42676⟩, True.intro⟩, step42677⟩, step42678⟩, True.intro⟩, step42679⟩, step42680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22567 : Forces 14 118 10 [3,1,0,0,0,8,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step22568 : Forces 14 118 10 [3,1,9,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce7162108)] ?_
  decide +kernel

theorem step42681 : Forces 14 118 11 [3,1,0,9,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step42682 : Forces 14 118 11 [3,1,10,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148),(667,p 0x5494a4294a)] ?_
  decide +kernel

theorem step42683 : Forces 14 118 11 [3,1,0,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step42684 : Forces 14 118 11 [3,1,0,9,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step81548 : Forces 14 118 12 [3,1,0,9,0,8,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81549 : Forces 14 118 12 [3,1,11,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x1b5ca52452904c839878c520528c2944),(435,p 0x6d7294914a41320e61a3148),(1304,p 0x6d7294914a4111ce61a2948),(435,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step81550 : Forces 14 118 12 [3,1,0,9,11,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129691 : Forces 14 118 13 [3,1,0,9,0,8,11,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129692 : Forces 14 118 13 [3,1,12,9,0,8,11,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step129693 : Forces 14 118 13 [3,1,0,9,12,8,11,6,10,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e34618828c2)] ?_
  decide +kernel

theorem step129694 : Forces 14 118 13 [3,1,0,9,0,8,11,6,10,12,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0xd9ab50d5a46ad02d6726414834618830c2),(228,p 0x366ad42d692239482c518820c2),(909,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129695 : Forces 14 118 13 [3,1,0,9,0,8,11,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81551 : Forces 14 118 12 [3,1,0,9,0,8,11,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129692⟩, True.intro⟩, step129693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129694⟩, step129695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81552 : Forces 14 118 12 [3,1,0,9,0,8,0,6,10,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step81553 : Forces 14 118 12 [3,1,0,9,0,8,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42685 : Forces 14 118 11 [3,1,0,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81549⟩, True.intro⟩, step81550⟩, True.intro⟩, step81551⟩, True.intro⟩, True.intro⟩, step81552⟩, step81553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42686 : Forces 14 118 11 [3,1,0,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 9996 [(180,p 0x6cd5a8d9a941728e626414834618830c2),(90,p 0x6cd5a8d9a941524e622414834618830c2),(45,p 0x6cd5a8d9a941524e622394834618830c2),(90,p 0x6cd5a8d96941524e622394834618830c2),(856,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step81554 : Forces 14 118 12 [3,1,0,9,0,8,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step81555 : Forces 14 118 12 [3,1,11,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129696 : Forces 14 118 13 [3,1,0,9,11,8,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129697 : Forces 14 118 13 [3,1,12,9,11,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step129698 : Forces 14 118 13 [3,1,0,9,11,8,12,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step129699 : Forces 14 118 13 [3,1,0,9,11,8,0,6,12,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step129700 : Forces 14 118 13 [3,1,0,9,11,8,0,6,0,12,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd4a0a92730839441c834618830c2),(555,p 0x2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81556 : Forces 14 118 12 [3,1,0,9,11,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step129696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129698⟩, True.intro⟩, step129699⟩, step129700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81557 : Forces 14 118 12 [3,1,0,9,0,8,11,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step81558 : Forces 14 118 12 [3,1,0,9,0,8,0,6,11,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step81559 : Forces 14 118 12 [3,1,0,9,0,8,0,6,0,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step42687 : Forces 14 118 11 [3,1,0,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step81554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81555⟩, True.intro⟩, step81556⟩, True.intro⟩, step81557⟩, True.intro⟩, step81558⟩, step81559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22569 : Forces 14 118 10 [3,1,0,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42682⟩, True.intro⟩, step42683⟩, True.intro⟩, step42684⟩, True.intro⟩, step42685⟩, step42686⟩, step42687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42688 : Forces 14 118 11 [3,1,0,0,9,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step42689 : Forces 14 118 11 [3,1,10,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step42690 : Forces 14 118 11 [3,1,0,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step42691 : Forces 14 118 11 [3,1,0,0,9,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step42692 : Forces 14 118 11 [3,1,0,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step81560 : Forces 14 118 12 [3,1,0,0,9,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158986 : Forces 14 118 14 [3,1,11,0,9,8,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158987 : Forces 14 118 14 [3,1,11,13,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172819 : Forces 14 118 15 [3,1,11,0,9,8,13,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172820 : Forces 14 118 15 [3,1,11,14,9,8,13,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step172821 : Forces 14 118 15 [3,1,11,0,9,8,13,6,14,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step172822 : Forces 14 118 15 [3,1,11,0,9,8,13,6,0,10,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step158988 : Forces 14 118 14 [3,1,11,0,9,8,13,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step172819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172821⟩, True.intro⟩, step172822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172823 : Forces 14 118 15 [3,1,11,0,9,8,0,6,13,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step172824 : Forces 14 118 15 [3,1,11,14,9,8,0,6,13,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step184670 : Forces 14 118 17 [3,1,11,0,9,8,14,6,13,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184671 : Forces 14 118 17 [3,1,11,16,9,8,14,6,13,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step184672 : Forces 14 118 17 [3,1,11,0,9,8,14,6,13,10,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step180359 : Forces 14 118 16 [3,1,11,0,9,8,14,6,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step184670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172825 : Forces 14 118 15 [3,1,11,0,9,8,14,6,13,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180359
  decide +kernel

theorem step172826 : Forces 14 118 15 [3,1,11,0,9,8,0,6,13,10,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step158989 : Forces 14 118 14 [3,1,11,0,9,8,0,6,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step172823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172824⟩, True.intro⟩, True.intro⟩, step172825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172827 : Forces 14 118 15 [3,1,11,0,9,8,0,6,0,10,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step172828 : Forces 14 118 15 [3,1,11,14,9,8,0,6,0,10,13,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step172829 : Forces 14 118 15 [3,1,11,0,9,8,14,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step172830 : Forces 14 118 15 [3,1,11,0,9,8,0,6,14,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step158990 : Forces 14 118 14 [3,1,11,0,9,8,0,6,0,10,13,5,2] [] Required := by
  refine splitGap ?_ step172827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172828⟩, True.intro⟩, True.intro⟩, step172829⟩, True.intro⟩, step172830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129701 : Forces 14 118 13 [3,1,11,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step158986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158987⟩, True.intro⟩, True.intro⟩, step158988⟩, True.intro⟩, step158989⟩, True.intro⟩, step158990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81561 : Forces 14 118 12 [3,1,11,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129701
  decide +kernel

theorem step81562 : Forces 14 118 12 [3,1,0,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839841ca24418820c2)] ?_
  decide +kernel

theorem step81563 : Forces 14 118 12 [3,1,0,0,9,8,11,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step81564 : Forces 14 118 12 [3,1,0,0,9,8,0,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step129702 : Forces 14 118 13 [3,1,0,0,9,8,0,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step129703 : Forces 14 118 13 [3,1,12,0,9,8,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129704 : Forces 14 118 13 [3,1,0,12,9,8,0,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step129705 : Forces 14 118 13 [3,1,0,0,9,8,12,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129706 : Forces 14 118 13 [3,1,0,0,9,8,0,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step81565 : Forces 14 118 12 [3,1,0,0,9,8,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step129702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129703⟩, step129704⟩, True.intro⟩, True.intro⟩, step129705⟩, True.intro⟩, step129706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42693 : Forces 14 118 11 [3,1,0,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step81560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81561⟩, step81562⟩, True.intro⟩, True.intro⟩, step81563⟩, True.intro⟩, step81564⟩, True.intro⟩, step81565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42694 : Forces 14 118 11 [3,1,0,0,9,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step22570 : Forces 14 118 10 [3,1,0,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42689⟩, step42690⟩, True.intro⟩, True.intro⟩, step42691⟩, True.intro⟩, step42692⟩, step42693⟩, step42694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22571 : Forces 14 118 10 [3,1,0,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step42695 : Forces 14 118 11 [3,1,0,0,0,8,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42696 : Forces 14 118 11 [3,1,10,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step81566 : Forces 14 118 12 [3,1,0,10,0,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81567 : Forces 14 118 12 [3,1,11,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81568 : Forces 14 118 12 [3,1,0,10,11,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step129707 : Forces 14 118 13 [3,1,0,10,0,8,11,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129708 : Forces 14 118 13 [3,1,12,10,0,8,11,6,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step129709 : Forces 14 118 13 [3,1,0,10,12,8,11,6,9,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e34618828c2)] ?_
  decide +kernel

theorem step129710 : Forces 14 118 13 [3,1,0,10,0,8,11,6,9,12,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0xd9ab50d5a46ad02d6726414834618830c2),(228,p 0x366ad42d692239482c518820c2),(909,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129711 : Forces 14 118 13 [3,1,0,10,0,8,11,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81569 : Forces 14 118 12 [3,1,0,10,0,8,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129708⟩, True.intro⟩, step129709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129710⟩, step129711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81570 : Forces 14 118 12 [3,1,0,10,0,8,0,6,9,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step129712 : Forces 14 118 13 [3,1,0,10,0,8,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129713 : Forces 14 118 13 [3,1,12,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129714 : Forces 14 118 13 [3,1,0,10,12,8,0,6,9,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step129715 : Forces 14 118 13 [3,1,0,10,0,8,12,6,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129716 : Forces 14 118 13 [3,1,0,10,0,8,0,6,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81571 : Forces 14 118 12 [3,1,0,10,0,8,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step129712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129713⟩, True.intro⟩, step129714⟩, True.intro⟩, step129715⟩, True.intro⟩, True.intro⟩, step129716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42697 : Forces 14 118 11 [3,1,0,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81567⟩, True.intro⟩, step81568⟩, True.intro⟩, step81569⟩, True.intro⟩, True.intro⟩, step81570⟩, step81571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42698 : Forces 14 118 11 [3,1,0,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step42699 : Forces 14 118 11 [3,1,0,0,0,8,10,6,9,0,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1b6cb524529044d24418820c2),(834,p 0x1b64a524529044d24418820c2)] ?_
  decide +kernel

theorem step42700 : Forces 14 118 11 [3,1,0,0,0,8,0,6,9,10,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42701 : Forces 14 118 11 [3,1,0,0,0,8,0,6,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step22572 : Forces 14 118 10 [3,1,0,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42696⟩, step42697⟩, step42698⟩, True.intro⟩, step42699⟩, True.intro⟩, True.intro⟩, step42700⟩, step42701⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
