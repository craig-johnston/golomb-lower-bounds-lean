import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40040 : Forces 14 118 11 [1,7,0,0,6,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step76673 : Forces 14 118 12 [1,7,10,0,6,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76674 : Forces 14 118 12 [1,7,10,11,6,0,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step76675 : Forces 14 118 12 [1,7,10,0,6,11,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step124584 : Forces 14 118 13 [1,7,10,0,6,0,11,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124585 : Forces 14 118 13 [1,7,10,12,6,0,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step124586 : Forces 14 118 13 [1,7,10,0,6,12,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step124587 : Forces 14 118 13 [1,7,10,0,6,0,11,4,12,9,0,3,2] [] Required := by
  refine priced 10001 [(500,p 0xd9ab50d5a46ad054931478c41852082902),(167,p 0xd9ab50d5a45ad04c831468a41852082902),(333,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step124588 : Forces 14 118 13 [1,7,10,0,6,0,11,4,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76676 : Forces 14 118 12 [1,7,10,0,6,0,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124585⟩, True.intro⟩, step124586⟩, True.intro⟩, True.intro⟩, step124587⟩, True.intro⟩, step124588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76677 : Forces 14 118 12 [1,7,10,0,6,0,0,4,11,9,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step76678 : Forces 14 118 12 [1,7,10,0,6,0,0,4,0,9,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f18c5162106)] ?_
  decide +kernel

theorem step40041 : Forces 14 118 11 [1,7,10,0,6,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76674⟩, True.intro⟩, step76675⟩, step76676⟩, True.intro⟩, step76677⟩, True.intro⟩, step76678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40042 : Forces 14 118 11 [1,7,0,10,6,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10000 [(377,p 0x6cd5a8d9a94154c8314418834518828c2),(189,p 0x6cd5a8d9894154c8314418834518828c2),(189,p 0x6cd5a8a94941344831431882c518828c2),(188,p 0x6cd5a8a94941344831431882c418820c2),(189,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step76679 : Forces 14 118 12 [1,7,0,0,6,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124589 : Forces 14 118 13 [1,7,11,0,6,10,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124590 : Forces 14 118 13 [1,7,11,12,6,10,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step124591 : Forces 14 118 13 [1,7,11,0,6,10,12,4,0,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step124592 : Forces 14 118 13 [1,7,11,0,6,10,0,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step124593 : Forces 14 118 13 [1,7,11,0,6,10,0,4,0,9,12,3,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce6162106)] ?_
  decide +kernel

theorem step76680 : Forces 14 118 12 [1,7,11,0,6,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124590⟩, True.intro⟩, True.intro⟩, step124591⟩, True.intro⟩, step124592⟩, True.intro⟩, step124593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76681 : Forces 14 118 12 [1,7,0,11,6,10,0,4,0,9,0,3,2] [] Required := by
  refine priced 9998 [(583,p 0x366ad46cd4a0a92730939441c834618830c2),(334,p 0x1b356a2a525044839841ca2c418820c2),(166,p 0x1b356a2a4a5044839841ca24318818c2)] ?_
  decide +kernel

theorem step76682 : Forces 14 118 12 [1,7,0,0,6,10,11,4,0,9,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(445,p 0xd9ab515292812938d2c418820c2),(555,p 0xd9ab515292812938d24318818c2)] ?_
  decide +kernel

theorem step76683 : Forces 14 118 12 [1,7,0,0,6,10,0,4,11,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step76684 : Forces 14 118 12 [1,7,0,0,6,10,0,4,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step40043 : Forces 14 118 11 [1,7,0,0,6,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76680⟩, step76681⟩, True.intro⟩, True.intro⟩, step76682⟩, True.intro⟩, step76683⟩, True.intro⟩, step76684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76685 : Forces 14 118 12 [1,7,0,0,6,0,10,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124594 : Forces 14 118 13 [1,7,11,0,6,0,10,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124595 : Forces 14 118 13 [1,7,11,12,6,0,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step124596 : Forces 14 118 13 [1,7,11,0,6,12,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124597 : Forces 14 118 13 [1,7,11,0,6,0,10,4,12,9,0,3,2] [] Required := by
  refine priced 10001 [(500,p 0xd9ab50d5a46ad054931478c41852082902),(167,p 0xd9ab50d5a45ad04c831468a41852082902),(333,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step124598 : Forces 14 118 13 [1,7,11,0,6,0,10,4,0,9,12,3,2] [] Required := by
  refine priced 3 [(1,p 0xa92940f18c5162106)] ?_
  decide +kernel

theorem step76686 : Forces 14 118 12 [1,7,11,0,6,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124595⟩, True.intro⟩, step124596⟩, True.intro⟩, True.intro⟩, step124597⟩, True.intro⟩, step124598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76687 : Forces 14 118 12 [1,7,0,11,6,0,10,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad46cd4a0524e4c8314418834518828c2),(233,p 0x366ad45ca4a0524e44831431882c518828c2),(465,p 0x366ad454a4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step124599 : Forces 14 118 13 [1,7,0,0,6,11,10,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step156589 : Forces 14 118 14 [1,7,12,0,6,11,10,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156590 : Forces 14 118 14 [1,7,12,13,6,11,10,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step156591 : Forces 14 118 14 [1,7,12,0,6,11,10,4,13,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step156592 : Forces 14 118 14 [1,7,12,0,6,11,10,4,0,9,13,3,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step124600 : Forces 14 118 13 [1,7,12,0,6,11,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156591⟩, True.intro⟩, step156592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124601 : Forces 14 118 13 [1,7,0,12,6,11,10,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0xd9ab51b352814938a4984a4a34518828c2),(476,p 0x366ad454a4a0524e2c418820c2),(715,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step124602 : Forces 14 118 13 [1,7,0,0,6,11,10,4,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step124603 : Forces 14 118 13 [1,7,0,0,6,11,10,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76688 : Forces 14 118 12 [1,7,0,0,6,11,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124600⟩, step124601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124602⟩, True.intro⟩, step124603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76689 : Forces 14 118 12 [1,7,0,0,6,0,10,4,11,9,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76690 : Forces 14 118 12 [1,7,0,0,6,0,10,4,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step40044 : Forces 14 118 11 [1,7,0,0,6,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76686⟩, step76687⟩, True.intro⟩, step76688⟩, True.intro⟩, True.intro⟩, step76689⟩, True.intro⟩, step76690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40045 : Forces 14 118 11 [1,7,0,0,6,0,0,4,10,9,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40046 : Forces 14 118 11 [1,7,0,0,6,0,0,4,0,9,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21442 : Forces 14 118 10 [1,7,0,0,6,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step40040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40041⟩, step40042⟩, True.intro⟩, step40043⟩, step40044⟩, True.intro⟩, step40045⟩, True.intro⟩, step40046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40047 : Forces 14 118 11 [1,7,0,0,6,0,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step40048 : Forces 14 118 11 [1,7,10,0,6,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5044d18c5162106),(1666,p 0x2e99294113463142908),(1667,p 0x2a99294113463142108)] ?_
  decide +kernel

theorem step76691 : Forces 14 118 12 [1,7,0,10,6,0,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step76692 : Forces 14 118 12 [1,7,11,10,6,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(517,p 0x6db2d282a99062873103186),(62,p 0x36b9494134483143988),(445,p 0x36b9494134473143188),(27,p 0x36b9294133c73143188),(10,p 0x3299294113c63143188),(99,p 0x174c94a089e318a),(275,p 0x154c94a089e318a),(89,p 0x154c94a089a318a),(10,p 0x15252922318c),(179,p 0x25291e318c)] ?_
  decide +kernel

theorem step76693 : Forces 14 118 12 [1,7,0,10,6,11,0,4,0,0,9,3,2] [] Required := by
  refine priced 9998 [(714,p 0x1b6cd4a0992730839441c834618830c2),(1429,p 0xa92948839c18c6)] ?_
  decide +kernel

theorem step76694 : Forces 14 118 12 [1,7,0,10,6,0,11,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step76695 : Forces 14 118 12 [1,7,0,10,6,0,0,4,11,0,9,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step76696 : Forces 14 118 12 [1,7,0,10,6,0,0,4,0,11,9,3,2] [] Required := by
  refine priced 10004 [(455,p 0xd9a94154c8314418834518828c2),(1363,p 0x5494a089e318a24318818c2),(909,p 0x1e318c)] ?_
  decide +kernel

theorem step40049 : Forces 14 118 11 [1,7,0,10,6,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76692⟩, True.intro⟩, True.intro⟩, step76693⟩, step76694⟩, True.intro⟩, step76695⟩, step76696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76697 : Forces 14 118 12 [1,7,0,0,6,10,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76698 : Forces 14 118 12 [1,7,11,0,6,10,0,4,0,0,9,3,2] [] Required := by
  refine priced 10001 [(667,p 0x3299294111ce6162106),(666,p 0xca64a5020e7162106),(1334,p 0x32992940839c2908),(1333,p 0x2a992940839c2908),(667,p 0x2a992940839c2108)] ?_
  decide +kernel

theorem step76699 : Forces 14 118 12 [1,7,0,11,6,10,0,4,0,0,9,3,2] [] Required := by
  refine priced 9998 [(714,p 0x1b6cd4a0992730839441c834618830c2),(1429,p 0xa92948839c18c6)] ?_
  decide +kernel

theorem step76700 : Forces 14 118 12 [1,7,0,0,6,10,11,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6d5292812938d24418820c2),(1053,p 0x6d5252812938d24318818c2),(526,p 0x2a992940b1c318818c2),(527,p 0x55325281618c6),(526,p 0x55325281218c6)] ?_
  decide +kernel

theorem step76701 : Forces 14 118 12 [1,7,0,0,6,10,0,4,11,0,9,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step76702 : Forces 14 118 12 [1,7,0,0,6,10,0,4,0,11,9,3,2] [] Required := by
  refine priced 9999 [(294,p 0xd9a941524e610729134618830c2),(294,p 0xd9a941524e610729134518828c2),(1177,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step40050 : Forces 14 118 11 [1,7,0,0,6,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76698⟩, step76699⟩, True.intro⟩, True.intro⟩, step76700⟩, True.intro⟩, step76701⟩, step76702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40051 : Forces 14 118 11 [1,7,0,0,6,0,10,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step40052 : Forces 14 118 11 [1,7,0,0,6,0,0,4,10,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40053 : Forces 14 118 11 [1,7,0,0,6,0,0,4,0,10,9,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21443 : Forces 14 118 10 [1,7,0,0,6,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step40047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40048⟩, step40049⟩, True.intro⟩, step40050⟩, step40051⟩, True.intro⟩, step40052⟩, step40053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11471 : Forces 14 118 9 [1,0,7,0,6,0,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40054 : Forces 14 118 11 [1,8,7,0,6,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step40055 : Forces 14 118 11 [1,8,7,10,6,0,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step40056 : Forces 14 118 11 [1,8,7,0,6,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step76703 : Forces 14 118 12 [1,8,7,0,6,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step76704 : Forces 14 118 12 [1,8,7,11,6,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step124604 : Forces 14 118 13 [1,8,7,0,6,11,10,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814938949878c41852082902),(2,p 0xdb6a94940949c68841842082102),(2,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step124605 : Forces 14 118 13 [1,8,7,12,6,11,10,4,0,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step124606 : Forces 14 118 13 [1,8,7,0,6,11,10,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step156593 : Forces 14 118 14 [1,8,7,0,6,11,10,4,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156594 : Forces 14 118 14 [1,8,7,13,6,11,10,4,0,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step156595 : Forces 14 118 14 [1,8,7,0,6,11,10,4,13,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step156596 : Forces 14 118 14 [1,8,7,0,6,11,10,4,0,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step124607 : Forces 14 118 13 [1,8,7,0,6,11,10,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step156593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156595⟩, True.intro⟩, step156596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124608 : Forces 14 118 13 [1,8,7,0,6,11,10,4,0,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76705 : Forces 14 118 12 [1,8,7,0,6,11,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124606⟩, step124607⟩, step124608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76706 : Forces 14 118 12 [1,8,7,0,6,0,10,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step124609 : Forces 14 118 13 [1,8,7,0,6,0,10,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124610 : Forces 14 118 13 [1,8,7,12,6,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step156597 : Forces 14 118 14 [1,8,7,0,6,12,10,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156598 : Forces 14 118 14 [1,8,7,13,6,12,10,4,0,11,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step156599 : Forces 14 118 14 [1,8,7,0,6,12,10,4,13,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step156600 : Forces 14 118 14 [1,8,7,0,6,12,10,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step124611 : Forces 14 118 13 [1,8,7,0,6,12,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156599⟩, True.intro⟩, step156600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124612 : Forces 14 118 13 [1,8,7,0,6,0,10,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124613 : Forces 14 118 13 [1,8,7,0,6,0,10,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step76707 : Forces 14 118 12 [1,8,7,0,6,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124610⟩, True.intro⟩, step124611⟩, True.intro⟩, True.intro⟩, step124612⟩, True.intro⟩, step124613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76708 : Forces 14 118 12 [1,8,7,0,6,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40057 : Forces 14 118 11 [1,8,7,0,6,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76704⟩, True.intro⟩, step76705⟩, True.intro⟩, True.intro⟩, step76706⟩, step76707⟩, step76708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76709 : Forces 14 118 12 [1,8,7,0,6,0,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step76710 : Forces 14 118 12 [1,8,7,11,6,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step76711 : Forces 14 118 12 [1,8,7,0,6,11,0,4,10,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939488c41862083102),(666,p 0xd94a50839c2108)] ?_
  decide +kernel

theorem step76712 : Forces 14 118 12 [1,8,7,0,6,0,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76713 : Forces 14 118 12 [1,8,7,0,6,0,0,4,10,11,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step76714 : Forces 14 118 12 [1,8,7,0,6,0,0,4,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40058 : Forces 14 118 11 [1,8,7,0,6,0,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76710⟩, True.intro⟩, step76711⟩, step76712⟩, True.intro⟩, True.intro⟩, step76713⟩, step76714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76715 : Forces 14 118 12 [1,8,7,0,6,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76716 : Forces 14 118 12 [1,8,7,11,6,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step124614 : Forces 14 118 13 [1,8,7,0,6,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124615 : Forces 14 118 13 [1,8,7,12,6,11,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124616 : Forces 14 118 13 [1,8,7,0,6,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124617 : Forces 14 118 13 [1,8,7,0,6,11,0,4,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124618 : Forces 14 118 13 [1,8,7,0,6,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76717 : Forces 14 118 12 [1,8,7,0,6,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124615⟩, True.intro⟩, True.intro⟩, step124616⟩, True.intro⟩, step124617⟩, True.intro⟩, step124618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76718 : Forces 14 118 12 [1,8,7,0,6,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76719 : Forces 14 118 12 [1,8,7,0,6,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76720 : Forces 14 118 12 [1,8,7,0,6,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40059 : Forces 14 118 11 [1,8,7,0,6,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76716⟩, True.intro⟩, step76717⟩, step76718⟩, True.intro⟩, step76719⟩, True.intro⟩, step76720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40060 : Forces 14 118 11 [1,8,7,0,6,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21444 : Forces 14 118 10 [1,8,7,0,6,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40055⟩, True.intro⟩, step40056⟩, step40057⟩, True.intro⟩, step40058⟩, step40059⟩, step40060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11472 : Forces 14 118 9 [1,8,7,0,6,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21444
  decide +kernel

theorem step11473 : Forces 14 118 9 [1,0,7,8,6,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21445 : Forces 14 118 10 [1,0,7,0,6,8,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76721 : Forces 14 118 12 [1,9,7,0,6,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76722 : Forces 14 118 12 [1,9,7,11,6,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step76723 : Forces 14 118 12 [1,9,7,0,6,8,11,4,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb6a94940949c68a41842082102),(1,p 0x6554c94a02108),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step76724 : Forces 14 118 12 [1,9,7,0,6,8,0,4,11,0,0,3,2] [] Required := by
  refine priced 10001 [(103,p 0x36d9aa48d520a94730a39488e41862083102),(461,p 0x36d9aa48d520a92730939488c41862083102),(154,p 0x36d9aa48d520a92730939468c41852082902),(461,p 0x3652944473982108)] ?_
  decide +kernel

theorem step124619 : Forces 14 118 13 [1,9,7,0,6,8,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124620 : Forces 14 118 13 [1,9,7,12,6,8,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124621 : Forces 14 118 13 [1,9,7,0,6,8,12,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124622 : Forces 14 118 13 [1,9,7,0,6,8,0,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124623 : Forces 14 118 13 [1,9,7,0,6,8,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76725 : Forces 14 118 12 [1,9,7,0,6,8,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124620⟩, True.intro⟩, True.intro⟩, step124621⟩, True.intro⟩, step124622⟩, True.intro⟩, step124623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76726 : Forces 14 118 12 [1,9,7,0,6,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40061 : Forces 14 118 11 [1,9,7,0,6,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76722⟩, True.intro⟩, True.intro⟩, step76723⟩, True.intro⟩, step76724⟩, step76725⟩, step76726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21446 : Forces 14 118 10 [1,9,7,0,6,8,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40061
  decide +kernel

theorem step21447 : Forces 14 118 10 [1,0,7,9,6,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21448 : Forces 14 118 10 [1,0,7,0,6,8,9,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21449 : Forces 14 118 10 [1,0,7,0,6,8,0,4,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step21450 : Forces 14 118 10 [1,0,7,0,6,8,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21451 : Forces 14 118 10 [1,0,7,0,6,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step11474 : Forces 14 118 9 [1,0,7,0,6,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21446⟩, True.intro⟩, step21447⟩, True.intro⟩, True.intro⟩, step21448⟩, True.intro⟩, step21449⟩, step21450⟩, step21451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21452 : Forces 14 118 10 [1,0,7,0,6,0,8,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76727 : Forces 14 118 12 [1,9,7,0,6,0,8,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step76728 : Forces 14 118 12 [1,9,7,11,6,0,8,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step76729 : Forces 14 118 12 [1,9,7,0,6,11,8,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step156601 : Forces 14 118 14 [1,9,7,0,6,0,8,4,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step156602 : Forces 14 118 14 [1,9,7,13,6,0,8,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step156603 : Forces 14 118 14 [1,9,7,0,6,13,8,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0xdb66a92314814a38a51888e41862083102),(1739,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step156604 : Forces 14 118 14 [1,9,7,0,6,0,8,4,11,13,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444831458a41842082102)] ?_
  decide +kernel

theorem step156605 : Forces 14 118 14 [1,9,7,0,6,0,8,4,11,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124624 : Forces 14 118 13 [1,9,7,0,6,0,8,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step156601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156602⟩, True.intro⟩, step156603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156604⟩, step156605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76730 : Forces 14 118 12 [1,9,7,0,6,0,8,4,11,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124624
  decide +kernel

theorem step76731 : Forces 14 118 12 [1,9,7,0,6,0,8,4,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step76732 : Forces 14 118 12 [1,9,7,0,6,0,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40062 : Forces 14 118 11 [1,9,7,0,6,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76728⟩, True.intro⟩, step76729⟩, True.intro⟩, True.intro⟩, step76730⟩, step76731⟩, step76732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21453 : Forces 14 118 10 [1,9,7,0,6,0,8,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40062
  decide +kernel

theorem step21454 : Forces 14 118 10 [1,0,7,9,6,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21455 : Forces 14 118 10 [1,0,7,0,6,9,8,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21456 : Forces 14 118 10 [1,0,7,0,6,0,8,4,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21457 : Forces 14 118 10 [1,0,7,0,6,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21458 : Forces 14 118 10 [1,0,7,0,6,0,8,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step11475 : Forces 14 118 9 [1,0,7,0,6,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21453⟩, True.intro⟩, step21454⟩, True.intro⟩, step21455⟩, True.intro⟩, True.intro⟩, step21456⟩, step21457⟩, step21458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11476 : Forces 14 118 9 [1,0,7,0,6,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(203,p 0xdb66a9235482aa9262911c831a3082),(67,p 0xdb66a9235482a992629118831a3082),(406,p 0xdb66a9231482a992628d1883162882),(540,p 0x6d529492668c628b10830e1882),(338,p 0x64a52889a318a10840e1882)] ?_
  decide +kernel

theorem step21459 : Forces 14 118 10 [1,0,7,0,6,0,0,4,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76733 : Forces 14 118 12 [1,9,7,0,6,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76734 : Forces 14 118 12 [1,9,7,11,6,0,0,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step76735 : Forces 14 118 12 [1,9,7,0,6,11,0,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step124625 : Forces 14 118 13 [1,9,7,0,6,0,11,4,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124626 : Forces 14 118 13 [1,9,7,12,6,0,11,4,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step124627 : Forces 14 118 13 [1,9,7,0,6,12,11,4,0,8,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x1b356a366a502d2714930a49488e41862083102),(6,p 0x6cd5a8a94940a49c68a41842082102),(4,p 0x1b356a2a52502527162906)] ?_
  decide +kernel

theorem step124628 : Forces 14 118 13 [1,9,7,0,6,0,11,4,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124629 : Forces 14 118 13 [1,9,7,0,6,0,11,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76736 : Forces 14 118 12 [1,9,7,0,6,0,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step124625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124626⟩, True.intro⟩, step124627⟩, True.intro⟩, True.intro⟩, step124628⟩, True.intro⟩, step124629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76737 : Forces 14 118 12 [1,9,7,0,6,0,0,4,11,8,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step76738 : Forces 14 118 12 [1,9,7,0,6,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40063 : Forces 14 118 11 [1,9,7,0,6,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76734⟩, True.intro⟩, step76735⟩, step76736⟩, True.intro⟩, step76737⟩, True.intro⟩, step76738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21460 : Forces 14 118 10 [1,9,7,0,6,0,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40063
  decide +kernel

theorem step21461 : Forces 14 118 10 [1,0,7,9,6,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21462 : Forces 14 118 10 [1,0,7,0,6,9,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21463 : Forces 14 118 10 [1,0,7,0,6,0,9,4,0,8,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21464 : Forces 14 118 10 [1,0,7,0,6,0,0,4,9,8,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step21465 : Forces 14 118 10 [1,0,7,0,6,0,0,4,0,8,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11477 : Forces 14 118 9 [1,0,7,0,6,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step21459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21460⟩, True.intro⟩, step21461⟩, True.intro⟩, step21462⟩, step21463⟩, True.intro⟩, step21464⟩, True.intro⟩, step21465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11478 : Forces 14 118 9 [1,0,7,0,6,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10001 [(458,p 0x6db35282a992628f1883162882),(35,p 0x6db2d2826890628d1483162882),(246,p 0x6d525282278e628b14830e1882),(1198,p 0x5d325282278c628b10830e1882),(70,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step4849 : Forces 14 118 8 [1,0,7,0,6,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11472⟩, True.intro⟩, step11473⟩, True.intro⟩, step11474⟩, step11475⟩, True.intro⟩, step11476⟩, step11477⟩, step11478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4850 : Forces 14 118 8 [1,0,0,7,6,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(596,p 0x1b6db35282a99062883106962882),(92,p 0x1b6d729282699062883106962882),(138,p 0x1b6d529282689062883106962882),(91,p 0x1b6d529282689062883105962882),(230,p 0x36aa64a5044631848e1882),(137,p 0x2d6b0a1082)] ?_
  decide +kernel

end Pure14L118
