import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5706 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5707 : Forces 15 137 11 [1,3,10,0,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step13060 : Forces 15 137 12 [1,3,0,10,9,0,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac9694154c8314398834518828c2),(2,p 0xeaeb949413447314318824418820c2),(2,p 0x5d55494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step13061 : Forces 15 137 12 [1,3,11,10,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step13062 : Forces 15 137 12 [1,3,0,10,9,11,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 9997 [(278,p 0x75d74c4a0a92730939441c834618830c2),(555,p 0x75d64b4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step13063 : Forces 15 137 12 [1,3,0,10,9,0,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 40 [(3,p 0x75d5cb4a0524e4c831441882c518828c2),(1,p 0x75954a4a04a4e44731431882c518828c2),(4,p 0xbaa992940631818c6)] ?_
  decide +kernel

theorem step23520 : Forces 15 137 13 [1,3,0,10,9,0,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23521 : Forces 15 137 13 [1,3,12,10,9,0,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36805 : Forces 15 137 15 [1,3,0,10,9,12,0,6,11,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36806 : Forces 15 137 15 [1,3,14,10,9,12,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step36807 : Forces 15 137 15 [1,3,0,10,9,12,14,6,11,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step36808 : Forces 15 137 15 [1,3,0,10,9,12,0,6,11,14,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36809 : Forces 15 137 15 [1,3,0,10,9,12,0,6,11,0,14,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9ca48c520a92730939441c834618830c2),(833,p 0x2e529229482641cc24418820c2),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step31966 : Forces 15 137 14 [1,3,0,10,9,12,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36807⟩, True.intro⟩, True.intro⟩, step36808⟩, step36809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23522 : Forces 15 137 13 [1,3,0,10,9,12,0,6,11,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31966
  decide +kernel

theorem step23523 : Forces 15 137 13 [1,3,0,10,9,0,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50631818c6)] ?_
  decide +kernel

theorem step36810 : Forces 15 137 15 [1,3,0,10,9,0,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step36811 : Forces 15 137 15 [1,3,14,10,9,0,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step36812 : Forces 15 137 15 [1,3,0,10,9,14,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step36813 : Forces 15 137 15 [1,3,0,10,9,0,14,6,11,12,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad04c831439882c518828c2),(834,p 0xb5ac318c1c318818c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step36814 : Forces 15 137 15 [1,3,0,10,9,0,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31967 : Forces 15 137 14 [1,3,0,10,9,0,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36811⟩, True.intro⟩, True.intro⟩, step36812⟩, step36813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23524 : Forces 15 137 13 [1,3,0,10,9,0,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31967
  decide +kernel

theorem step23525 : Forces 15 137 13 [1,3,0,10,9,0,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d2d4916a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step13064 : Forces 15 137 12 [1,3,0,10,9,0,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23521⟩, True.intro⟩, True.intro⟩, step23522⟩, step23523⟩, True.intro⟩, True.intro⟩, step23524⟩, step23525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23526 : Forces 15 137 13 [1,3,0,10,9,0,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23527 : Forces 15 137 13 [1,3,12,10,9,0,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36815 : Forces 15 137 15 [1,3,0,10,9,12,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36816 : Forces 15 137 15 [1,3,14,10,9,12,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36817 : Forces 15 137 15 [1,3,0,10,9,12,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step36818 : Forces 15 137 15 [1,3,0,10,9,12,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36819 : Forces 15 137 15 [1,3,0,10,9,12,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0a92730839439c834518828c2),(2,p 0x2e52504c839839ca24418820c2),(2,p 0x1525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31968 : Forces 15 137 14 [1,3,0,10,9,12,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36817⟩, True.intro⟩, step36818⟩, True.intro⟩, step36819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23528 : Forces 15 137 13 [1,3,0,10,9,12,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31968
  decide +kernel

theorem step23529 : Forces 15 137 13 [1,3,0,10,9,0,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step36820 : Forces 15 137 15 [1,3,0,10,9,0,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step36821 : Forces 15 137 15 [1,3,14,10,9,0,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step36822 : Forces 15 137 15 [1,3,0,10,9,14,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step36823 : Forces 15 137 15 [1,3,0,10,9,0,14,6,12,11,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad04c831439882c518828c2),(834,p 0xb5ac318c1c318818c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step36824 : Forces 15 137 15 [1,3,0,10,9,0,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31969 : Forces 15 137 14 [1,3,0,10,9,0,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36821⟩, True.intro⟩, True.intro⟩, step36822⟩, step36823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23530 : Forces 15 137 13 [1,3,0,10,9,0,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31969
  decide +kernel

theorem step23531 : Forces 15 137 13 [1,3,0,10,9,0,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step13065 : Forces 15 137 12 [1,3,0,10,9,0,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23527⟩, True.intro⟩, True.intro⟩, step23528⟩, step23529⟩, True.intro⟩, step23530⟩, True.intro⟩, step23531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13066 : Forces 15 137 12 [1,3,0,10,9,0,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step5708 : Forces 15 137 11 [1,3,0,10,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13061⟩, True.intro⟩, True.intro⟩, step13062⟩, step13063⟩, True.intro⟩, step13064⟩, step13065⟩, step13066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13067 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step13068 : Forces 15 137 12 [1,3,11,0,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step13069 : Forces 15 137 12 [1,3,0,11,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 9997 [(278,p 0x75d74c4a0a92730939441c834618830c2),(555,p 0x75d64b4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step13070 : Forces 15 137 12 [1,3,0,0,9,10,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x3aeae5250292712930f2c518828c2),(2,p 0x1d5d5292812938d24318818c2),(1,p 0xbaa992940b1c318818c2)] ?_
  decide +kernel

theorem step23532 : Forces 15 137 13 [1,3,0,0,9,10,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23533 : Forces 15 137 13 [1,3,12,0,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36825 : Forces 15 137 15 [1,3,0,12,9,10,0,6,11,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36826 : Forces 15 137 15 [1,3,14,12,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step36827 : Forces 15 137 15 [1,3,0,12,9,10,14,6,11,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step36828 : Forces 15 137 15 [1,3,0,12,9,10,0,6,11,14,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36829 : Forces 15 137 15 [1,3,0,12,9,10,0,6,11,0,14,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step31970 : Forces 15 137 14 [1,3,0,12,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36827⟩, True.intro⟩, True.intro⟩, step36828⟩, step36829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23534 : Forces 15 137 13 [1,3,0,12,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31970
  decide +kernel

theorem step23535 : Forces 15 137 13 [1,3,0,0,9,10,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(228,p 0x3ae9ca48e5205a8e294614a29334618830c2),(868,p 0x757294914a40d24418820c2),(137,p 0x757294914a40b1c318818c2),(548,p 0x655294914a40b1c318818c2)] ?_
  decide +kernel

theorem step23536 : Forces 15 137 13 [1,3,0,0,9,10,0,6,11,12,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(666,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step23537 : Forces 15 137 13 [1,3,0,0,9,10,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1d394918a41524e612729134618830c2),(1111,p 0x54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step13071 : Forces 15 137 12 [1,3,0,0,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23533⟩, step23534⟩, True.intro⟩, True.intro⟩, step23535⟩, True.intro⟩, True.intro⟩, step23536⟩, step23537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23538 : Forces 15 137 13 [1,3,0,0,9,10,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23539 : Forces 15 137 13 [1,3,12,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36830 : Forces 15 137 15 [1,3,0,12,9,10,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36831 : Forces 15 137 15 [1,3,14,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36832 : Forces 15 137 15 [1,3,0,12,9,10,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step36833 : Forces 15 137 15 [1,3,0,12,9,10,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36834 : Forces 15 137 15 [1,3,0,12,9,10,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0a92730839439c834518828c2),(2,p 0x2e52504c839839ca24418820c2),(2,p 0x1525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31971 : Forces 15 137 14 [1,3,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36832⟩, True.intro⟩, step36833⟩, True.intro⟩, step36834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23540 : Forces 15 137 13 [1,3,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31971
  decide +kernel

theorem step36835 : Forces 15 137 15 [1,3,0,0,9,10,12,6,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36836 : Forces 15 137 15 [1,3,14,0,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step36837 : Forces 15 137 15 [1,3,0,14,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step36838 : Forces 15 137 15 [1,3,0,0,9,10,12,6,14,11,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step36839 : Forces 15 137 15 [1,3,0,0,9,10,12,6,0,11,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step31972 : Forces 15 137 14 [1,3,0,0,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36836⟩, step36837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36838⟩, True.intro⟩, step36839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23541 : Forces 15 137 13 [1,3,0,0,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31972
  decide +kernel

theorem step36840 : Forces 15 137 15 [1,3,0,0,9,10,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e610728f34518828c2),(2,p 0x1d2d6a16b49320e60e728d24418820c2),(2,p 0xb5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step36841 : Forces 15 137 15 [1,3,14,0,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step36842 : Forces 15 137 15 [1,3,0,14,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step36843 : Forces 15 137 15 [1,3,0,0,9,10,14,6,12,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41134618830c2),(666,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step36844 : Forces 15 137 15 [1,3,0,0,9,10,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step31973 : Forces 15 137 14 [1,3,0,0,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36841⟩, step36842⟩, True.intro⟩, True.intro⟩, step36843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23542 : Forces 15 137 13 [1,3,0,0,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31973
  decide +kernel

theorem step23543 : Forces 15 137 13 [1,3,0,0,9,10,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step13072 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23539⟩, step23540⟩, True.intro⟩, True.intro⟩, step23541⟩, True.intro⟩, step23542⟩, True.intro⟩, step23543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13073 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step5709 : Forces 15 137 11 [1,3,0,0,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13068⟩, step13069⟩, True.intro⟩, True.intro⟩, step13070⟩, True.intro⟩, step13071⟩, step13072⟩, step13073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13074 : Forces 15 137 12 [1,3,0,0,9,0,10,6,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96940a49c990628f34518828c2),(2,p 0xeaeb94940949c88e628d24418820c2),(2,p 0x5d55494a078c62891c318818c2)] ?_
  decide +kernel

theorem step13075 : Forces 15 137 12 [1,3,11,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step13076 : Forces 15 137 12 [1,3,0,11,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 40 [(3,p 0x75d5cb4a0524e4c831441882c518828c2),(1,p 0x75954a4a04a4e44731431882c518828c2),(4,p 0xbaa992940631818c6)] ?_
  decide +kernel

theorem step13077 : Forces 15 137 12 [1,3,0,0,9,11,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x3aeae5250292712930f2c518828c2),(2,p 0x1d5d5292812938d24318818c2),(1,p 0xbaa992940b1c318818c2)] ?_
  decide +kernel

theorem step13078 : Forces 15 137 12 [1,3,0,0,9,0,10,6,11,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e529418c61218c6)] ?_
  decide +kernel

theorem step23544 : Forces 15 137 13 [1,3,0,0,9,0,10,6,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step23545 : Forces 15 137 13 [1,3,12,0,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23546 : Forces 15 137 13 [1,3,0,12,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step23547 : Forces 15 137 13 [1,3,0,0,9,12,10,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1d396a2e5250292712930f2c518828c2),(556,p 0xd96b515292812938b1c318818c2),(278,p 0xb5ac992940b1c318818c2)] ?_
  decide +kernel

theorem step23548 : Forces 15 137 13 [1,3,0,0,9,0,10,6,12,11,0,8,5,2] [] Required := by
  refine priced 9996 [(128,p 0x1d396a18b48b5a0a92628f2c518828c2),(257,p 0x1d396a18b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628d2c518828c2),(641,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step23549 : Forces 15 137 13 [1,3,0,0,9,0,10,6,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step13079 : Forces 15 137 12 [1,3,0,0,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step23544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23545⟩, step23546⟩, True.intro⟩, step23547⟩, True.intro⟩, True.intro⟩, step23548⟩, True.intro⟩, step23549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13080 : Forces 15 137 12 [1,3,0,0,9,0,10,6,0,0,11,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x36b94940949c890628d2c418820c2),(1,p 0x2ea92940949c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5710 : Forces 15 137 11 [1,3,0,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13075⟩, step13076⟩, True.intro⟩, step13077⟩, True.intro⟩, True.intro⟩, step13078⟩, step13079⟩, step13080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13081 : Forces 15 137 12 [1,3,0,0,9,0,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step13082 : Forces 15 137 12 [1,3,11,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23550 : Forces 15 137 13 [1,3,0,11,9,0,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23551 : Forces 15 137 13 [1,3,12,11,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36845 : Forces 15 137 15 [1,3,0,11,9,12,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36846 : Forces 15 137 15 [1,3,14,11,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c8),(2,p 0x1d5cb52452904c839839ca),(2,p 0x5d529492239cc)] ?_
  decide +kernel

theorem step36847 : Forces 15 137 15 [1,3,0,11,9,12,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step36848 : Forces 15 137 15 [1,3,0,11,9,12,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step36849 : Forces 15 137 15 [1,3,0,11,9,12,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9ca48c520a92730939441c834618830c2),(833,p 0x2e529229482641cc24418820c2),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step31974 : Forces 15 137 14 [1,3,0,11,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36847⟩, True.intro⟩, True.intro⟩, step36848⟩, step36849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23552 : Forces 15 137 13 [1,3,0,11,9,12,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31974
  decide +kernel

theorem step23553 : Forces 15 137 13 [1,3,0,11,9,0,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50631818c6)] ?_
  decide +kernel

theorem step23554 : Forces 15 137 13 [1,3,0,11,9,0,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(247,p 0x3a72d439691ab415549314418834618830c2),(494,p 0x3a72d4316916b4154c831439882c518828c2),(864,p 0xb5ac89a318a1c318818c2),(123,p 0x1e318c)] ?_
  decide +kernel

theorem step23555 : Forces 15 137 13 [1,3,0,11,9,0,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step13083 : Forces 15 137 12 [1,3,0,11,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23551⟩, True.intro⟩, True.intro⟩, step23552⟩, step23553⟩, True.intro⟩, True.intro⟩, step23554⟩, step23555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23556 : Forces 15 137 13 [1,3,0,0,9,11,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23557 : Forces 15 137 13 [1,3,12,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36850 : Forces 15 137 15 [1,3,0,12,9,11,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step36851 : Forces 15 137 15 [1,3,14,12,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c8),(2,p 0x1d5cb52452904c839839ca),(2,p 0x5d529492239cc)] ?_
  decide +kernel

theorem step36852 : Forces 15 137 15 [1,3,0,12,9,11,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step36853 : Forces 15 137 15 [1,3,0,12,9,11,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x1d396a1cb48d5a0a94730939441c834618830c2),(1,p 0x2d6b2239cc1c318818c2),(2,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step36854 : Forces 15 137 15 [1,3,0,12,9,11,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0xe9ca48c520a92730939441c834618830c2),(1111,p 0xa52841ce1c318818c2),(1111,p 0xa52839ce)] ?_
  decide +kernel

theorem step31975 : Forces 15 137 14 [1,3,0,12,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step36850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36852⟩, True.intro⟩, True.intro⟩, step36853⟩, step36854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23558 : Forces 15 137 13 [1,3,0,12,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31975
  decide +kernel

theorem step23559 : Forces 15 137 13 [1,3,0,0,9,11,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(228,p 0x3ae9ca48e5205a8e294614a29334618830c2),(868,p 0x757294914a40d24418820c2),(137,p 0x757294914a40b1c318818c2),(548,p 0x655294914a40b1c318818c2)] ?_
  decide +kernel

theorem step23560 : Forces 15 137 13 [1,3,0,0,9,11,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10004 [(290,p 0x3a72d439691cb41728e614729134618830c2),(145,p 0x3a72d4396918b41528e612729134618830c2),(145,p 0x3a72d4396918b41528e612728f34618830c2),(1014,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step23561 : Forces 15 137 13 [1,3,0,0,9,11,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13084 : Forces 15 137 12 [1,3,0,0,9,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23557⟩, step23558⟩, True.intro⟩, True.intro⟩, step23559⟩, True.intro⟩, True.intro⟩, step23560⟩, step23561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13085 : Forces 15 137 12 [1,3,0,0,9,0,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e529418c61218c6)] ?_
  decide +kernel

theorem step13086 : Forces 15 137 12 [1,3,0,0,9,0,0,6,10,11,0,8,5,2] [] Required := by
  refine priced 10005 [(253,p 0x74e5a872d239682ea94629334618830c2),(50,p 0x74e5a872d235682aa92629134618830c2),(354,p 0x74e5a862d22d682a990628d2c518828c2),(1060,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13087 : Forces 15 137 12 [1,3,0,0,9,0,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3a729231482a992628f2c518828c2),(277,p 0x1729492678c628b1c318818c2),(1389,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step5711 : Forces 15 137 11 [1,3,0,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13082⟩, step13083⟩, True.intro⟩, step13084⟩, step13085⟩, True.intro⟩, True.intro⟩, step13086⟩, step13087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13088 : Forces 15 137 12 [1,3,0,0,9,0,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step13089 : Forces 15 137 12 [1,3,11,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23562 : Forces 15 137 13 [1,3,0,11,9,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23563 : Forces 15 137 13 [1,3,12,11,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36855 : Forces 15 137 15 [1,3,0,11,9,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36856 : Forces 15 137 15 [1,3,14,11,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36857 : Forces 15 137 15 [1,3,0,11,9,12,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step36858 : Forces 15 137 15 [1,3,0,11,9,12,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step36859 : Forces 15 137 15 [1,3,0,11,9,12,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step31976 : Forces 15 137 14 [1,3,0,11,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36857⟩, True.intro⟩, step36858⟩, True.intro⟩, step36859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23564 : Forces 15 137 13 [1,3,0,11,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31976
  decide +kernel

theorem step23565 : Forces 15 137 13 [1,3,0,11,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step36860 : Forces 15 137 15 [1,3,0,11,9,0,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step36861 : Forces 15 137 15 [1,3,14,11,9,0,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step41232 : Forces 15 137 17 [1,3,0,11,9,14,0,6,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41233 : Forces 15 137 17 [1,3,16,11,9,14,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step41234 : Forces 15 137 17 [1,3,0,11,9,14,16,6,12,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41235 : Forces 15 137 17 [1,3,0,11,9,14,0,6,12,10,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 34 ?_
  decide +kernel

theorem step39507 : Forces 15 137 16 [1,3,0,11,9,14,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36862 : Forces 15 137 15 [1,3,0,11,9,14,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39507
  decide +kernel

theorem step36863 : Forces 15 137 15 [1,3,0,11,9,0,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step36864 : Forces 15 137 15 [1,3,0,11,9,0,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31977 : Forces 15 137 14 [1,3,0,11,9,0,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36861⟩, True.intro⟩, True.intro⟩, step36862⟩, step36863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23566 : Forces 15 137 13 [1,3,0,11,9,0,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31977
  decide +kernel

theorem step23567 : Forces 15 137 13 [1,3,0,11,9,0,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step13090 : Forces 15 137 12 [1,3,0,11,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23563⟩, True.intro⟩, True.intro⟩, step23564⟩, step23565⟩, True.intro⟩, step23566⟩, True.intro⟩, step23567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23568 : Forces 15 137 13 [1,3,0,0,9,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23569 : Forces 15 137 13 [1,3,12,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36865 : Forces 15 137 15 [1,3,0,12,9,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36866 : Forces 15 137 15 [1,3,14,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36867 : Forces 15 137 15 [1,3,0,12,9,11,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step36868 : Forces 15 137 15 [1,3,0,12,9,11,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36869 : Forces 15 137 15 [1,3,0,12,9,11,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step31978 : Forces 15 137 14 [1,3,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36867⟩, True.intro⟩, step36868⟩, True.intro⟩, step36869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23570 : Forces 15 137 13 [1,3,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31978
  decide +kernel

theorem step36870 : Forces 15 137 15 [1,3,0,0,9,11,12,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36871 : Forces 15 137 15 [1,3,14,0,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step36872 : Forces 15 137 15 [1,3,0,14,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step36873 : Forces 15 137 15 [1,3,0,0,9,11,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36874 : Forces 15 137 15 [1,3,0,0,9,11,12,6,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step31979 : Forces 15 137 14 [1,3,0,0,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36871⟩, step36872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36873⟩, True.intro⟩, step36874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23571 : Forces 15 137 13 [1,3,0,0,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31979
  decide +kernel

theorem step23572 : Forces 15 137 13 [1,3,0,0,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 9996 [(286,p 0x3a72d439691cb41728e614729134618830c2),(95,p 0x3a72d439691ab41528e612729134618830c2),(95,p 0x3a72d4396918b41528e612729134618830c2),(95,p 0x3a72d4396918b41528e612728f34618830c2),(1048,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step23573 : Forces 15 137 13 [1,3,0,0,9,11,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13091 : Forces 15 137 12 [1,3,0,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23569⟩, step23570⟩, True.intro⟩, True.intro⟩, step23571⟩, True.intro⟩, step23572⟩, True.intro⟩, step23573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23574 : Forces 15 137 13 [1,3,0,0,9,0,11,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step23575 : Forces 15 137 13 [1,3,12,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step23576 : Forces 15 137 13 [1,3,0,12,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step36875 : Forces 15 137 15 [1,3,0,0,9,12,11,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36876 : Forces 15 137 15 [1,3,14,0,9,12,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step36877 : Forces 15 137 15 [1,3,0,14,9,12,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step41236 : Forces 15 137 17 [1,3,0,0,9,12,11,6,14,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b40f34518828c2),(2,p 0x1d2d6a16b48d24418820c2),(2,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step41237 : Forces 15 137 17 [1,3,16,0,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42492 : Forces 15 137 19 [1,3,0,16,9,12,11,6,14,10,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42493 : Forces 15 137 19 [1,3,18,16,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 43 ?_
  decide +kernel

theorem step42494 : Forces 15 137 19 [1,3,0,16,9,12,11,6,14,10,18,8,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step42285 : Forces 15 137 18 [1,3,0,16,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41238 : Forces 15 137 17 [1,3,0,16,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step42285
  decide +kernel

theorem step41239 : Forces 15 137 17 [1,3,0,0,9,12,11,6,14,10,16,8,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step39508 : Forces 15 137 16 [1,3,0,0,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41237⟩, step41238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36878 : Forces 15 137 15 [1,3,0,0,9,12,11,6,14,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39508
  decide +kernel

theorem step36879 : Forces 15 137 15 [1,3,0,0,9,12,11,6,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step31980 : Forces 15 137 14 [1,3,0,0,9,12,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36876⟩, step36877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36878⟩, True.intro⟩, step36879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23577 : Forces 15 137 13 [1,3,0,0,9,12,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31980
  decide +kernel

theorem step23578 : Forces 15 137 13 [1,3,0,0,9,0,11,6,12,10,0,8,5,2] [] Required := by
  refine priced 9996 [(128,p 0x1d396a18b48b5a0a92628f2c518828c2),(257,p 0x1d396a18b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628d2c518828c2),(641,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step23579 : Forces 15 137 13 [1,3,0,0,9,0,11,6,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step13092 : Forces 15 137 12 [1,3,0,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23575⟩, step23576⟩, True.intro⟩, step23577⟩, True.intro⟩, True.intro⟩, step23578⟩, True.intro⟩, step23579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13093 : Forces 15 137 12 [1,3,0,0,9,0,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 10005 [(253,p 0x74e5a872d239682ea94629334618830c2),(50,p 0x74e5a872d235682aa92629134618830c2),(354,p 0x74e5a862d22d682a990628d2c518828c2),(1060,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13094 : Forces 15 137 12 [1,3,0,0,9,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5712 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step13088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13089⟩, step13090⟩, True.intro⟩, step13091⟩, step13092⟩, True.intro⟩, step13093⟩, True.intro⟩, step13094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5713 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 9998 [(156,p 0x7592d282a992628f34518828c2),(469,p 0x7592d282a990628f34518828c2),(156,p 0x7592d282a990628f2c518828c2),(313,p 0x5d525282278c628b1c318818c2),(156,p 0x55325282278c628b1c318818c2),(312,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2493 : Forces 15 137 10 [1,3,0,0,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step5706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5707⟩, step5708⟩, True.intro⟩, step5709⟩, step5710⟩, True.intro⟩, step5711⟩, step5712⟩, step5713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5714 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5715 : Forces 15 137 11 [1,3,10,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

end Pure15L137
