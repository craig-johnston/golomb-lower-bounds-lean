import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3885 : Forces 15 137 11 [1,3,0,0,0,9,0,5,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3886 : Forces 15 137 11 [1,3,10,0,0,9,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step3887 : Forces 15 137 11 [1,3,0,10,0,9,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 10003 [(417,p 0xebad98941528e626414834618830c2),(416,p 0xeb2a94941320e61e314824418820c2),(417,p 0xeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step8754 : Forces 15 137 12 [1,3,0,0,10,9,0,5,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8755 : Forces 15 137 12 [1,3,11,0,10,9,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8756 : Forces 15 137 12 [1,3,0,11,10,9,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 10001 [(233,p 0x75d6cc4a0a94730939441c834618830c2),(232,p 0x75d6cc4a0a92730939441c834618830c2),(233,p 0x75d64b4a0a92730939441c834618830c2),(232,p 0x3acaa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step8757 : Forces 15 137 12 [1,3,0,0,10,9,11,5,0,0,0,7,6,2] [] Required := by
  refine priced 10004 [(167,p 0x75d64b4a0524e292612929134518828c2),(166,p 0x1d655292812938f2c518828c2),(1334,p 0x1d5d5292812938d24318818c2),(500,p 0x2ea92948b1c318818c2)] ?_
  decide +kernel

theorem step8758 : Forces 15 137 12 [1,3,0,0,10,9,0,5,11,0,0,7,6,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41528e612729134618830c2),(555,p 0x1954a52488e730b1c318818c2),(556,p 0x19294a10738b1c318818c2)] ?_
  decide +kernel

theorem step17639 : Forces 15 137 13 [1,3,0,0,10,9,0,5,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17640 : Forces 15 137 13 [1,3,12,0,10,9,0,5,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17641 : Forces 15 137 13 [1,3,0,12,10,9,0,5,0,11,0,7,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step17642 : Forces 15 137 13 [1,3,0,0,10,9,12,5,0,11,0,7,6,2] [] Required := by
  refine priced 10000 [(303,p 0x3a72d464b4a0524e292612929134518828c2),(758,p 0xe98b515292812938d24418820c2),(151,p 0xe98b515292812938d24318818c2),(606,p 0xc5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step17643 : Forces 15 137 13 [1,3,0,0,10,9,0,5,12,11,0,7,6,2] [] Required := by
  refine priced 10007 [(556,p 0x3a72d439691cb41528e612729134618830c2),(555,p 0xb5ac88e730b1c318818c2),(556,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step17644 : Forces 15 137 13 [1,3,0,0,10,9,0,5,0,11,12,7,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step8759 : Forces 15 137 12 [1,3,0,0,10,9,0,5,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step17639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17640⟩, step17641⟩, True.intro⟩, True.intro⟩, step17642⟩, True.intro⟩, step17643⟩, True.intro⟩, step17644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8760 : Forces 15 137 12 [1,3,0,0,10,9,0,5,0,0,11,7,6,2] [] Required := by
  refine priced 10004 [(115,p 0x3ae98941728e612729134618830c2),(230,p 0x3ad98941524e612729134618830c2),(460,p 0x3ab96941324e610728d2c518828c2),(115,p 0x32b94941324e610728d24418820c2),(344,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step3888 : Forces 15 137 11 [1,3,0,0,10,9,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step8754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8755⟩, step8756⟩, True.intro⟩, True.intro⟩, step8757⟩, True.intro⟩, step8758⟩, step8759⟩, step8760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3889 : Forces 15 137 11 [1,3,0,0,0,9,10,5,0,0,0,7,6,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step3890 : Forces 15 137 11 [1,3,0,0,0,9,0,5,10,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step8761 : Forces 15 137 12 [1,3,0,0,0,9,0,5,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8762 : Forces 15 137 12 [1,3,11,0,0,9,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17645 : Forces 15 137 13 [1,3,0,11,0,9,0,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17646 : Forces 15 137 13 [1,3,12,11,0,9,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35324 : Forces 15 137 15 [1,3,0,11,12,9,0,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35325 : Forces 15 137 15 [1,3,14,11,12,9,0,5,0,10,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step35326 : Forces 15 137 15 [1,3,0,11,12,9,14,5,0,10,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step40426 : Forces 15 137 17 [1,3,0,11,12,9,0,5,14,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40427 : Forces 15 137 17 [1,3,16,11,12,9,0,5,14,10,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step40428 : Forces 15 137 17 [1,3,0,11,12,9,16,5,14,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step40429 : Forces 15 137 17 [1,3,0,11,12,9,0,5,14,10,16,7,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step38521 : Forces 15 137 16 [1,3,0,11,12,9,0,5,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step40426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35327 : Forces 15 137 15 [1,3,0,11,12,9,0,5,14,10,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38521
  decide +kernel

theorem step35328 : Forces 15 137 15 [1,3,0,11,12,9,0,5,0,10,14,7,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step28712 : Forces 15 137 14 [1,3,0,11,12,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step35324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35326⟩, True.intro⟩, step35327⟩, True.intro⟩, step35328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17647 : Forces 15 137 13 [1,3,0,11,12,9,0,5,0,10,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28712
  decide +kernel

theorem step17648 : Forces 15 137 13 [1,3,0,11,0,9,12,5,0,10,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step35329 : Forces 15 137 15 [1,3,0,11,0,9,0,5,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35330 : Forces 15 137 15 [1,3,14,11,0,9,0,5,12,10,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step40430 : Forces 15 137 17 [1,3,0,11,14,9,0,5,12,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40431 : Forces 15 137 17 [1,3,16,11,14,9,0,5,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step40432 : Forces 15 137 17 [1,3,0,11,14,9,16,5,12,10,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step40433 : Forces 15 137 17 [1,3,0,11,14,9,0,5,12,10,16,7,6,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step38522 : Forces 15 137 16 [1,3,0,11,14,9,0,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step40430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35331 : Forces 15 137 15 [1,3,0,11,14,9,0,5,12,10,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38522
  decide +kernel

theorem step35332 : Forces 15 137 15 [1,3,0,11,0,9,14,5,12,10,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35333 : Forces 15 137 15 [1,3,0,11,0,9,0,5,12,10,14,7,6,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step28713 : Forces 15 137 14 [1,3,0,11,0,9,0,5,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step35329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35330⟩, True.intro⟩, step35331⟩, True.intro⟩, step35332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17649 : Forces 15 137 13 [1,3,0,11,0,9,0,5,12,10,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28713
  decide +kernel

theorem step17650 : Forces 15 137 13 [1,3,0,11,0,9,0,5,0,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8763 : Forces 15 137 12 [1,3,0,11,0,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step17645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17646⟩, True.intro⟩, step17647⟩, True.intro⟩, step17648⟩, True.intro⟩, step17649⟩, True.intro⟩, step17650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17651 : Forces 15 137 13 [1,3,0,0,11,9,0,5,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17652 : Forces 15 137 13 [1,3,12,0,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35334 : Forces 15 137 15 [1,3,0,12,11,9,0,5,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step35335 : Forces 15 137 15 [1,3,14,12,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step35336 : Forces 15 137 15 [1,3,0,12,11,9,14,5,0,10,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step35337 : Forces 15 137 15 [1,3,0,12,11,9,0,5,14,10,0,7,6,2] [] Required := by
  refine priced 51 [(3,p 0x1d396a1ab48c5a0a94730939441c834618830c2),(1,p 0x1d396a18b48b5a0a92730839439c834618830c2),(1,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step35338 : Forces 15 137 15 [1,3,0,12,11,9,0,5,0,10,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0a92730839439c834518828c2),(2,p 0x2e52504c839839ca24418820c2),(2,p 0x1525282239cc1c318818c2)] ?_
  decide +kernel

theorem step28714 : Forces 15 137 14 [1,3,0,12,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step35334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35336⟩, True.intro⟩, step35337⟩, True.intro⟩, step35338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17653 : Forces 15 137 13 [1,3,0,12,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28714
  decide +kernel

theorem step17654 : Forces 15 137 13 [1,3,0,0,11,9,12,5,0,10,0,7,6,2] [] Required := by
  refine priced 10000 [(303,p 0x3a72d464b4a0524e292612929134518828c2),(758,p 0xe98b515292812938d24418820c2),(151,p 0xe98b515292812938d24318818c2),(606,p 0xc5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step17655 : Forces 15 137 13 [1,3,0,0,11,9,0,5,12,10,0,7,6,2] [] Required := by
  refine priced 10007 [(556,p 0x3a72d439691cb41528e612729134618830c2),(555,p 0xb5ac88e730b1c318818c2),(556,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step17656 : Forces 15 137 13 [1,3,0,0,11,9,0,5,0,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8764 : Forces 15 137 12 [1,3,0,0,11,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step17651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17652⟩, step17653⟩, True.intro⟩, True.intro⟩, step17654⟩, True.intro⟩, step17655⟩, True.intro⟩, step17656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8765 : Forces 15 137 12 [1,3,0,0,0,9,11,5,0,10,0,7,6,2] [] Required := by
  refine priced 10000 [(171,p 0x74e5a8b94940a49c4a4c44d24418820c2),(1367,p 0x3a62d454a4a04a4e3cd24418820c2),(257,p 0x2d6b2a4a503491c318818c2),(513,p 0x132528162108)] ?_
  decide +kernel

theorem step17657 : Forces 15 137 13 [1,3,0,0,0,9,0,5,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step17658 : Forces 15 137 13 [1,3,12,0,0,9,0,5,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17659 : Forces 15 137 13 [1,3,0,12,0,9,0,5,11,10,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x3a72d439691ab41528e626414834618830c2),(2,p 0xe96b51320e61a314824418820c2),(1,p 0xe738529418c6),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step17660 : Forces 15 137 13 [1,3,0,0,12,9,0,5,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step17661 : Forces 15 137 13 [1,3,0,0,0,9,12,5,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step17662 : Forces 15 137 13 [1,3,0,0,0,9,0,5,11,10,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step8766 : Forces 15 137 12 [1,3,0,0,0,9,0,5,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step17657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17658⟩, step17659⟩, step17660⟩, True.intro⟩, step17661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8767 : Forces 15 137 12 [1,3,0,0,0,9,0,5,0,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3891 : Forces 15 137 11 [1,3,0,0,0,9,0,5,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step8761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8762⟩, step8763⟩, step8764⟩, True.intro⟩, step8765⟩, True.intro⟩, step8766⟩, True.intro⟩, step8767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3892 : Forces 15 137 11 [1,3,0,0,0,9,0,5,0,0,10,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x65729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1963 : Forces 15 137 10 [1,3,0,0,0,9,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step3885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3886⟩, step3887⟩, step3888⟩, True.intro⟩, step3889⟩, True.intro⟩, step3890⟩, step3891⟩, step3892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1964 : Forces 15 137 10 [1,3,0,0,0,0,9,5,0,0,0,7,6,2] [] Required := by
  refine priced 9999 [(714,p 0x1d7572d2814939344f2c518828c2),(357,p 0x1d657292814939344d2c418820c2),(358,p 0xbaa992940f2c91c318818c2)] ?_
  decide +kernel

theorem step3893 : Forces 15 137 11 [1,3,0,0,0,0,0,5,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c5245a9055344f34518828c2),(2,p 0x1d5cb52452904d13cd24418820c2),(2,p 0xbaa529244f3491c318818c2)] ?_
  decide +kernel

theorem step3894 : Forces 15 137 11 [1,3,10,0,0,0,0,5,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step3895 : Forces 15 137 11 [1,3,0,10,0,0,0,5,9,0,0,7,6,2] [] Required := by
  refine priced 10003 [(139,p 0xeba729235482aaa6414834618830c2),(278,p 0xeba62922d482a9a231482c518828c2),(972,p 0xeae529229482689a314824418820c2),(833,p 0xa52879a294a)] ?_
  decide +kernel

theorem step3896 : Forces 15 137 11 [1,3,0,0,10,0,0,5,9,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x65529492268c628b1c318818c2),(3334,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step3897 : Forces 15 137 11 [1,3,0,0,0,10,0,5,9,0,0,7,6,2] [] Required := by
  refine priced 10001 [(182,p 0xeba729239482e51cc4d134618830c2),(212,p 0xeba729231482a51cc4d134618830c2),(515,p 0xeae529229482641cc34d24418820c2),(636,p 0x65529492239cc34b1c318818c2),(91,p 0x1754a52441ce2c91c318818c2),(31,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step3898 : Forces 15 137 11 [1,3,0,0,0,0,10,5,9,0,0,7,6,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step3899 : Forces 15 137 11 [1,3,0,0,0,0,0,5,9,10,0,7,6,2] [] Required := by
  refine priced 10000 [(114,p 0xe9cb50e5a472d05d54d134618830c2),(113,p 0xe9cb50e5a472d05554cf34618830c2),(114,p 0xe9cb50e5a472d05554cf34518828c2),(170,p 0xe9cb50d5a462d055344d2c518828c2),(171,p 0x3a62d44d134b24418820c2),(1193,p 0x5ad63cd2c91c318818c2),(2102,p 0x1e6962108)] ?_
  decide +kernel

theorem step3900 : Forces 15 137 11 [1,3,0,0,0,0,0,5,9,0,10,7,6,2] [] Required := by
  refine priced 5001 [(111,p 0x74e5246a9055344d2c518828c2),(667,p 0x5cb52452904d13cd24418820c2)] ?_
  decide +kernel

theorem step1965 : Forces 15 137 10 [1,3,0,0,0,0,0,5,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step3893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3894⟩, step3895⟩, step3896⟩, step3897⟩, step3898⟩, True.intro⟩, True.intro⟩, step3899⟩, step3900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
