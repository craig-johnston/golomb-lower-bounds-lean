import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14922 : Forces 15 137 12 [1,3,0,0,0,9,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step14923 : Forces 15 137 12 [1,3,11,0,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step26472 : Forces 15 137 13 [1,3,0,11,0,9,10,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26473 : Forces 15 137 13 [1,3,12,11,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26474 : Forces 15 137 13 [1,3,0,11,12,9,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step37802 : Forces 15 137 15 [1,3,0,11,0,9,10,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37803 : Forces 15 137 15 [1,3,14,11,0,9,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step37804 : Forces 15 137 15 [1,3,0,11,14,9,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step41694 : Forces 15 137 17 [1,3,0,11,0,9,10,12,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41695 : Forces 15 137 17 [1,3,16,11,0,9,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41696 : Forces 15 137 17 [1,3,0,11,16,9,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step41697 : Forces 15 137 17 [1,3,0,11,0,9,10,12,14,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40108 : Forces 15 137 16 [1,3,0,11,0,9,10,12,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41695⟩, True.intro⟩, step41696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37805 : Forces 15 137 15 [1,3,0,11,0,9,10,12,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40108
  decide +kernel

theorem step37806 : Forces 15 137 15 [1,3,0,11,0,9,10,12,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33898 : Forces 15 137 14 [1,3,0,11,0,9,10,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37803⟩, True.intro⟩, step37804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37805⟩, True.intro⟩, step37806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26475 : Forces 15 137 13 [1,3,0,11,0,9,10,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33898
  decide +kernel

theorem step37807 : Forces 15 137 15 [1,3,0,11,0,9,10,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37808 : Forces 15 137 15 [1,3,14,11,0,9,10,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37809 : Forces 15 137 15 [1,3,0,11,14,9,10,0,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb50e5a4b94838a418420a34618830c2),(257,p 0x42101c318818c2),(1282,p 0x4210)] ?_
  decide +kernel

theorem step41698 : Forces 15 137 17 [1,3,0,11,0,9,10,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41699 : Forces 15 137 17 [1,3,16,11,0,9,10,14,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step41700 : Forces 15 137 17 [1,3,0,11,16,9,10,14,12,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step41701 : Forces 15 137 17 [1,3,0,11,0,9,10,14,12,6,16,8,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step40109 : Forces 15 137 16 [1,3,0,11,0,9,10,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41699⟩, True.intro⟩, step41700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37810 : Forces 15 137 15 [1,3,0,11,0,9,10,14,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40109
  decide +kernel

theorem step37811 : Forces 15 137 15 [1,3,0,11,0,9,10,0,12,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33899 : Forces 15 137 14 [1,3,0,11,0,9,10,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37808⟩, True.intro⟩, step37809⟩, True.intro⟩, True.intro⟩, step37810⟩, True.intro⟩, True.intro⟩, step37811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26476 : Forces 15 137 13 [1,3,0,11,0,9,10,0,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33899
  decide +kernel

theorem step26477 : Forces 15 137 13 [1,3,0,11,0,9,10,0,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14924 : Forces 15 137 12 [1,3,0,11,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26473⟩, True.intro⟩, step26474⟩, True.intro⟩, True.intro⟩, step26475⟩, step26476⟩, True.intro⟩, step26477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26478 : Forces 15 137 13 [1,3,0,0,11,9,10,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step26479 : Forces 15 137 13 [1,3,12,0,11,9,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26480 : Forces 15 137 13 [1,3,0,12,11,9,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step37812 : Forces 15 137 15 [1,3,0,0,11,9,10,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37813 : Forces 15 137 15 [1,3,14,0,11,9,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37814 : Forces 15 137 15 [1,3,0,14,11,9,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step37815 : Forces 15 137 15 [1,3,0,0,11,9,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step37816 : Forces 15 137 15 [1,3,0,0,11,9,10,12,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33900 : Forces 15 137 14 [1,3,0,0,11,9,10,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37813⟩, step37814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37815⟩, True.intro⟩, step37816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26481 : Forces 15 137 13 [1,3,0,0,11,9,10,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33900
  decide +kernel

theorem step26482 : Forces 15 137 13 [1,3,0,0,11,9,10,0,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a72d439692e520e290610828f34518828c2),(1034,p 0x2d6b1084091c318818c2),(1379,p 0x84202108)] ?_
  decide +kernel

theorem step26483 : Forces 15 137 13 [1,3,0,0,11,9,10,0,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step14925 : Forces 15 137 12 [1,3,0,0,11,9,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26479⟩, step26480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26481⟩, step26482⟩, True.intro⟩, step26483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26484 : Forces 15 137 13 [1,3,0,0,0,9,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26485 : Forces 15 137 13 [1,3,12,0,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37817 : Forces 15 137 15 [1,3,0,12,0,9,10,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37818 : Forces 15 137 15 [1,3,14,12,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step37819 : Forces 15 137 15 [1,3,0,12,14,9,10,11,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step41702 : Forces 15 137 17 [1,3,0,12,0,9,10,11,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41703 : Forces 15 137 17 [1,3,16,12,0,9,10,11,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41704 : Forces 15 137 17 [1,3,0,12,16,9,10,11,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step41705 : Forces 15 137 17 [1,3,0,12,0,9,10,11,14,6,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step40110 : Forces 15 137 16 [1,3,0,12,0,9,10,11,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41703⟩, True.intro⟩, step41704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37820 : Forces 15 137 15 [1,3,0,12,0,9,10,11,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40110
  decide +kernel

theorem step37821 : Forces 15 137 15 [1,3,0,12,0,9,10,11,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33901 : Forces 15 137 14 [1,3,0,12,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37818⟩, True.intro⟩, step37819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37820⟩, True.intro⟩, step37821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26486 : Forces 15 137 13 [1,3,0,12,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33901
  decide +kernel

theorem step26487 : Forces 15 137 13 [1,3,0,0,12,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step26488 : Forces 15 137 13 [1,3,0,0,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step26489 : Forces 15 137 13 [1,3,0,0,0,9,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c4a4c44f34518828c2),(2,p 0x5ca4a04a4e3cd24418820c2),(2,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step14926 : Forces 15 137 12 [1,3,0,0,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26485⟩, step26486⟩, step26487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26488⟩, True.intro⟩, step26489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14927 : Forces 15 137 12 [1,3,0,0,0,9,10,0,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25ca41c520c44f34518828c2),(370,p 0xb5ac42102c91c318818c2),(1482,p 0x842059218c6)] ?_
  decide +kernel

theorem step14928 : Forces 15 137 12 [1,3,0,0,0,9,10,0,0,6,11,8,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step6398 : Forces 15 137 11 [1,3,0,0,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14923⟩, step14924⟩, step14925⟩, True.intro⟩, True.intro⟩, step14926⟩, step14927⟩, True.intro⟩, step14928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14929 : Forces 15 137 12 [1,3,0,0,0,9,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14930 : Forces 15 137 12 [1,3,11,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step26490 : Forces 15 137 13 [1,3,0,11,0,9,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26491 : Forces 15 137 13 [1,3,12,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37822 : Forces 15 137 15 [1,3,0,11,12,9,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step37823 : Forces 15 137 15 [1,3,14,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step37824 : Forces 15 137 15 [1,3,0,11,12,9,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step37825 : Forces 15 137 15 [1,3,0,11,12,9,0,10,14,6,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1d396a1cb48b5a0a94730839439c834618830c2),(769,p 0x739c18c6),(770,p 0x39ce)] ?_
  decide +kernel

theorem step37826 : Forces 15 137 15 [1,3,0,11,12,9,0,10,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0a92730839439c834518828c2),(2,p 0x2e52504c839839ca24418820c2),(2,p 0x1525282239cc1c318818c2)] ?_
  decide +kernel

theorem step33902 : Forces 15 137 14 [1,3,0,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37824⟩, True.intro⟩, step37825⟩, True.intro⟩, step37826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26492 : Forces 15 137 13 [1,3,0,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33902
  decide +kernel

theorem step37827 : Forces 15 137 15 [1,3,0,11,0,9,12,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37828 : Forces 15 137 15 [1,3,14,11,0,9,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step41706 : Forces 15 137 17 [1,3,0,11,14,9,12,10,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41707 : Forces 15 137 17 [1,3,16,11,14,9,12,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step41708 : Forces 15 137 17 [1,3,0,11,14,9,12,10,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41709 : Forces 15 137 17 [1,3,0,11,14,9,12,10,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40111 : Forces 15 137 16 [1,3,0,11,14,9,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41708⟩, True.intro⟩, step41709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37829 : Forces 15 137 15 [1,3,0,11,14,9,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40111
  decide +kernel

theorem step41710 : Forces 15 137 17 [1,3,0,11,0,9,12,10,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41711 : Forces 15 137 17 [1,3,16,11,0,9,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41712 : Forces 15 137 17 [1,3,0,11,16,9,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step41713 : Forces 15 137 17 [1,3,0,11,0,9,12,10,14,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40112 : Forces 15 137 16 [1,3,0,11,0,9,12,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41711⟩, True.intro⟩, step41712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37830 : Forces 15 137 15 [1,3,0,11,0,9,12,10,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40112
  decide +kernel

theorem step37831 : Forces 15 137 15 [1,3,0,11,0,9,12,10,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33903 : Forces 15 137 14 [1,3,0,11,0,9,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37828⟩, True.intro⟩, step37829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37830⟩, True.intro⟩, step37831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26493 : Forces 15 137 13 [1,3,0,11,0,9,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33903
  decide +kernel

theorem step37832 : Forces 15 137 15 [1,3,0,11,0,9,0,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37833 : Forces 15 137 15 [1,3,14,11,0,9,0,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37834 : Forces 15 137 15 [1,3,0,11,14,9,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1d396a1cb48b5a0a94730839439c834618830c2),(769,p 0x739c18c6),(770,p 0x39ce)] ?_
  decide +kernel

theorem step41714 : Forces 15 137 17 [1,3,0,11,0,9,14,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step42411 : Forces 15 137 18 [1,3,16,11,0,9,14,10,12,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4111ca40c51852882942),(2,p 0x3a5ad42d691e3148),(2,p 0xb5ac314a)] ?_
  decide +kernel

theorem step42412 : Forces 15 137 18 [1,3,16,11,17,9,14,10,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step42413 : Forces 15 137 18 [1,3,16,11,0,9,14,10,12,6,17,8,5,2] [] Required := by
  refine collision 1 4 10 13 30 ?_
  decide +kernel

theorem step41715 : Forces 15 137 17 [1,3,16,11,0,9,14,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41716 : Forces 15 137 17 [1,3,0,11,16,9,14,10,12,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step41717 : Forces 15 137 17 [1,3,0,11,0,9,14,10,12,6,16,8,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step40113 : Forces 15 137 16 [1,3,0,11,0,9,14,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41715⟩, True.intro⟩, step41716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37835 : Forces 15 137 15 [1,3,0,11,0,9,14,10,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40113
  decide +kernel

theorem step37836 : Forces 15 137 15 [1,3,0,11,0,9,0,10,12,6,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step33904 : Forces 15 137 14 [1,3,0,11,0,9,0,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37833⟩, True.intro⟩, step37834⟩, True.intro⟩, step37835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26494 : Forces 15 137 13 [1,3,0,11,0,9,0,10,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33904
  decide +kernel

theorem step26495 : Forces 15 137 13 [1,3,0,11,0,9,0,10,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14931 : Forces 15 137 12 [1,3,0,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26491⟩, True.intro⟩, step26492⟩, True.intro⟩, step26493⟩, True.intro⟩, step26494⟩, True.intro⟩, step26495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26496 : Forces 15 137 13 [1,3,0,0,11,9,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26497 : Forces 15 137 13 [1,3,12,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37837 : Forces 15 137 15 [1,3,0,12,11,9,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step37838 : Forces 15 137 15 [1,3,14,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step37839 : Forces 15 137 15 [1,3,0,12,11,9,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step37840 : Forces 15 137 15 [1,3,0,12,11,9,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step37841 : Forces 15 137 15 [1,3,0,12,11,9,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step33905 : Forces 15 137 14 [1,3,0,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37839⟩, True.intro⟩, step37840⟩, True.intro⟩, step37841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26498 : Forces 15 137 13 [1,3,0,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33905
  decide +kernel

theorem step37842 : Forces 15 137 15 [1,3,0,0,11,9,12,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37843 : Forces 15 137 15 [1,3,14,0,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step41718 : Forces 15 137 17 [1,3,0,14,11,9,12,10,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41719 : Forces 15 137 17 [1,3,16,14,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step41720 : Forces 15 137 17 [1,3,0,14,11,9,12,10,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41721 : Forces 15 137 17 [1,3,0,14,11,9,12,10,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40114 : Forces 15 137 16 [1,3,0,14,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41720⟩, True.intro⟩, step41721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37844 : Forces 15 137 15 [1,3,0,14,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40114
  decide +kernel

theorem step37845 : Forces 15 137 15 [1,3,0,0,11,9,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step37846 : Forces 15 137 15 [1,3,0,0,11,9,12,10,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33906 : Forces 15 137 14 [1,3,0,0,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37843⟩, step37844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37845⟩, True.intro⟩, step37846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26499 : Forces 15 137 13 [1,3,0,0,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33906
  decide +kernel

theorem step26500 : Forces 15 137 13 [1,3,0,0,11,9,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step26501 : Forces 15 137 13 [1,3,0,0,11,9,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step14932 : Forces 15 137 12 [1,3,0,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26497⟩, step26498⟩, True.intro⟩, True.intro⟩, step26499⟩, True.intro⟩, step26500⟩, True.intro⟩, step26501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26502 : Forces 15 137 13 [1,3,0,0,0,9,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26503 : Forces 15 137 13 [1,3,12,0,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37847 : Forces 15 137 15 [1,3,0,12,0,9,11,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37848 : Forces 15 137 15 [1,3,14,12,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step41722 : Forces 15 137 17 [1,3,0,12,14,9,11,10,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41723 : Forces 15 137 17 [1,3,16,12,14,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step41724 : Forces 15 137 17 [1,3,0,12,14,9,11,10,16,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step41725 : Forces 15 137 17 [1,3,0,12,14,9,11,10,0,6,16,8,5,2] [] Required := by
  refine collision 3 6 9 13 35 ?_
  decide +kernel

theorem step40115 : Forces 15 137 16 [1,3,0,12,14,9,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41724⟩, True.intro⟩, step41725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37849 : Forces 15 137 15 [1,3,0,12,14,9,11,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40115
  decide +kernel

theorem step37850 : Forces 15 137 15 [1,3,0,12,0,9,11,10,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37851 : Forces 15 137 15 [1,3,0,12,0,9,11,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33907 : Forces 15 137 14 [1,3,0,12,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37848⟩, True.intro⟩, step37849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37850⟩, True.intro⟩, step37851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26504 : Forces 15 137 13 [1,3,0,12,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33907
  decide +kernel

theorem step26505 : Forces 15 137 13 [1,3,0,0,12,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step26506 : Forces 15 137 13 [1,3,0,0,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step26507 : Forces 15 137 13 [1,3,0,0,0,9,11,10,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14933 : Forces 15 137 12 [1,3,0,0,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26503⟩, step26504⟩, step26505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26506⟩, True.intro⟩, step26507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14934 : Forces 15 137 12 [1,3,0,0,0,9,0,10,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d22d682a51cc44f34518828c2),(370,p 0xb5ac39ce2c91c318818c2),(1482,p 0x739c59218c6)] ?_
  decide +kernel

theorem step14935 : Forces 15 137 12 [1,3,0,0,0,9,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step6399 : Forces 15 137 11 [1,3,0,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14930⟩, step14931⟩, step14932⟩, True.intro⟩, step14933⟩, True.intro⟩, step14934⟩, True.intro⟩, step14935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6400 : Forces 15 137 11 [1,3,0,0,0,9,0,0,10,6,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0xe9cb50e5a4baa51cc44f34618830c2),(371,p 0xe9cb50e5a4baa51cc44f2c518828c2),(370,p 0xb5ac99e39cc2c91c318818c2),(1111,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step6401 : Forces 15 137 11 [1,3,0,0,0,9,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x32baa49cc44f34518828c2),(2,p 0x2eaa641cc3cd24418820c2),(2,p 0x2a9a239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
