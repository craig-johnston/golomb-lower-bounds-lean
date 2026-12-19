import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6402 : Forces 15 137 11 [1,3,0,0,0,0,9,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32b94839344f34518828c2),(2,p 0x1d2d6a2ea9283913cd24418820c2),(2,p 0x2d6b2a990838f3491c318818c2)] ?_
  decide +kernel

theorem step6403 : Forces 15 137 11 [1,3,10,0,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step14936 : Forces 15 137 12 [1,3,0,10,0,0,9,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c9a2394834518828c2),(2,p 0xe96b51754941c89e314824418820c2),(2,p 0x5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14937 : Forces 15 137 12 [1,3,11,10,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14938 : Forces 15 137 12 [1,3,0,10,11,0,9,0,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step26508 : Forces 15 137 13 [1,3,0,10,0,11,9,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26509 : Forces 15 137 13 [1,3,12,10,0,11,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26510 : Forces 15 137 13 [1,3,0,10,12,11,9,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step37852 : Forces 15 137 15 [1,3,0,10,0,11,9,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37853 : Forces 15 137 15 [1,3,14,10,0,11,9,12,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step37854 : Forces 15 137 15 [1,3,0,10,14,11,9,12,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step37855 : Forces 15 137 15 [1,3,0,10,0,11,9,12,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37856 : Forces 15 137 15 [1,3,0,10,0,11,9,12,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33908 : Forces 15 137 14 [1,3,0,10,0,11,9,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37853⟩, True.intro⟩, step37854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37855⟩, True.intro⟩, step37856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26511 : Forces 15 137 13 [1,3,0,10,0,11,9,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33908
  decide +kernel

theorem step37857 : Forces 15 137 15 [1,3,0,10,0,11,9,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37858 : Forces 15 137 15 [1,3,14,10,0,11,9,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37859 : Forces 15 137 15 [1,3,0,10,14,11,9,0,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50c5a4a948389418420a2c518828c2),(477,p 0x2d6b22420e1c318818c2),(476,p 0x4210)] ?_
  decide +kernel

theorem step41726 : Forces 15 137 17 [1,3,0,10,0,11,9,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41727 : Forces 15 137 17 [1,3,16,10,0,11,9,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step41728 : Forces 15 137 17 [1,3,0,10,16,11,9,14,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step41729 : Forces 15 137 17 [1,3,0,10,0,11,9,14,12,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 13 35 ?_
  decide +kernel

theorem step40116 : Forces 15 137 16 [1,3,0,10,0,11,9,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41727⟩, True.intro⟩, step41728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37860 : Forces 15 137 15 [1,3,0,10,0,11,9,14,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40116
  decide +kernel

theorem step37861 : Forces 15 137 15 [1,3,0,10,0,11,9,0,12,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33909 : Forces 15 137 14 [1,3,0,10,0,11,9,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37858⟩, True.intro⟩, step37859⟩, True.intro⟩, True.intro⟩, step37860⟩, True.intro⟩, True.intro⟩, step37861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26512 : Forces 15 137 13 [1,3,0,10,0,11,9,0,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33909
  decide +kernel

theorem step26513 : Forces 15 137 13 [1,3,0,10,0,11,9,0,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14939 : Forces 15 137 12 [1,3,0,10,0,11,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26509⟩, True.intro⟩, step26510⟩, True.intro⟩, True.intro⟩, step26511⟩, step26512⟩, True.intro⟩, step26513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26514 : Forces 15 137 13 [1,3,0,10,0,0,9,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26515 : Forces 15 137 13 [1,3,12,10,0,0,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26516 : Forces 15 137 13 [1,3,0,10,12,0,9,11,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step37862 : Forces 15 137 15 [1,3,0,10,0,12,9,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37863 : Forces 15 137 15 [1,3,14,10,0,12,9,11,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step37864 : Forces 15 137 15 [1,3,0,10,14,12,9,11,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step37865 : Forces 15 137 15 [1,3,0,10,0,12,9,11,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37866 : Forces 15 137 15 [1,3,0,10,0,12,9,11,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step33910 : Forces 15 137 14 [1,3,0,10,0,12,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37863⟩, True.intro⟩, step37864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37865⟩, True.intro⟩, step37866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26517 : Forces 15 137 13 [1,3,0,10,0,12,9,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33910
  decide +kernel

theorem step26518 : Forces 15 137 13 [1,3,0,10,0,0,9,11,12,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cb50b5a499e31482c518828c2),(527,p 0xe9cb50b5a489e31482c418820c2),(526,p 0x2d6b1e294a1c318818c2),(2105,p 0x1a294a)] ?_
  decide +kernel

theorem step26519 : Forces 15 137 13 [1,3,0,10,0,0,9,11,0,6,12,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step14940 : Forces 15 137 12 [1,3,0,10,0,0,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26515⟩, True.intro⟩, step26516⟩, step26517⟩, True.intro⟩, True.intro⟩, step26518⟩, True.intro⟩, step26519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14941 : Forces 15 137 12 [1,3,0,10,0,0,9,0,11,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a862d254a41c99e39482c518828c2),(1,p 0x421034529418c6),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step14942 : Forces 15 137 12 [1,3,0,10,0,0,9,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c9a2394834518828c2),(2,p 0x1754941c89e314824418820c2),(2,p 0x55321071e314a1c318818c2)] ?_
  decide +kernel

theorem step6404 : Forces 15 137 11 [1,3,0,10,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14937⟩, True.intro⟩, step14938⟩, step14939⟩, True.intro⟩, step14940⟩, step14941⟩, True.intro⟩, step14942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6405 : Forces 15 137 11 [1,3,0,0,10,0,9,0,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14943 : Forces 15 137 12 [1,3,0,0,0,10,9,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step14944 : Forces 15 137 12 [1,3,11,0,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step26520 : Forces 15 137 13 [1,3,0,11,0,10,9,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26521 : Forces 15 137 13 [1,3,12,11,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26522 : Forces 15 137 13 [1,3,0,11,12,10,9,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step37867 : Forces 15 137 15 [1,3,0,11,0,10,9,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37868 : Forces 15 137 15 [1,3,14,11,0,10,9,12,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step37869 : Forces 15 137 15 [1,3,0,11,14,10,9,12,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step41730 : Forces 15 137 17 [1,3,0,11,0,10,9,12,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41731 : Forces 15 137 17 [1,3,16,11,0,10,9,12,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41732 : Forces 15 137 17 [1,3,0,11,16,10,9,12,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step41733 : Forces 15 137 17 [1,3,0,11,0,10,9,12,14,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40117 : Forces 15 137 16 [1,3,0,11,0,10,9,12,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41731⟩, True.intro⟩, step41732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37870 : Forces 15 137 15 [1,3,0,11,0,10,9,12,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40117
  decide +kernel

theorem step37871 : Forces 15 137 15 [1,3,0,11,0,10,9,12,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33911 : Forces 15 137 14 [1,3,0,11,0,10,9,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37868⟩, True.intro⟩, step37869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37870⟩, True.intro⟩, step37871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26523 : Forces 15 137 13 [1,3,0,11,0,10,9,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33911
  decide +kernel

theorem step37872 : Forces 15 137 15 [1,3,0,11,0,10,9,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37873 : Forces 15 137 15 [1,3,14,11,0,10,9,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37874 : Forces 15 137 15 [1,3,0,11,14,10,9,0,12,6,0,8,5,2] [] Required := by
  refine priced 10000 [(1000,p 0xe9cb50c5a4a948389418420a2c518828c2),(333,p 0x42101c318818c2),(667,p 0x4210)] ?_
  decide +kernel

theorem step41734 : Forces 15 137 17 [1,3,0,11,0,10,9,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41735 : Forces 15 137 17 [1,3,16,11,0,10,9,14,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step41736 : Forces 15 137 17 [1,3,0,11,16,10,9,14,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step41737 : Forces 15 137 17 [1,3,0,11,0,10,9,14,12,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 13 35 ?_
  decide +kernel

theorem step40118 : Forces 15 137 16 [1,3,0,11,0,10,9,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41735⟩, True.intro⟩, step41736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37875 : Forces 15 137 15 [1,3,0,11,0,10,9,14,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40118
  decide +kernel

theorem step37876 : Forces 15 137 15 [1,3,0,11,0,10,9,0,12,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33912 : Forces 15 137 14 [1,3,0,11,0,10,9,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37873⟩, True.intro⟩, step37874⟩, True.intro⟩, True.intro⟩, step37875⟩, True.intro⟩, True.intro⟩, step37876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26524 : Forces 15 137 13 [1,3,0,11,0,10,9,0,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33912
  decide +kernel

theorem step26525 : Forces 15 137 13 [1,3,0,11,0,10,9,0,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14945 : Forces 15 137 12 [1,3,0,11,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26521⟩, True.intro⟩, step26522⟩, True.intro⟩, True.intro⟩, step26523⟩, step26524⟩, True.intro⟩, step26525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14946 : Forces 15 137 12 [1,3,0,0,11,10,9,0,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a8caa520e290610828f2c518828c2),(476,p 0x74e5a8caa520e250610828f2c518828c2),(477,p 0x2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step26526 : Forces 15 137 13 [1,3,0,0,0,10,9,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26527 : Forces 15 137 13 [1,3,12,0,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37877 : Forces 15 137 15 [1,3,0,12,0,10,9,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37878 : Forces 15 137 15 [1,3,14,12,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step37879 : Forces 15 137 15 [1,3,0,12,14,10,9,11,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step37880 : Forces 15 137 15 [1,3,0,12,0,10,9,11,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37881 : Forces 15 137 15 [1,3,0,12,0,10,9,11,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step33913 : Forces 15 137 14 [1,3,0,12,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37878⟩, True.intro⟩, step37879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37880⟩, True.intro⟩, step37881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26528 : Forces 15 137 13 [1,3,0,12,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33913
  decide +kernel

theorem step37882 : Forces 15 137 15 [1,3,0,0,12,10,9,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37883 : Forces 15 137 15 [1,3,14,0,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37884 : Forces 15 137 15 [1,3,0,14,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step37885 : Forces 15 137 15 [1,3,0,0,12,10,9,11,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37886 : Forces 15 137 15 [1,3,0,0,12,10,9,11,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step33914 : Forces 15 137 14 [1,3,0,0,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37883⟩, step37884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37885⟩, True.intro⟩, step37886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26529 : Forces 15 137 13 [1,3,0,0,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33914
  decide +kernel

theorem step26530 : Forces 15 137 13 [1,3,0,0,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step26531 : Forces 15 137 13 [1,3,0,0,0,10,9,11,0,6,12,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step14947 : Forces 15 137 12 [1,3,0,0,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26527⟩, step26528⟩, step26529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26530⟩, True.intro⟩, step26531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14948 : Forces 15 137 12 [1,3,0,0,0,10,9,0,11,6,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x74e5a872d25ca41c520c44f2c518828c2),(1,p 0x74e5a86ad254a41c4a0c44f2c518828c2),(1,p 0xb5ac42102c91c318818c2),(4,p 0x842059218c6)] ?_
  decide +kernel

theorem step14949 : Forces 15 137 12 [1,3,0,0,0,10,9,0,0,6,11,8,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step6406 : Forces 15 137 11 [1,3,0,0,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14944⟩, step14945⟩, step14946⟩, True.intro⟩, True.intro⟩, step14947⟩, step14948⟩, True.intro⟩, step14949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14950 : Forces 15 137 12 [1,3,0,0,0,0,9,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d2814939344f34518828c2),(2,p 0xe96b51729281293913cd24418820c2),(2,p 0xb5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step14951 : Forces 15 137 12 [1,3,11,0,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step26532 : Forces 15 137 13 [1,3,0,11,0,0,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26533 : Forces 15 137 13 [1,3,12,11,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26534 : Forces 15 137 13 [1,3,0,11,12,0,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step37887 : Forces 15 137 15 [1,3,0,11,0,12,9,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37888 : Forces 15 137 15 [1,3,14,11,0,12,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step37889 : Forces 15 137 15 [1,3,0,11,14,12,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step41738 : Forces 15 137 17 [1,3,0,11,0,12,9,10,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41739 : Forces 15 137 17 [1,3,16,11,0,12,9,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41740 : Forces 15 137 17 [1,3,0,11,16,12,9,10,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 10 39 ?_
  decide +kernel

theorem step41741 : Forces 15 137 17 [1,3,0,11,0,12,9,10,14,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40119 : Forces 15 137 16 [1,3,0,11,0,12,9,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41739⟩, True.intro⟩, step41740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37890 : Forces 15 137 15 [1,3,0,11,0,12,9,10,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40119
  decide +kernel

theorem step37891 : Forces 15 137 15 [1,3,0,11,0,12,9,10,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33915 : Forces 15 137 14 [1,3,0,11,0,12,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37888⟩, True.intro⟩, step37889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37890⟩, True.intro⟩, step37891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26535 : Forces 15 137 13 [1,3,0,11,0,12,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33915
  decide +kernel

theorem step26536 : Forces 15 137 13 [1,3,0,11,0,0,9,10,12,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cb50b5a499e31482c518828c2),(527,p 0xe9cb50b5a489e31482c418820c2),(526,p 0x2d6b1e294a1c318818c2),(2105,p 0x1a294a)] ?_
  decide +kernel

theorem step26537 : Forces 15 137 13 [1,3,0,11,0,0,9,10,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14952 : Forces 15 137 12 [1,3,0,11,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26533⟩, True.intro⟩, step26534⟩, step26535⟩, True.intro⟩, True.intro⟩, step26536⟩, True.intro⟩, step26537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26538 : Forces 15 137 13 [1,3,0,0,11,0,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26539 : Forces 15 137 13 [1,3,12,0,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26540 : Forces 15 137 13 [1,3,0,12,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step37892 : Forces 15 137 15 [1,3,0,0,11,12,9,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37893 : Forces 15 137 15 [1,3,14,0,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37894 : Forces 15 137 15 [1,3,0,14,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step37895 : Forces 15 137 15 [1,3,0,0,11,12,9,10,14,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a72d4316916b40f2c518828c2),(834,p 0x16b5891c318818c2),(833,p 0x2108)] ?_
  decide +kernel

theorem step37896 : Forces 15 137 15 [1,3,0,0,11,12,9,10,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x325a50292712930f34518828c2),(2,p 0x17292812938d24418820c2),(2,p 0xa9294091c318818c2)] ?_
  decide +kernel

theorem step33916 : Forces 15 137 14 [1,3,0,0,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37893⟩, step37894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37895⟩, True.intro⟩, step37896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26541 : Forces 15 137 13 [1,3,0,0,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33916
  decide +kernel

theorem step26542 : Forces 15 137 13 [1,3,0,0,11,0,9,10,12,6,0,8,5,2] [] Required := by
  refine priced 33 [(3,p 0x1d396a18b48b5a0a90628f2c518828c2),(2,p 0xc63091c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step26543 : Forces 15 137 13 [1,3,0,0,11,0,9,10,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14953 : Forces 15 137 12 [1,3,0,0,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26539⟩, step26540⟩, True.intro⟩, step26541⟩, True.intro⟩, True.intro⟩, step26542⟩, True.intro⟩, step26543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26544 : Forces 15 137 13 [1,3,0,0,0,11,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26545 : Forces 15 137 13 [1,3,12,0,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37897 : Forces 15 137 15 [1,3,0,12,0,11,9,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37898 : Forces 15 137 15 [1,3,14,12,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step37899 : Forces 15 137 15 [1,3,0,12,14,11,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step37900 : Forces 15 137 15 [1,3,0,12,0,11,9,10,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37901 : Forces 15 137 15 [1,3,0,12,0,11,9,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33917 : Forces 15 137 14 [1,3,0,12,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37898⟩, True.intro⟩, step37899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37900⟩, True.intro⟩, step37901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26546 : Forces 15 137 13 [1,3,0,12,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33917
  decide +kernel

theorem step37902 : Forces 15 137 15 [1,3,0,0,12,11,9,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37903 : Forces 15 137 15 [1,3,14,0,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37904 : Forces 15 137 15 [1,3,0,14,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step37905 : Forces 15 137 15 [1,3,0,0,12,11,9,10,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37906 : Forces 15 137 15 [1,3,0,0,12,11,9,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step33918 : Forces 15 137 14 [1,3,0,0,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37903⟩, step37904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37905⟩, True.intro⟩, step37906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26547 : Forces 15 137 13 [1,3,0,0,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33918
  decide +kernel

theorem step26548 : Forces 15 137 13 [1,3,0,0,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step26549 : Forces 15 137 13 [1,3,0,0,0,11,9,10,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14954 : Forces 15 137 12 [1,3,0,0,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26545⟩, step26546⟩, step26547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26548⟩, True.intro⟩, step26549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14955 : Forces 15 137 12 [1,3,0,0,0,0,9,10,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a72d4316916b41544f2c518828c2),(834,p 0x16b58f2c91c318818c2)] ?_
  decide +kernel

theorem step14956 : Forces 15 137 12 [1,3,0,0,0,0,9,10,0,6,11,8,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step6407 : Forces 15 137 11 [1,3,0,0,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14951⟩, step14952⟩, step14953⟩, step14954⟩, True.intro⟩, True.intro⟩, step14955⟩, True.intro⟩, step14956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6408 : Forces 15 137 11 [1,3,0,0,0,0,9,0,10,6,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb50e5a4b94839544f34518828c2),(385,p 0x10840d2c91c318818c2),(1154,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step6409 : Forces 15 137 11 [1,3,0,0,0,0,9,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x32b94839344f34518828c2),(2,p 0x2ea9283913cd24418820c2),(2,p 0x2a990838f3491c318818c2)] ?_
  decide +kernel

theorem step2630 : Forces 15 137 10 [1,3,0,0,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step6402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6403⟩, step6404⟩, step6405⟩, step6406⟩, True.intro⟩, step6407⟩, step6408⟩, True.intro⟩, step6409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
