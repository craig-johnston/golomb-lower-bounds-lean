import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6410 : Forces 15 137 11 [1,3,0,0,0,0,0,9,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step6411 : Forces 15 137 11 [1,3,10,0,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step14957 : Forces 15 137 12 [1,3,0,10,0,0,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step14958 : Forces 15 137 12 [1,3,11,10,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14959 : Forces 15 137 12 [1,3,0,10,11,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94941544731431882c518828c2),(2,p 0x25291e318c)] ?_
  decide +kernel

theorem step26550 : Forces 15 137 13 [1,3,0,10,0,11,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26551 : Forces 15 137 13 [1,3,12,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37907 : Forces 15 137 15 [1,3,0,10,12,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step37908 : Forces 15 137 15 [1,3,14,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step37909 : Forces 15 137 15 [1,3,0,10,12,11,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step37910 : Forces 15 137 15 [1,3,0,10,12,11,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step37911 : Forces 15 137 15 [1,3,0,10,12,11,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step33919 : Forces 15 137 14 [1,3,0,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37909⟩, True.intro⟩, step37910⟩, True.intro⟩, step37911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26552 : Forces 15 137 13 [1,3,0,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33919
  decide +kernel

theorem step37912 : Forces 15 137 15 [1,3,0,10,0,11,12,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37913 : Forces 15 137 15 [1,3,14,10,0,11,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step37914 : Forces 15 137 15 [1,3,0,10,14,11,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37915 : Forces 15 137 15 [1,3,0,10,0,11,12,9,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step37916 : Forces 15 137 15 [1,3,0,10,0,11,12,9,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33920 : Forces 15 137 14 [1,3,0,10,0,11,12,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37913⟩, True.intro⟩, step37914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37915⟩, True.intro⟩, step37916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26553 : Forces 15 137 13 [1,3,0,10,0,11,12,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33920
  decide +kernel

theorem step37917 : Forces 15 137 15 [1,3,0,10,0,11,0,9,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37918 : Forces 15 137 15 [1,3,14,10,0,11,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41742 : Forces 15 137 17 [1,3,0,10,14,11,0,9,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41743 : Forces 15 137 17 [1,3,16,10,14,11,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x192d6a2239cc)] ?_
  decide +kernel

theorem step41744 : Forces 15 137 17 [1,3,0,10,14,11,16,9,12,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 10 27 ?_
  decide +kernel

theorem step41745 : Forces 15 137 17 [1,3,0,10,14,11,0,9,12,6,16,8,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step40120 : Forces 15 137 16 [1,3,0,10,14,11,0,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37919 : Forces 15 137 15 [1,3,0,10,14,11,0,9,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40120
  decide +kernel

theorem step41746 : Forces 15 137 17 [1,3,0,10,0,11,14,9,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41747 : Forces 15 137 17 [1,3,16,10,0,11,14,9,12,6,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x192d6a1a2948)] ?_
  decide +kernel

theorem step41748 : Forces 15 137 17 [1,3,0,10,16,11,14,9,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step41749 : Forces 15 137 17 [1,3,0,10,0,11,14,9,12,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 13 35 ?_
  decide +kernel

theorem step40121 : Forces 15 137 16 [1,3,0,10,0,11,14,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41747⟩, True.intro⟩, step41748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37920 : Forces 15 137 15 [1,3,0,10,0,11,14,9,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40121
  decide +kernel

theorem step37921 : Forces 15 137 15 [1,3,0,10,0,11,0,9,12,6,14,8,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step33921 : Forces 15 137 14 [1,3,0,10,0,11,0,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37918⟩, True.intro⟩, step37919⟩, True.intro⟩, step37920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26554 : Forces 15 137 13 [1,3,0,10,0,11,0,9,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33921
  decide +kernel

theorem step26555 : Forces 15 137 13 [1,3,0,10,0,11,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14960 : Forces 15 137 12 [1,3,0,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26551⟩, True.intro⟩, step26552⟩, True.intro⟩, step26553⟩, True.intro⟩, step26554⟩, True.intro⟩, step26555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26556 : Forces 15 137 13 [1,3,0,10,0,0,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26557 : Forces 15 137 13 [1,3,12,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26558 : Forces 15 137 13 [1,3,0,10,12,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step37922 : Forces 15 137 15 [1,3,0,10,0,12,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37923 : Forces 15 137 15 [1,3,14,10,0,12,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step37924 : Forces 15 137 15 [1,3,0,10,14,12,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step37925 : Forces 15 137 15 [1,3,0,10,0,12,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37926 : Forces 15 137 15 [1,3,0,10,0,12,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step33922 : Forces 15 137 14 [1,3,0,10,0,12,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37923⟩, True.intro⟩, step37924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37925⟩, True.intro⟩, step37926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26559 : Forces 15 137 13 [1,3,0,10,0,12,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33922
  decide +kernel

theorem step26560 : Forces 15 137 13 [1,3,0,10,0,0,11,9,12,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cb50b5a499e31482c518828c2),(527,p 0xe9cb50b5a489e31482c418820c2),(526,p 0x2d6b1e294a1c318818c2),(2105,p 0x1a294a)] ?_
  decide +kernel

theorem step26561 : Forces 15 137 13 [1,3,0,10,0,0,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step14961 : Forces 15 137 12 [1,3,0,10,0,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26557⟩, True.intro⟩, step26558⟩, step26559⟩, True.intro⟩, True.intro⟩, step26560⟩, True.intro⟩, step26561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14962 : Forces 15 137 12 [1,3,0,10,0,0,0,9,11,6,0,8,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e5a872d22d682aaa2394834518828c2),(435,p 0x3a72d431692a99e31482c518828c2),(1739,p 0xf34529418c6)] ?_
  decide +kernel

theorem step14963 : Forces 15 137 12 [1,3,0,10,0,0,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step6412 : Forces 15 137 11 [1,3,0,10,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14958⟩, True.intro⟩, step14959⟩, step14960⟩, step14961⟩, True.intro⟩, step14962⟩, True.intro⟩, step14963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14964 : Forces 15 137 12 [1,3,0,0,10,0,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14965 : Forces 15 137 12 [1,3,11,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14966 : Forces 15 137 12 [1,3,0,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94941544731431882c518828c2),(2,p 0x25291e318c)] ?_
  decide +kernel

theorem step26562 : Forces 15 137 13 [1,3,0,0,10,11,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26563 : Forces 15 137 13 [1,3,12,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37927 : Forces 15 137 15 [1,3,0,12,10,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step37928 : Forces 15 137 15 [1,3,14,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step37929 : Forces 15 137 15 [1,3,0,12,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step41750 : Forces 15 137 17 [1,3,0,12,10,11,0,9,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41751 : Forces 15 137 17 [1,3,16,12,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step42414 : Forces 15 137 18 [1,3,0,12,10,11,16,9,14,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42415 : Forces 15 137 18 [1,3,17,12,10,11,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42416 : Forces 15 137 18 [1,3,0,12,10,11,16,9,14,6,17,8,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step41752 : Forces 15 137 17 [1,3,0,12,10,11,16,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41753 : Forces 15 137 17 [1,3,0,12,10,11,0,9,14,6,16,8,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step40122 : Forces 15 137 16 [1,3,0,12,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37930 : Forces 15 137 15 [1,3,0,12,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40122
  decide +kernel

theorem step37931 : Forces 15 137 15 [1,3,0,12,10,11,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step33923 : Forces 15 137 14 [1,3,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37929⟩, True.intro⟩, step37930⟩, True.intro⟩, step37931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26564 : Forces 15 137 13 [1,3,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33923
  decide +kernel

theorem step26565 : Forces 15 137 13 [1,3,0,0,10,11,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step26566 : Forces 15 137 13 [1,3,0,0,10,11,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step26567 : Forces 15 137 13 [1,3,0,0,10,11,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14967 : Forces 15 137 12 [1,3,0,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26563⟩, step26564⟩, True.intro⟩, True.intro⟩, step26565⟩, True.intro⟩, step26566⟩, True.intro⟩, step26567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26568 : Forces 15 137 13 [1,3,0,0,10,0,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26569 : Forces 15 137 13 [1,3,12,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26570 : Forces 15 137 13 [1,3,0,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step37932 : Forces 15 137 15 [1,3,0,0,10,12,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37933 : Forces 15 137 15 [1,3,14,0,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37934 : Forces 15 137 15 [1,3,0,14,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step37935 : Forces 15 137 15 [1,3,0,0,10,12,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37936 : Forces 15 137 15 [1,3,0,0,10,12,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step33924 : Forces 15 137 14 [1,3,0,0,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37933⟩, step37934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37935⟩, True.intro⟩, step37936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26571 : Forces 15 137 13 [1,3,0,0,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33924
  decide +kernel

theorem step26572 : Forces 15 137 13 [1,3,0,0,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step26573 : Forces 15 137 13 [1,3,0,0,10,0,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step14968 : Forces 15 137 12 [1,3,0,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26569⟩, step26570⟩, True.intro⟩, step26571⟩, True.intro⟩, True.intro⟩, step26572⟩, True.intro⟩, step26573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14969 : Forces 15 137 12 [1,3,0,0,10,0,0,9,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e5a872d22d682aa90628f34518828c2),(715,p 0x2d6b2268c628b1c318818c2),(714,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step14970 : Forces 15 137 12 [1,3,0,0,10,0,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6413 : Forces 15 137 11 [1,3,0,0,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14965⟩, step14966⟩, True.intro⟩, step14967⟩, step14968⟩, True.intro⟩, step14969⟩, True.intro⟩, step14970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14971 : Forces 15 137 12 [1,3,0,0,0,10,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14972 : Forces 15 137 12 [1,3,11,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step26574 : Forces 15 137 13 [1,3,0,11,0,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26575 : Forces 15 137 13 [1,3,12,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37937 : Forces 15 137 15 [1,3,0,11,12,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step37938 : Forces 15 137 15 [1,3,14,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a72d464b4a0a92730839439c8),(434,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step37939 : Forces 15 137 15 [1,3,0,11,12,10,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step37940 : Forces 15 137 15 [1,3,0,11,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step37941 : Forces 15 137 15 [1,3,0,11,12,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step33925 : Forces 15 137 14 [1,3,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37939⟩, True.intro⟩, step37940⟩, True.intro⟩, step37941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26576 : Forces 15 137 13 [1,3,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33925
  decide +kernel

theorem step37942 : Forces 15 137 15 [1,3,0,11,0,10,12,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37943 : Forces 15 137 15 [1,3,14,11,0,10,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step41754 : Forces 15 137 17 [1,3,0,11,14,10,12,9,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41755 : Forces 15 137 17 [1,3,16,11,14,10,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step41756 : Forces 15 137 17 [1,3,0,11,14,10,12,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step41757 : Forces 15 137 17 [1,3,0,11,14,10,12,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40123 : Forces 15 137 16 [1,3,0,11,14,10,12,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41756⟩, True.intro⟩, step41757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37944 : Forces 15 137 15 [1,3,0,11,14,10,12,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40123
  decide +kernel

theorem step41758 : Forces 15 137 17 [1,3,0,11,0,10,12,9,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41759 : Forces 15 137 17 [1,3,16,11,0,10,12,9,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step42417 : Forces 15 137 18 [1,3,0,11,16,10,12,9,14,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42418 : Forces 15 137 18 [1,3,17,11,16,10,12,9,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42419 : Forces 15 137 18 [1,3,0,11,16,10,12,9,14,6,17,8,5,2] [] Required := by
  refine collision 4 7 9 14 38 ?_
  decide +kernel

theorem step41760 : Forces 15 137 17 [1,3,0,11,16,10,12,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41761 : Forces 15 137 17 [1,3,0,11,0,10,12,9,14,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40124 : Forces 15 137 16 [1,3,0,11,0,10,12,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41759⟩, True.intro⟩, step41760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37945 : Forces 15 137 15 [1,3,0,11,0,10,12,9,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40124
  decide +kernel

theorem step37946 : Forces 15 137 15 [1,3,0,11,0,10,12,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33926 : Forces 15 137 14 [1,3,0,11,0,10,12,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37943⟩, True.intro⟩, step37944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37945⟩, True.intro⟩, step37946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26577 : Forces 15 137 13 [1,3,0,11,0,10,12,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33926
  decide +kernel

theorem step37947 : Forces 15 137 15 [1,3,0,11,0,10,0,9,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37948 : Forces 15 137 15 [1,3,14,11,0,10,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41762 : Forces 15 137 17 [1,3,0,11,14,10,0,9,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41763 : Forces 15 137 17 [1,3,16,11,14,10,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step41764 : Forces 15 137 17 [1,3,0,11,14,10,16,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41765 : Forces 15 137 17 [1,3,0,11,14,10,0,9,12,6,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step40125 : Forces 15 137 16 [1,3,0,11,14,10,0,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37949 : Forces 15 137 15 [1,3,0,11,14,10,0,9,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40125
  decide +kernel

theorem step41766 : Forces 15 137 17 [1,3,0,11,0,10,14,9,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41767 : Forces 15 137 17 [1,3,16,11,0,10,14,9,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step41768 : Forces 15 137 17 [1,3,0,11,16,10,14,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step41769 : Forces 15 137 17 [1,3,0,11,0,10,14,9,12,6,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step40126 : Forces 15 137 16 [1,3,0,11,0,10,14,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41767⟩, True.intro⟩, step41768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37950 : Forces 15 137 15 [1,3,0,11,0,10,14,9,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40126
  decide +kernel

theorem step37951 : Forces 15 137 15 [1,3,0,11,0,10,0,9,12,6,14,8,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step33927 : Forces 15 137 14 [1,3,0,11,0,10,0,9,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37948⟩, True.intro⟩, step37949⟩, True.intro⟩, step37950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26578 : Forces 15 137 13 [1,3,0,11,0,10,0,9,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33927
  decide +kernel

theorem step26579 : Forces 15 137 13 [1,3,0,11,0,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14973 : Forces 15 137 12 [1,3,0,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26575⟩, True.intro⟩, step26576⟩, True.intro⟩, step26577⟩, True.intro⟩, step26578⟩, True.intro⟩, step26579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26580 : Forces 15 137 13 [1,3,0,0,11,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26581 : Forces 15 137 13 [1,3,12,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37952 : Forces 15 137 15 [1,3,0,12,11,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step37953 : Forces 15 137 15 [1,3,14,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a72d464b4a0a92730839439c8),(434,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step37954 : Forces 15 137 15 [1,3,0,12,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step37955 : Forces 15 137 15 [1,3,0,12,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step37956 : Forces 15 137 15 [1,3,0,12,11,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step33928 : Forces 15 137 14 [1,3,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37954⟩, True.intro⟩, step37955⟩, True.intro⟩, step37956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26582 : Forces 15 137 13 [1,3,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33928
  decide +kernel

theorem step26583 : Forces 15 137 13 [1,3,0,0,11,10,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step26584 : Forces 15 137 13 [1,3,0,0,11,10,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step26585 : Forces 15 137 13 [1,3,0,0,11,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14974 : Forces 15 137 12 [1,3,0,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26581⟩, step26582⟩, True.intro⟩, True.intro⟩, step26583⟩, True.intro⟩, step26584⟩, True.intro⟩, step26585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26586 : Forces 15 137 13 [1,3,0,0,0,10,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26587 : Forces 15 137 13 [1,3,12,0,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37957 : Forces 15 137 15 [1,3,0,12,0,10,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37958 : Forces 15 137 15 [1,3,14,12,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step41770 : Forces 15 137 17 [1,3,0,12,14,10,11,9,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41771 : Forces 15 137 17 [1,3,16,12,14,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step41772 : Forces 15 137 17 [1,3,0,12,14,10,11,9,16,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step41773 : Forces 15 137 17 [1,3,0,12,14,10,11,9,0,6,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step40127 : Forces 15 137 16 [1,3,0,12,14,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41772⟩, True.intro⟩, step41773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37959 : Forces 15 137 15 [1,3,0,12,14,10,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40127
  decide +kernel

theorem step37960 : Forces 15 137 15 [1,3,0,12,0,10,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37961 : Forces 15 137 15 [1,3,0,12,0,10,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step33929 : Forces 15 137 14 [1,3,0,12,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37958⟩, True.intro⟩, step37959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37960⟩, True.intro⟩, step37961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26588 : Forces 15 137 13 [1,3,0,12,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33929
  decide +kernel

theorem step37962 : Forces 15 137 15 [1,3,0,0,12,10,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37963 : Forces 15 137 15 [1,3,14,0,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step41774 : Forces 15 137 17 [1,3,0,14,12,10,11,9,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41775 : Forces 15 137 17 [1,3,16,14,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step41776 : Forces 15 137 17 [1,3,0,14,12,10,11,9,16,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step41777 : Forces 15 137 17 [1,3,0,14,12,10,11,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step40128 : Forces 15 137 16 [1,3,0,14,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41776⟩, True.intro⟩, step41777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37964 : Forces 15 137 15 [1,3,0,14,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40128
  decide +kernel

theorem step37965 : Forces 15 137 15 [1,3,0,0,12,10,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37966 : Forces 15 137 15 [1,3,0,0,12,10,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step33930 : Forces 15 137 14 [1,3,0,0,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37963⟩, step37964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37965⟩, True.intro⟩, step37966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26589 : Forces 15 137 13 [1,3,0,0,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33930
  decide +kernel

theorem step26590 : Forces 15 137 13 [1,3,0,0,0,10,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26591 : Forces 15 137 13 [1,3,0,0,0,10,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step14975 : Forces 15 137 12 [1,3,0,0,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26587⟩, step26588⟩, step26589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26590⟩, True.intro⟩, step26591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14976 : Forces 15 137 12 [1,3,0,0,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d22d682a51cc44f34518828c2),(370,p 0xb5ac39ce2c91c318818c2),(1482,p 0x739c59218c6)] ?_
  decide +kernel

theorem step14977 : Forces 15 137 12 [1,3,0,0,0,10,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step6414 : Forces 15 137 11 [1,3,0,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14972⟩, step14973⟩, step14974⟩, True.intro⟩, step14975⟩, True.intro⟩, step14976⟩, True.intro⟩, step14977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14978 : Forces 15 137 12 [1,3,0,0,0,0,10,9,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d2814939344f34518828c2),(2,p 0xe96b51729281293913cd24418820c2),(2,p 0xb5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step14979 : Forces 15 137 12 [1,3,11,0,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step26592 : Forces 15 137 13 [1,3,0,11,0,0,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26593 : Forces 15 137 13 [1,3,12,11,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26594 : Forces 15 137 13 [1,3,0,11,12,0,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step37967 : Forces 15 137 15 [1,3,0,11,0,12,10,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37968 : Forces 15 137 15 [1,3,14,11,0,12,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step37969 : Forces 15 137 15 [1,3,0,11,14,12,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step41778 : Forces 15 137 17 [1,3,0,11,0,12,10,9,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41779 : Forces 15 137 17 [1,3,16,11,0,12,10,9,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41780 : Forces 15 137 17 [1,3,0,11,16,12,10,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 10 39 ?_
  decide +kernel

theorem step41781 : Forces 15 137 17 [1,3,0,11,0,12,10,9,14,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40129 : Forces 15 137 16 [1,3,0,11,0,12,10,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41779⟩, True.intro⟩, step41780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37970 : Forces 15 137 15 [1,3,0,11,0,12,10,9,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40129
  decide +kernel

theorem step37971 : Forces 15 137 15 [1,3,0,11,0,12,10,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33931 : Forces 15 137 14 [1,3,0,11,0,12,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37968⟩, True.intro⟩, step37969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37970⟩, True.intro⟩, step37971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26595 : Forces 15 137 13 [1,3,0,11,0,12,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33931
  decide +kernel

theorem step26596 : Forces 15 137 13 [1,3,0,11,0,0,10,9,12,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cb50b5a499e31482c518828c2),(527,p 0xe9cb50b5a489e31482c418820c2),(526,p 0x2d6b1e294a1c318818c2),(2105,p 0x1a294a)] ?_
  decide +kernel

theorem step26597 : Forces 15 137 13 [1,3,0,11,0,0,10,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14980 : Forces 15 137 12 [1,3,0,11,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26593⟩, True.intro⟩, step26594⟩, step26595⟩, True.intro⟩, True.intro⟩, step26596⟩, True.intro⟩, step26597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26598 : Forces 15 137 13 [1,3,0,0,11,0,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26599 : Forces 15 137 13 [1,3,12,0,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26600 : Forces 15 137 13 [1,3,0,12,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step37972 : Forces 15 137 15 [1,3,0,0,11,12,10,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37973 : Forces 15 137 15 [1,3,14,0,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37974 : Forces 15 137 15 [1,3,0,14,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step37975 : Forces 15 137 15 [1,3,0,0,11,12,10,9,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step37976 : Forces 15 137 15 [1,3,0,0,11,12,10,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33932 : Forces 15 137 14 [1,3,0,0,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37973⟩, step37974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37975⟩, True.intro⟩, step37976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26601 : Forces 15 137 13 [1,3,0,0,11,12,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33932
  decide +kernel

theorem step26602 : Forces 15 137 13 [1,3,0,0,11,0,10,9,12,6,0,8,5,2] [] Required := by
  refine priced 33 [(3,p 0x1d396a18b48b5a0a90628f2c518828c2),(2,p 0xc63091c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step26603 : Forces 15 137 13 [1,3,0,0,11,0,10,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14981 : Forces 15 137 12 [1,3,0,0,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26599⟩, step26600⟩, True.intro⟩, step26601⟩, True.intro⟩, True.intro⟩, step26602⟩, True.intro⟩, step26603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26604 : Forces 15 137 13 [1,3,0,0,0,11,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26605 : Forces 15 137 13 [1,3,12,0,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37977 : Forces 15 137 15 [1,3,0,12,0,11,10,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37978 : Forces 15 137 15 [1,3,14,12,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step37979 : Forces 15 137 15 [1,3,0,12,14,11,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37980 : Forces 15 137 15 [1,3,0,12,0,11,10,9,14,6,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d42d691e314824418820c2),(1429,p 0xb5ac294a1c318818c2),(3809,p 0x294a)] ?_
  decide +kernel

theorem step37981 : Forces 15 137 15 [1,3,0,12,0,11,10,9,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33933 : Forces 15 137 14 [1,3,0,12,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37978⟩, True.intro⟩, step37979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37980⟩, True.intro⟩, step37981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26606 : Forces 15 137 13 [1,3,0,12,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33933
  decide +kernel

theorem step37982 : Forces 15 137 15 [1,3,0,0,12,11,10,9,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step37983 : Forces 15 137 15 [1,3,14,0,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step37984 : Forces 15 137 15 [1,3,0,14,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37985 : Forces 15 137 15 [1,3,0,0,12,11,10,9,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step37986 : Forces 15 137 15 [1,3,0,0,12,11,10,9,0,6,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step33934 : Forces 15 137 14 [1,3,0,0,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37983⟩, step37984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37985⟩, True.intro⟩, step37986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26607 : Forces 15 137 13 [1,3,0,0,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33934
  decide +kernel

theorem step26608 : Forces 15 137 13 [1,3,0,0,0,11,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26609 : Forces 15 137 13 [1,3,0,0,0,11,10,9,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c4a4c44f34518828c2),(2,p 0x5ca4a04a4e3cd24418820c2),(2,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step14982 : Forces 15 137 12 [1,3,0,0,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26605⟩, step26606⟩, step26607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26608⟩, True.intro⟩, step26609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14983 : Forces 15 137 12 [1,3,0,0,0,0,10,9,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a72d4316916b41544f2c518828c2),(834,p 0x16b58f2c91c318818c2)] ?_
  decide +kernel

theorem step14984 : Forces 15 137 12 [1,3,0,0,0,0,10,9,0,6,11,8,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step6415 : Forces 15 137 11 [1,3,0,0,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14979⟩, step14980⟩, step14981⟩, step14982⟩, True.intro⟩, True.intro⟩, step14983⟩, True.intro⟩, step14984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6416 : Forces 15 137 11 [1,3,0,0,0,0,0,9,10,6,0,8,5,2] [] Required := by
  refine priced 9999 [(331,p 0xe9cb50e5a472d05d54d134618830c2),(66,p 0xe9cb50e5a472d05d54d134518828c2),(133,p 0xe9cb50c5a45ad05533cd2c518828c2),(132,p 0x3a5ad44d134b24418820c2),(1126,p 0x5ad63cd2c91c318818c2),(1589,p 0x1e6962108)] ?_
  decide +kernel

theorem step6417 : Forces 15 137 11 [1,3,0,0,0,0,0,9,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x325a5055344f34518828c2),(2,p 0x2e52504d13cd24418820c2),(2,p 0x2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2631 : Forces 15 137 10 [1,3,0,0,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step6410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6411⟩, step6412⟩, step6413⟩, step6414⟩, step6415⟩, True.intro⟩, step6416⟩, True.intro⟩, step6417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2632 : Forces 15 137 10 [1,3,0,0,0,0,0,0,9,6,0,8,5,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step2633 : Forces 15 137 10 [1,3,0,0,0,0,0,0,0,6,9,8,5,2] [] Required := by
  refine collision 9 11 11 14 15 ?_
  decide +kernel

theorem step1519 : Forces 15 137 9 [1,3,0,0,0,0,0,0,0,0,6,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0xe9cc59d65755344f34518828c2),(2,p 0xe9cc5975d54d13cd24418820c2),(2,p 0x1cc61555344f3491c318818c2)] ?_
  decide +kernel

theorem step1520 : Forces 15 137 9 [1,3,8,0,0,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x74e62ccaeaa689e68a41842082102),(1428,p 0x2a9a279a294a)] ?_
  decide +kernel

end Pure15L137
