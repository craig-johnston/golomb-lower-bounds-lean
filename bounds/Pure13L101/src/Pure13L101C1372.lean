import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8154 : Forces 13 101 7 [1,0,0,4,0,0,0,3,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step39175 : Forces 13 101 9 [1,6,0,4,0,0,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step39176 : Forces 13 101 9 [1,6,8,4,0,0,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step39177 : Forces 13 101 9 [1,6,0,4,8,0,0,3,0,5,0,2] [] Required := by
  refine priced 61 [(2,p 0x64c5a8c9894154c8314418834618830c2),(1,p 0x64c5a8c989415448314418834518828c2),(2,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x64c5a8c96941544831439882c518828c2),(1,p 0x316b22318c)] ?_
  decide +kernel

theorem step81860 : Forces 13 101 10 [1,6,0,4,0,8,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81861 : Forces 13 101 10 [1,6,9,4,0,8,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81862 : Forces 13 101 10 [1,6,0,4,9,8,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142664 : Forces 13 101 11 [1,6,0,4,0,8,9,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142665 : Forces 13 101 11 [1,6,10,4,0,8,9,3,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step142666 : Forces 13 101 11 [1,6,0,4,10,8,9,3,0,5,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142667 : Forces 13 101 11 [1,6,0,4,0,8,9,3,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step142668 : Forces 13 101 11 [1,6,0,4,0,8,9,3,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81863 : Forces 13 101 10 [1,6,0,4,0,8,9,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142665⟩, True.intro⟩, step142666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142667⟩, True.intro⟩, step142668⟩, True.intro⟩
  decide +kernel

theorem step81864 : Forces 13 101 10 [1,6,0,4,0,8,0,3,9,5,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142669 : Forces 13 101 11 [1,6,0,4,0,8,0,3,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142670 : Forces 13 101 11 [1,6,10,4,0,8,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step142671 : Forces 13 101 11 [1,6,0,4,10,8,0,3,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step314045 : Forces 13 101 13 [1,6,0,4,0,8,10,3,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314046 : Forces 13 101 13 [1,6,12,4,0,8,10,3,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step314047 : Forces 13 101 13 [1,6,0,4,12,8,10,3,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step314048 : Forces 13 101 13 [1,6,0,4,0,8,10,3,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step220755 : Forces 13 101 12 [1,6,0,4,0,8,10,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step314045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314046⟩, True.intro⟩, step314047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142672 : Forces 13 101 11 [1,6,0,4,0,8,10,3,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step220755
  decide +kernel

theorem step142673 : Forces 13 101 11 [1,6,0,4,0,8,0,3,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81865 : Forces 13 101 10 [1,6,0,4,0,8,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step142669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142670⟩, True.intro⟩, step142671⟩, True.intro⟩, step142672⟩, True.intro⟩, step142673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39178 : Forces 13 101 9 [1,6,0,4,0,8,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step81860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81861⟩, True.intro⟩, step81862⟩, True.intro⟩, step81863⟩, True.intro⟩, step81864⟩, True.intro⟩, step81865⟩, True.intro⟩
  decide +kernel

theorem step81866 : Forces 13 101 10 [1,6,0,4,0,0,8,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step81867 : Forces 13 101 10 [1,6,9,4,0,0,8,3,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step81868 : Forces 13 101 10 [1,6,0,4,9,0,8,3,0,5,0,2] [] Required := by
  refine priced 10001 [(741,p 0x3262d464c4a0524e4c831441882c518828c2),(370,p 0x3262d454a4a04a4e44831431882c518828c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142674 : Forces 13 101 11 [1,6,0,4,0,9,8,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142675 : Forces 13 101 11 [1,6,10,4,0,9,8,3,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step142676 : Forces 13 101 11 [1,6,0,4,10,9,8,3,0,5,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142677 : Forces 13 101 11 [1,6,0,4,0,9,8,3,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step142678 : Forces 13 101 11 [1,6,0,4,0,9,8,3,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step81869 : Forces 13 101 10 [1,6,0,4,0,9,8,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142675⟩, True.intro⟩, step142676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142677⟩, True.intro⟩, step142678⟩, True.intro⟩
  decide +kernel

theorem step81870 : Forces 13 101 10 [1,6,0,4,0,0,8,3,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step81871 : Forces 13 101 10 [1,6,0,4,0,0,8,3,0,5,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39179 : Forces 13 101 9 [1,6,0,4,0,0,8,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step81866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81867⟩, True.intro⟩, step81868⟩, step81869⟩, True.intro⟩, True.intro⟩, step81870⟩, True.intro⟩, step81871⟩, True.intro⟩
  decide +kernel

theorem step39180 : Forces 13 101 9 [1,6,0,4,0,0,0,3,8,5,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step81872 : Forces 13 101 10 [1,6,0,4,0,0,0,3,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step81873 : Forces 13 101 10 [1,6,9,4,0,0,0,3,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step81874 : Forces 13 101 10 [1,6,0,4,9,0,0,3,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step220756 : Forces 13 101 12 [1,6,0,4,0,9,0,3,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220757 : Forces 13 101 12 [1,6,11,4,0,9,0,3,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step220758 : Forces 13 101 12 [1,6,0,4,11,9,0,3,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step314049 : Forces 13 101 13 [1,6,0,4,0,9,11,3,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314050 : Forces 13 101 13 [1,6,12,4,0,9,11,3,0,5,8,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step450081 : Forces 13 101 18 [1,6,0,4,12,9,11,3,0,5,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450082 : Forces 13 101 18 [1,6,17,4,12,9,11,3,0,5,8,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step450083 : Forces 13 101 18 [1,6,0,4,12,9,11,3,17,5,8,2] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step447684 : Forces 13 101 17 [1,6,0,4,12,9,11,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step450081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440269 : Forces 13 101 16 [1,6,0,4,12,9,11,3,0,5,8,2] [] Required := by
  refine advance 3 5 ?_ step447684
  decide +kernel

theorem step422338 : Forces 13 101 15 [1,6,0,4,12,9,11,3,0,5,8,2] [] Required := by
  refine advance 9 12 ?_ step440269
  decide +kernel

theorem step384598 : Forces 13 101 14 [1,6,0,4,12,9,11,3,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step422338
  decide +kernel

theorem step314051 : Forces 13 101 13 [1,6,0,4,12,9,11,3,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step384598
  decide +kernel

theorem step314052 : Forces 13 101 13 [1,6,0,4,0,9,11,3,12,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220759 : Forces 13 101 12 [1,6,0,4,0,9,11,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step314049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314050⟩, True.intro⟩, step314051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220760 : Forces 13 101 12 [1,6,0,4,0,9,0,3,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142679 : Forces 13 101 11 [1,6,0,4,0,9,0,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step220756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220757⟩, True.intro⟩, step220758⟩, True.intro⟩, step220759⟩, True.intro⟩, step220760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81875 : Forces 13 101 10 [1,6,0,4,0,9,0,3,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step142679
  decide +kernel

theorem step220761 : Forces 13 101 12 [1,6,0,4,0,0,9,3,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220762 : Forces 13 101 12 [1,6,11,4,0,0,9,3,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step220763 : Forces 13 101 12 [1,6,0,4,11,0,9,3,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step422339 : Forces 13 101 15 [1,6,0,4,0,11,9,3,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422340 : Forces 13 101 15 [1,6,14,4,0,11,9,3,0,5,8,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step447685 : Forces 13 101 17 [1,6,0,4,14,11,9,3,0,5,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447686 : Forces 13 101 17 [1,6,16,4,14,11,9,3,0,5,8,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step447687 : Forces 13 101 17 [1,6,0,4,14,11,9,3,16,5,8,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step440270 : Forces 13 101 16 [1,6,0,4,14,11,9,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step447685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422341 : Forces 13 101 15 [1,6,0,4,14,11,9,3,0,5,8,2] [] Required := by
  refine advance 9 12 ?_ step440270
  decide +kernel

theorem step422342 : Forces 13 101 15 [1,6,0,4,0,11,9,3,14,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step384599 : Forces 13 101 14 [1,6,0,4,0,11,9,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step422339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422340⟩, True.intro⟩, step422341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314053 : Forces 13 101 13 [1,6,0,4,0,11,9,3,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step384599
  decide +kernel

theorem step220764 : Forces 13 101 12 [1,6,0,4,0,11,9,3,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step314053
  decide +kernel

theorem step220765 : Forces 13 101 12 [1,6,0,4,0,0,9,3,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142680 : Forces 13 101 11 [1,6,0,4,0,0,9,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step220761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220762⟩, True.intro⟩, step220763⟩, step220764⟩, True.intro⟩, True.intro⟩, step220765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81876 : Forces 13 101 10 [1,6,0,4,0,0,9,3,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step142680
  decide +kernel

theorem step81877 : Forces 13 101 10 [1,6,0,4,0,0,0,3,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step39181 : Forces 13 101 9 [1,6,0,4,0,0,0,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step81872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81873⟩, True.intro⟩, step81874⟩, step81875⟩, step81876⟩, True.intro⟩, step81877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17596 : Forces 13 101 8 [1,6,0,4,0,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39176⟩, True.intro⟩, step39177⟩, step39178⟩, step39179⟩, True.intro⟩, step39180⟩, True.intro⟩, step39181⟩, True.intro⟩
  decide +kernel

theorem step8155 : Forces 13 101 7 [1,6,0,4,0,0,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step17596
  decide +kernel

theorem step8156 : Forces 13 101 7 [1,0,6,4,0,0,0,3,0,5,0,2] [] Required := by
  refine priced 10002 [(250,p 0xc98b51931282eaa2414820a31a3082),(179,p 0xc98b51931282689e314818a3122082),(35,p 0xc98b51529282689e314818a3122082),(179,p 0xc98b51529282689a314818a3122082),(643,p 0xc98b51529282689a294814a3122082),(214,p 0xc98b51529282289a294814a3122082)] ?_
  decide +kernel

theorem step8157 : Forces 13 101 7 [1,0,0,4,6,0,0,3,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step17597 : Forces 13 101 8 [1,0,0,4,0,6,0,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step81878 : Forces 13 101 10 [1,7,0,4,0,6,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81879 : Forces 13 101 10 [1,7,9,4,0,6,0,3,0,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81880 : Forces 13 101 10 [1,7,0,4,9,6,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81881 : Forces 13 101 10 [1,7,0,4,0,6,9,3,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0xc98b51529281a314824418820c2)] ?_
  decide +kernel

theorem step81882 : Forces 13 101 10 [1,7,0,4,0,6,0,3,9,5,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142681 : Forces 13 101 11 [1,7,0,4,0,6,0,3,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142682 : Forces 13 101 11 [1,7,10,4,0,6,0,3,0,5,9,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step142683 : Forces 13 101 11 [1,7,0,4,10,6,0,3,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step142684 : Forces 13 101 11 [1,7,0,4,0,6,10,3,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step142685 : Forces 13 101 11 [1,7,0,4,0,6,0,3,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81883 : Forces 13 101 10 [1,7,0,4,0,6,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step142681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142682⟩, True.intro⟩, step142683⟩, True.intro⟩, step142684⟩, True.intro⟩, step142685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39182 : Forces 13 101 9 [1,7,0,4,0,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step81878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81879⟩, True.intro⟩, step81880⟩, True.intro⟩, step81881⟩, True.intro⟩, step81882⟩, True.intro⟩, step81883⟩, True.intro⟩
  decide +kernel

theorem step17598 : Forces 13 101 8 [1,7,0,4,0,6,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39182
  decide +kernel

theorem step17599 : Forces 13 101 8 [1,0,7,4,0,6,0,3,0,5,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step17600 : Forces 13 101 8 [1,0,0,4,7,6,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step17601 : Forces 13 101 8 [1,0,0,4,0,6,7,3,0,5,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17602 : Forces 13 101 8 [1,0,0,4,0,6,0,3,7,5,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step39183 : Forces 13 101 9 [1,0,0,4,0,6,0,3,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step39184 : Forces 13 101 9 [1,8,0,4,0,6,0,3,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39185 : Forces 13 101 9 [1,0,8,4,0,6,0,3,0,5,7,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step39186 : Forces 13 101 9 [1,0,0,4,8,6,0,3,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step39187 : Forces 13 101 9 [1,0,0,4,0,6,8,3,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step39188 : Forces 13 101 9 [1,0,0,4,0,6,0,3,8,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step17603 : Forces 13 101 8 [1,0,0,4,0,6,0,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step39183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39184⟩, step39185⟩, True.intro⟩, step39186⟩, True.intro⟩, step39187⟩, True.intro⟩, step39188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8158 : Forces 13 101 7 [1,0,0,4,0,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17598⟩, step17599⟩, True.intro⟩, step17600⟩, True.intro⟩, step17601⟩, True.intro⟩, step17602⟩, True.intro⟩, step17603⟩, True.intro⟩
  decide +kernel

theorem step17604 : Forces 13 101 8 [1,0,0,4,0,0,6,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step17605 : Forces 13 101 8 [1,7,0,4,0,0,6,3,0,5,0,2] [] Required := by
  refine priced 9997 [(238,p 0x64c5a8c98940c49caa2414834518828c2),(476,p 0x64c5a8c98940a49c9a2414834518828c2),(476,p 0x3262d45494a089a294824418820c2),(1905,p 0x5ad6)] ?_
  decide +kernel

theorem step17606 : Forces 13 101 8 [1,0,7,4,0,0,6,3,0,5,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a8c98940c49c8a241481ca3162882),(715,p 0x64c5a8992941114a5122082)] ?_
  decide +kernel

theorem step17607 : Forces 13 101 8 [1,0,0,4,7,0,6,3,0,5,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17608 : Forces 13 101 8 [1,0,0,4,0,7,6,3,0,5,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17609 : Forces 13 101 8 [1,0,0,4,0,0,6,3,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step17610 : Forces 13 101 8 [1,0,0,4,0,0,6,3,0,5,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8159 : Forces 13 101 7 [1,0,0,4,0,0,6,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17605⟩, step17606⟩, True.intro⟩, step17607⟩, step17608⟩, True.intro⟩, True.intro⟩, step17609⟩, True.intro⟩, step17610⟩, True.intro⟩
  decide +kernel

theorem step8160 : Forces 13 101 7 [1,0,0,4,0,0,0,3,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step17611 : Forces 13 101 8 [1,0,0,4,0,0,0,3,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step17612 : Forces 13 101 8 [1,7,0,4,0,0,0,3,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17613 : Forces 13 101 8 [1,0,7,4,0,0,0,3,0,5,6,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step17614 : Forces 13 101 8 [1,0,0,4,7,0,0,3,0,5,6,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step81884 : Forces 13 101 10 [1,0,0,4,0,7,0,3,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step314054 : Forces 13 101 13 [1,9,0,4,0,7,0,3,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314055 : Forces 13 101 13 [1,9,12,4,0,7,0,3,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step422343 : Forces 13 101 15 [1,9,0,4,12,7,0,3,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422344 : Forces 13 101 15 [1,9,14,4,12,7,0,3,0,5,6,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step440271 : Forces 13 101 16 [1,9,0,4,12,7,14,3,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440272 : Forces 13 101 16 [1,9,15,4,12,7,14,3,0,5,6,2] [] Required := by
  refine collision 1 3 5 8 24 ?_
  decide +kernel

theorem step440273 : Forces 13 101 16 [1,9,0,4,12,7,14,3,15,5,6,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step422345 : Forces 13 101 15 [1,9,0,4,12,7,14,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step440271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422346 : Forces 13 101 15 [1,9,0,4,12,7,0,3,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step384600 : Forces 13 101 14 [1,9,0,4,12,7,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step422343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422345⟩, True.intro⟩, step422346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314056 : Forces 13 101 13 [1,9,0,4,12,7,0,3,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step384600
  decide +kernel

theorem step422347 : Forces 13 101 15 [1,9,0,4,0,7,12,3,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step447688 : Forces 13 101 17 [1,9,14,4,0,7,12,3,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step447689 : Forces 13 101 17 [1,9,14,4,16,7,12,3,0,5,6,2] [] Required := by
  refine collision 1 3 4 6 23 ?_
  decide +kernel

theorem step447690 : Forces 13 101 17 [1,9,14,4,0,7,12,3,16,5,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step440274 : Forces 13 101 16 [1,9,14,4,0,7,12,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step447688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422348 : Forces 13 101 15 [1,9,14,4,0,7,12,3,0,5,6,2] [] Required := by
  refine advance 6 8 ?_ step440274
  decide +kernel

theorem step447691 : Forces 13 101 17 [1,9,0,4,14,7,12,3,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447692 : Forces 13 101 17 [1,9,16,4,14,7,12,3,0,5,6,2] [] Required := by
  refine collision 1 3 3 6 25 ?_
  decide +kernel

theorem step447693 : Forces 13 101 17 [1,9,0,4,14,7,12,3,16,5,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step440275 : Forces 13 101 16 [1,9,0,4,14,7,12,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step447691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422349 : Forces 13 101 15 [1,9,0,4,14,7,12,3,0,5,6,2] [] Required := by
  refine advance 6 8 ?_ step440275
  decide +kernel

theorem step422350 : Forces 13 101 15 [1,9,0,4,0,7,12,3,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step384601 : Forces 13 101 14 [1,9,0,4,0,7,12,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step422347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422348⟩, True.intro⟩, step422349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314057 : Forces 13 101 13 [1,9,0,4,0,7,12,3,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step384601
  decide +kernel

theorem step314058 : Forces 13 101 13 [1,9,0,4,0,7,0,3,12,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220766 : Forces 13 101 12 [1,9,0,4,0,7,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step314054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314055⟩, True.intro⟩, step314056⟩, True.intro⟩, step314057⟩, True.intro⟩, step314058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142686 : Forces 13 101 11 [1,9,0,4,0,7,0,3,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step220766
  decide +kernel

theorem step81885 : Forces 13 101 10 [1,9,0,4,0,7,0,3,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step142686
  decide +kernel

theorem step81886 : Forces 13 101 10 [1,0,9,4,0,7,0,3,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step81887 : Forces 13 101 10 [1,0,0,4,9,7,0,3,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step81888 : Forces 13 101 10 [1,0,0,4,0,7,9,3,0,5,6,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c4a4c4482906962882),(1333,p 0x12948529448a1082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step81889 : Forces 13 101 10 [1,0,0,4,0,7,0,3,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39189 : Forces 13 101 9 [1,0,0,4,0,7,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step81884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81885⟩, step81886⟩, True.intro⟩, step81887⟩, True.intro⟩, step81888⟩, True.intro⟩, step81889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17615 : Forces 13 101 8 [1,0,0,4,0,7,0,3,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step39189
  decide +kernel

theorem step17616 : Forces 13 101 8 [1,0,0,4,0,0,7,3,0,5,6,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482905962882),(715,p 0x12948f2c529048a1082),(714,p 0x34529448a1082),(714,p 0x631838a1082)] ?_
  decide +kernel

theorem step17617 : Forces 13 101 8 [1,0,0,4,0,0,0,3,7,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step8161 : Forces 13 101 7 [1,0,0,4,0,0,0,3,0,5,6,2] [] Required := by
  refine splitGap ?_ step17611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17612⟩, step17613⟩, True.intro⟩, step17614⟩, step17615⟩, step17616⟩, True.intro⟩, step17617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3142 : Forces 13 101 6 [1,0,0,4,0,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step8154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8155⟩, step8156⟩, True.intro⟩, step8157⟩, step8158⟩, step8159⟩, True.intro⟩, step8160⟩, True.intro⟩, step8161⟩, True.intro⟩
  decide +kernel

end Pure13L101
