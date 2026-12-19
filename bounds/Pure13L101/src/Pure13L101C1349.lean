import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38820 : Forces 13 101 9 [1,4,0,7,0,6,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step38821 : Forces 13 101 9 [1,4,8,7,0,6,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step38822 : Forces 13 101 9 [1,4,0,7,8,6,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step81335 : Forces 13 101 10 [1,4,0,7,0,6,8,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step81336 : Forces 13 101 10 [1,4,9,7,0,6,8,3,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step81337 : Forces 13 101 10 [1,4,0,7,9,6,8,3,0,0,0,2] [] Required := by
  refine priced 5002 [(151,p 0x32cb26250312718930a4944a484c818840c2),(43,p 0x32cb26250312718930a4944a482c518828c2),(582,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step81338 : Forces 13 101 10 [1,4,0,7,0,6,8,3,9,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step141974 : Forces 13 101 11 [1,4,0,7,0,6,8,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141975 : Forces 13 101 11 [1,4,10,7,0,6,8,3,0,9,0,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step141976 : Forces 13 101 11 [1,4,0,7,10,6,8,3,0,9,0,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step141977 : Forces 13 101 11 [1,4,0,7,0,6,8,3,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step383804 : Forces 13 101 14 [1,4,0,7,0,6,8,3,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383805 : Forces 13 101 14 [1,4,13,7,0,6,8,3,0,9,10,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step383806 : Forces 13 101 14 [1,4,0,7,13,6,8,3,0,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step383807 : Forces 13 101 14 [1,4,0,7,0,6,8,3,13,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step313118 : Forces 13 101 13 [1,4,0,7,0,6,8,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step383804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383805⟩, True.intro⟩, step383806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219891 : Forces 13 101 12 [1,4,0,7,0,6,8,3,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step313118
  decide +kernel

theorem step141978 : Forces 13 101 11 [1,4,0,7,0,6,8,3,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step219891
  decide +kernel

theorem step81339 : Forces 13 101 10 [1,4,0,7,0,6,8,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step141974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141975⟩, True.intro⟩, step141976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141977⟩, True.intro⟩, step141978⟩, True.intro⟩
  decide +kernel

theorem step81340 : Forces 13 101 10 [1,4,0,7,0,6,8,3,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38823 : Forces 13 101 9 [1,4,0,7,0,6,8,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81336⟩, True.intro⟩, step81337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81338⟩, step81339⟩, step81340⟩, True.intro⟩
  decide +kernel

theorem step81341 : Forces 13 101 10 [1,4,0,7,0,6,0,3,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81342 : Forces 13 101 10 [1,4,9,7,0,6,0,3,8,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step81343 : Forces 13 101 10 [1,4,0,7,9,6,0,3,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step81344 : Forces 13 101 10 [1,4,0,7,0,6,9,3,8,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step81345 : Forces 13 101 10 [1,4,0,7,0,6,0,3,8,9,0,2] [] Required := by
  refine priced 9999 [(53,p 0x3262d4316918b41930e62a494834518828c2),(692,p 0x3262d4316918b41324e62239482c518828c2),(372,p 0x3262d4316918b41324e61a31482c418820c2),(106,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step81346 : Forces 13 101 10 [1,4,0,7,0,6,0,3,8,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step38824 : Forces 13 101 9 [1,4,0,7,0,6,0,3,8,0,0,2] [] Required := by
  refine splitGap ?_ step81341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81342⟩, True.intro⟩, step81343⟩, True.intro⟩, step81344⟩, True.intro⟩, True.intro⟩, step81345⟩, step81346⟩, True.intro⟩
  decide +kernel

theorem step81347 : Forces 13 101 10 [1,4,0,7,0,6,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81348 : Forces 13 101 10 [1,4,9,7,0,6,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81349 : Forces 13 101 10 [1,4,0,7,9,6,0,3,0,8,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step141979 : Forces 13 101 11 [1,4,0,7,0,6,9,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141980 : Forces 13 101 11 [1,4,10,7,0,6,9,3,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step141981 : Forces 13 101 11 [1,4,0,7,10,6,9,3,0,8,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step141982 : Forces 13 101 11 [1,4,0,7,0,6,9,3,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step141983 : Forces 13 101 11 [1,4,0,7,0,6,9,3,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81350 : Forces 13 101 10 [1,4,0,7,0,6,9,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step141979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141980⟩, True.intro⟩, step141981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141982⟩, True.intro⟩, step141983⟩, True.intro⟩
  decide +kernel

theorem step81351 : Forces 13 101 10 [1,4,0,7,0,6,0,3,9,8,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step141984 : Forces 13 101 11 [1,4,0,7,0,6,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step141985 : Forces 13 101 11 [1,4,10,7,0,6,0,3,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step141986 : Forces 13 101 11 [1,4,0,7,10,6,0,3,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step141987 : Forces 13 101 11 [1,4,0,7,0,6,10,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step141988 : Forces 13 101 11 [1,4,0,7,0,6,0,3,10,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step81352 : Forces 13 101 10 [1,4,0,7,0,6,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step141984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141985⟩, True.intro⟩, step141986⟩, True.intro⟩, step141987⟩, True.intro⟩, step141988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38825 : Forces 13 101 9 [1,4,0,7,0,6,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81348⟩, True.intro⟩, step81349⟩, True.intro⟩, step81350⟩, True.intro⟩, step81351⟩, True.intro⟩, step81352⟩, True.intro⟩
  decide +kernel

theorem step81353 : Forces 13 101 10 [1,4,0,7,0,6,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81354 : Forces 13 101 10 [1,4,9,7,0,6,0,3,0,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step81355 : Forces 13 101 10 [1,4,0,7,9,6,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step219892 : Forces 13 101 12 [1,4,0,7,0,6,9,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step219893 : Forces 13 101 12 [1,4,11,7,0,6,9,3,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step219894 : Forces 13 101 12 [1,4,0,7,11,6,9,3,0,0,8,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step383808 : Forces 13 101 14 [1,4,0,7,0,6,9,3,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383809 : Forces 13 101 14 [1,4,13,7,0,6,9,3,11,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step383810 : Forces 13 101 14 [1,4,0,7,13,6,9,3,11,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step383811 : Forces 13 101 14 [1,4,0,7,0,6,9,3,11,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step313119 : Forces 13 101 13 [1,4,0,7,0,6,9,3,11,0,8,2] [] Required := by
  refine splitGap ?_ step383808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383809⟩, True.intro⟩, step383810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219895 : Forces 13 101 12 [1,4,0,7,0,6,9,3,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step313119
  decide +kernel

theorem step383812 : Forces 13 101 14 [1,4,0,7,0,6,9,3,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383813 : Forces 13 101 14 [1,4,13,7,0,6,9,3,0,11,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step383814 : Forces 13 101 14 [1,4,0,7,13,6,9,3,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step383815 : Forces 13 101 14 [1,4,0,7,0,6,9,3,13,11,8,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step313120 : Forces 13 101 13 [1,4,0,7,0,6,9,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step383812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383813⟩, True.intro⟩, step383814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219896 : Forces 13 101 12 [1,4,0,7,0,6,9,3,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step313120
  decide +kernel

theorem step141989 : Forces 13 101 11 [1,4,0,7,0,6,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step219892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219893⟩, True.intro⟩, step219894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219895⟩, step219896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81356 : Forces 13 101 10 [1,4,0,7,0,6,9,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141989
  decide +kernel

theorem step219897 : Forces 13 101 12 [1,4,0,7,0,6,0,3,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step383816 : Forces 13 101 14 [1,4,11,7,0,6,0,3,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step383817 : Forces 13 101 14 [1,4,11,7,13,6,0,3,9,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step383818 : Forces 13 101 14 [1,4,11,7,0,6,13,3,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step383819 : Forces 13 101 14 [1,4,11,7,0,6,0,3,9,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step313121 : Forces 13 101 13 [1,4,11,7,0,6,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step383816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383817⟩, True.intro⟩, step383818⟩, True.intro⟩, True.intro⟩, step383819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219898 : Forces 13 101 12 [1,4,11,7,0,6,0,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step313121
  decide +kernel

theorem step383820 : Forces 13 101 14 [1,4,0,7,11,6,0,3,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step383821 : Forces 13 101 14 [1,4,13,7,11,6,0,3,9,0,8,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step383822 : Forces 13 101 14 [1,4,0,7,11,6,13,3,9,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step421872 : Forces 13 101 15 [1,4,0,7,11,6,0,3,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step421873 : Forces 13 101 15 [1,4,14,7,11,6,0,3,9,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step421874 : Forces 13 101 15 [1,4,0,7,11,6,14,3,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step383823 : Forces 13 101 14 [1,4,0,7,11,6,0,3,9,13,8,2] [] Required := by
  refine splitGap ?_ step421872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313122 : Forces 13 101 13 [1,4,0,7,11,6,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step383820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383822⟩, True.intro⟩, True.intro⟩, step383823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219899 : Forces 13 101 12 [1,4,0,7,11,6,0,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step313122
  decide +kernel

theorem step383824 : Forces 13 101 14 [1,4,0,7,0,6,11,3,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383825 : Forces 13 101 14 [1,4,13,7,0,6,11,3,9,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step383826 : Forces 13 101 14 [1,4,0,7,13,6,11,3,9,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step383827 : Forces 13 101 14 [1,4,0,7,0,6,11,3,9,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step313123 : Forces 13 101 13 [1,4,0,7,0,6,11,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step383824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383825⟩, True.intro⟩, step383826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219900 : Forces 13 101 12 [1,4,0,7,0,6,11,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step313123
  decide +kernel

theorem step219901 : Forces 13 101 12 [1,4,0,7,0,6,0,3,9,11,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step141990 : Forces 13 101 11 [1,4,0,7,0,6,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step219897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219898⟩, True.intro⟩, step219899⟩, True.intro⟩, step219900⟩, True.intro⟩, True.intro⟩, step219901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81357 : Forces 13 101 10 [1,4,0,7,0,6,0,3,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141990
  decide +kernel

theorem step219902 : Forces 13 101 12 [1,4,0,7,0,6,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219903 : Forces 13 101 12 [1,4,11,7,0,6,0,3,0,9,8,2] [] Required := by
  refine priced 10001 [(769,p 0xb94941120e61e3148),(769,p 0xb94941120e61a3148),(770,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step219904 : Forces 13 101 12 [1,4,0,7,11,6,0,3,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step219905 : Forces 13 101 12 [1,4,0,7,0,6,11,3,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step313124 : Forces 13 101 13 [1,4,0,7,0,6,0,3,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step313125 : Forces 13 101 13 [1,4,12,7,0,6,0,3,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step313126 : Forces 13 101 13 [1,4,0,7,12,6,0,3,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step313127 : Forces 13 101 13 [1,4,0,7,0,6,12,3,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step219906 : Forces 13 101 12 [1,4,0,7,0,6,0,3,11,9,8,2] [] Required := by
  refine splitGap ?_ step313124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313125⟩, True.intro⟩, step313126⟩, True.intro⟩, step313127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141991 : Forces 13 101 11 [1,4,0,7,0,6,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step219902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219903⟩, True.intro⟩, step219904⟩, True.intro⟩, step219905⟩, True.intro⟩, step219906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81358 : Forces 13 101 10 [1,4,0,7,0,6,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step141991
  decide +kernel

theorem step38826 : Forces 13 101 9 [1,4,0,7,0,6,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81354⟩, True.intro⟩, step81355⟩, True.intro⟩, step81356⟩, True.intro⟩, step81357⟩, step81358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17428 : Forces 13 101 8 [1,4,0,7,0,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38821⟩, True.intro⟩, step38822⟩, True.intro⟩, step38823⟩, True.intro⟩, step38824⟩, step38825⟩, step38826⟩, True.intro⟩
  decide +kernel

theorem step38827 : Forces 13 101 9 [1,4,0,0,7,6,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step38828 : Forces 13 101 9 [1,4,8,0,7,6,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step38829 : Forces 13 101 9 [1,4,0,8,7,6,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step38830 : Forces 13 101 9 [1,4,0,0,7,6,8,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step38831 : Forces 13 101 9 [1,4,0,0,7,6,0,3,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step81359 : Forces 13 101 10 [1,4,0,0,7,6,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step81360 : Forces 13 101 10 [1,4,9,0,7,6,0,3,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step81361 : Forces 13 101 10 [1,4,0,9,7,6,0,3,0,8,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81362 : Forces 13 101 10 [1,4,0,0,7,6,9,3,0,8,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b515292812938d24318818c2),(1,p 0x64c5a8a92940d24318818c2)] ?_
  decide +kernel

theorem step81363 : Forces 13 101 10 [1,4,0,0,7,6,0,3,9,8,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step141992 : Forces 13 101 11 [1,4,0,0,7,6,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step313128 : Forces 13 101 13 [1,4,10,0,7,6,0,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step313129 : Forces 13 101 13 [1,4,10,12,7,6,0,3,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step313130 : Forces 13 101 13 [1,4,10,0,7,6,12,3,0,8,9,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step313131 : Forces 13 101 13 [1,4,10,0,7,6,0,3,12,8,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step219907 : Forces 13 101 12 [1,4,10,0,7,6,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step313128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313129⟩, True.intro⟩, True.intro⟩, step313130⟩, True.intro⟩, step313131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141993 : Forces 13 101 11 [1,4,10,0,7,6,0,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step219907
  decide +kernel

theorem step141994 : Forces 13 101 11 [1,4,0,10,7,6,0,3,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step141995 : Forces 13 101 11 [1,4,0,0,7,6,10,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step141996 : Forces 13 101 11 [1,4,0,0,7,6,0,3,10,8,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step81364 : Forces 13 101 10 [1,4,0,0,7,6,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step141992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141993⟩, step141994⟩, True.intro⟩, True.intro⟩, step141995⟩, True.intro⟩, step141996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38832 : Forces 13 101 9 [1,4,0,0,7,6,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81360⟩, step81361⟩, True.intro⟩, True.intro⟩, step81362⟩, True.intro⟩, step81363⟩, True.intro⟩, step81364⟩, True.intro⟩
  decide +kernel

theorem step81365 : Forces 13 101 10 [1,4,0,0,7,6,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step81366 : Forces 13 101 10 [1,4,9,0,7,6,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step81367 : Forces 13 101 10 [1,4,0,9,7,6,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step81368 : Forces 13 101 10 [1,4,0,0,7,6,9,3,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x653252812938d1c318818c2)] ?_
  decide +kernel

theorem step219908 : Forces 13 101 12 [1,4,0,0,7,6,0,3,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step421875 : Forces 13 101 15 [1,4,11,0,7,6,0,3,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step421876 : Forces 13 101 15 [1,4,11,14,7,6,0,3,9,0,8,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step421877 : Forces 13 101 15 [1,4,11,0,7,6,14,3,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step450065 : Forces 13 101 18 [1,4,11,0,7,6,0,3,9,14,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450066 : Forces 13 101 18 [1,4,11,17,7,6,0,3,9,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step450067 : Forces 13 101 18 [1,4,11,0,7,6,17,3,9,14,8,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step447574 : Forces 13 101 17 [1,4,11,0,7,6,0,3,9,14,8,2] [] Required := by
  refine splitGap ?_ step450065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450066⟩, True.intro⟩, True.intro⟩, step450067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440099 : Forces 13 101 16 [1,4,11,0,7,6,0,3,9,14,8,2] [] Required := by
  refine advance 0 3 ?_ step447574
  decide +kernel

theorem step421878 : Forces 13 101 15 [1,4,11,0,7,6,0,3,9,14,8,2] [] Required := by
  refine advance 1 3 ?_ step440099
  decide +kernel

theorem step383828 : Forces 13 101 14 [1,4,11,0,7,6,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step421875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421876⟩, True.intro⟩, True.intro⟩, step421877⟩, True.intro⟩, True.intro⟩, step421878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313132 : Forces 13 101 13 [1,4,11,0,7,6,0,3,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step383828
  decide +kernel

theorem step219909 : Forces 13 101 12 [1,4,11,0,7,6,0,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step313132
  decide +kernel

theorem step219910 : Forces 13 101 12 [1,4,0,11,7,6,0,3,9,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step219911 : Forces 13 101 12 [1,4,0,0,7,6,11,3,9,0,8,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520628e314614a2933c618830c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step421879 : Forces 13 101 15 [1,4,0,0,7,6,0,3,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step421880 : Forces 13 101 15 [1,4,14,0,7,6,0,3,9,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step421881 : Forces 13 101 15 [1,4,0,14,7,6,0,3,9,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step421882 : Forces 13 101 15 [1,4,0,0,7,6,14,3,9,11,8,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step383829 : Forces 13 101 14 [1,4,0,0,7,6,0,3,9,11,8,2] [] Required := by
  refine splitGap ?_ step421879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421880⟩, step421881⟩, True.intro⟩, True.intro⟩, step421882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313133 : Forces 13 101 13 [1,4,0,0,7,6,0,3,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step383829
  decide +kernel

theorem step219912 : Forces 13 101 12 [1,4,0,0,7,6,0,3,9,11,8,2] [] Required := by
  refine advance 7 9 ?_ step313133
  decide +kernel

theorem step141997 : Forces 13 101 11 [1,4,0,0,7,6,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step219908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219909⟩, step219910⟩, True.intro⟩, True.intro⟩, step219911⟩, True.intro⟩, True.intro⟩, step219912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81369 : Forces 13 101 10 [1,4,0,0,7,6,0,3,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141997
  decide +kernel

theorem step219913 : Forces 13 101 12 [1,4,0,0,7,6,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step313134 : Forces 13 101 13 [1,4,11,0,7,6,0,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step313135 : Forces 13 101 13 [1,4,11,12,7,6,0,3,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step313136 : Forces 13 101 13 [1,4,11,0,7,6,12,3,0,9,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step313137 : Forces 13 101 13 [1,4,11,0,7,6,0,3,12,9,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step219914 : Forces 13 101 12 [1,4,11,0,7,6,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step313134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313135⟩, True.intro⟩, True.intro⟩, step313136⟩, True.intro⟩, step313137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313138 : Forces 13 101 13 [1,4,0,11,7,6,0,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313139 : Forces 13 101 13 [1,4,12,11,7,6,0,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step313140 : Forces 13 101 13 [1,4,0,11,7,6,12,3,0,9,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step313141 : Forces 13 101 13 [1,4,0,11,7,6,0,3,12,9,8,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step219915 : Forces 13 101 12 [1,4,0,11,7,6,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step313138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313140⟩, True.intro⟩, step313141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219916 : Forces 13 101 12 [1,4,0,0,7,6,11,3,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step313142 : Forces 13 101 13 [1,4,0,0,7,6,0,3,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step313143 : Forces 13 101 13 [1,4,12,0,7,6,0,3,11,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step313144 : Forces 13 101 13 [1,4,0,12,7,6,0,3,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step313145 : Forces 13 101 13 [1,4,0,0,7,6,12,3,11,9,8,2] [] Required := by
  refine collision 4 8 8 11 28 ?_
  decide +kernel

theorem step219917 : Forces 13 101 12 [1,4,0,0,7,6,0,3,11,9,8,2] [] Required := by
  refine splitGap ?_ step313142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313143⟩, step313144⟩, True.intro⟩, True.intro⟩, step313145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141998 : Forces 13 101 11 [1,4,0,0,7,6,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step219913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219914⟩, step219915⟩, True.intro⟩, True.intro⟩, step219916⟩, True.intro⟩, step219917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81370 : Forces 13 101 10 [1,4,0,0,7,6,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step141998
  decide +kernel

theorem step38833 : Forces 13 101 9 [1,4,0,0,7,6,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81366⟩, step81367⟩, True.intro⟩, True.intro⟩, step81368⟩, True.intro⟩, step81369⟩, step81370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17429 : Forces 13 101 8 [1,4,0,0,7,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38828⟩, step38829⟩, True.intro⟩, True.intro⟩, step38830⟩, True.intro⟩, step38831⟩, step38832⟩, step38833⟩, True.intro⟩
  decide +kernel

theorem step38834 : Forces 13 101 9 [1,4,0,0,0,6,7,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step38835 : Forces 13 101 9 [1,4,8,0,0,6,7,3,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step38836 : Forces 13 101 9 [1,4,0,8,0,6,7,3,0,0,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x65954a4a04a4e252622314824418820c2),(1666,p 0x325294)] ?_
  decide +kernel

theorem step38837 : Forces 13 101 9 [1,4,0,0,8,6,7,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step38838 : Forces 13 101 9 [1,4,0,0,0,6,7,3,8,0,0,2] [] Required := by
  refine priced 9997 [(119,p 0x659314918a40c51c628c55344818840c2),(238,p 0x32c96a48a520528e44f24418820c2),(833,p 0x32c94a48a520528e44b24418820c2),(1429,p 0x64a52859218c6)] ?_
  decide +kernel

theorem step81371 : Forces 13 101 10 [1,4,0,0,0,6,7,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step81372 : Forces 13 101 10 [1,4,9,0,0,6,7,3,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step81373 : Forces 13 101 10 [1,4,0,9,0,6,7,3,0,8,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d45ca4a0524e252622314824418820c2),(1111,p 0x19316a2a5250252722314824418820c2),(2777,p 0x5ad6)] ?_
  decide +kernel

theorem step81374 : Forces 13 101 10 [1,4,0,0,9,6,7,3,0,8,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b515292812938d24318818c2),(1,p 0x64c5a8a92940d24318818c2)] ?_
  decide +kernel

theorem step81375 : Forces 13 101 10 [1,4,0,0,0,6,7,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step81376 : Forces 13 101 10 [1,4,0,0,0,6,7,3,0,8,9,2] [] Required := by
  refine priced 9999 [(476,p 0xc98940a49c4a4c44d24418820c2),(2381,p 0x264a5034b1c318818c2),(2381,p 0x2108)] ?_
  decide +kernel

theorem step38839 : Forces 13 101 9 [1,4,0,0,0,6,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81372⟩, step81373⟩, step81374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81375⟩, True.intro⟩, step81376⟩, True.intro⟩
  decide +kernel

theorem step38840 : Forces 13 101 9 [1,4,0,0,0,6,7,3,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17430 : Forces 13 101 8 [1,4,0,0,0,6,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38835⟩, step38836⟩, step38837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38838⟩, step38839⟩, step38840⟩, True.intro⟩
  decide +kernel

theorem step38841 : Forces 13 101 9 [1,4,0,0,0,6,0,3,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step38842 : Forces 13 101 9 [1,4,8,0,0,6,0,3,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a41524e62268c41852082902),(834,p 0x32529420e7162108),(833,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step81377 : Forces 13 101 10 [1,4,0,8,0,6,0,3,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81378 : Forces 13 101 10 [1,4,9,8,0,6,0,3,7,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step81379 : Forces 13 101 10 [1,4,0,8,9,6,0,3,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step81380 : Forces 13 101 10 [1,4,0,8,0,6,9,3,7,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step81381 : Forces 13 101 10 [1,4,0,8,0,6,0,3,7,9,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step313146 : Forces 13 101 13 [1,4,0,8,0,6,0,3,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step383830 : Forces 13 101 14 [1,4,12,8,0,6,0,3,7,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step383831 : Forces 13 101 14 [1,4,12,8,13,6,0,3,7,0,9,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step383832 : Forces 13 101 14 [1,4,12,8,0,6,13,3,7,0,9,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step383833 : Forces 13 101 14 [1,4,12,8,0,6,0,3,7,13,9,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step313147 : Forces 13 101 13 [1,4,12,8,0,6,0,3,7,0,9,2] [] Required := by
  refine splitGap ?_ step383830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383831⟩, True.intro⟩, step383832⟩, True.intro⟩, True.intro⟩, step383833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313148 : Forces 13 101 13 [1,4,0,8,12,6,0,3,7,0,9,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c834618830c2),(2,p 0xc98a48c520a92730839439c834518828c2),(2,p 0x64c524629054939841ca2c518828c2)] ?_
  decide +kernel

theorem step313149 : Forces 13 101 13 [1,4,0,8,0,6,12,3,7,0,9,2] [] Required := by
  refine priced 9999 [(451,p 0xc98a48c520628e294626414834618830c2),(75,p 0x64c524629029472231482c418820c2),(677,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step313150 : Forces 13 101 13 [1,4,0,8,0,6,0,3,7,12,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step219918 : Forces 13 101 12 [1,4,0,8,0,6,0,3,7,0,9,2] [] Required := by
  refine splitGap ?_ step313146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313147⟩, True.intro⟩, step313148⟩, True.intro⟩, step313149⟩, True.intro⟩, True.intro⟩, step313150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141999 : Forces 13 101 11 [1,4,0,8,0,6,0,3,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step219918
  decide +kernel

theorem step81382 : Forces 13 101 10 [1,4,0,8,0,6,0,3,7,0,9,2] [] Required := by
  refine advance 7 9 ?_ step141999
  decide +kernel

theorem step38843 : Forces 13 101 9 [1,4,0,8,0,6,0,3,7,0,0,2] [] Required := by
  refine splitGap ?_ step81377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81378⟩, True.intro⟩, step81379⟩, True.intro⟩, step81380⟩, True.intro⟩, True.intro⟩, step81381⟩, step81382⟩, True.intro⟩
  decide +kernel

theorem step38844 : Forces 13 101 9 [1,4,0,0,8,6,0,3,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step38845 : Forces 13 101 9 [1,4,0,0,0,6,8,3,7,0,0,2] [] Required := by
  refine priced 9997 [(119,p 0x659314918a40c51c628c55344818840c2),(238,p 0x32c96a48a520528e44f24418820c2),(833,p 0x32c94a48a520528e44b24418820c2),(1429,p 0x64a52859218c6)] ?_
  decide +kernel

theorem step38846 : Forces 13 101 9 [1,4,0,0,0,6,0,3,7,8,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step38847 : Forces 13 101 9 [1,4,0,0,0,6,0,3,7,0,8,2] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step17431 : Forces 13 101 8 [1,4,0,0,0,6,0,3,7,0,0,2] [] Required := by
  refine splitGap ?_ step38841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38842⟩, step38843⟩, step38844⟩, True.intro⟩, step38845⟩, True.intro⟩, True.intro⟩, step38846⟩, step38847⟩, True.intro⟩
  decide +kernel

end Pure13L101
