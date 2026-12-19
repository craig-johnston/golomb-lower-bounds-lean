import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step152038 : Forces 13 101 11 [1,6,0,8,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step232341 : Forces 13 101 12 [1,6,10,8,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step327050 : Forces 13 101 13 [1,6,10,8,11,9,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step327051 : Forces 13 101 13 [1,6,10,8,11,9,12,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327052 : Forces 13 101 13 [1,6,10,8,11,9,0,4,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step327053 : Forces 13 101 13 [1,6,10,8,11,9,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232342 : Forces 13 101 12 [1,6,10,8,11,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327051⟩, True.intro⟩, step327052⟩, step327053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232343 : Forces 13 101 12 [1,6,10,8,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step327054 : Forces 13 101 13 [1,6,10,8,0,9,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step393137 : Forces 13 101 14 [1,6,10,8,12,9,0,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393138 : Forces 13 101 14 [1,6,10,8,12,9,13,4,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393139 : Forces 13 101 14 [1,6,10,8,12,9,0,4,11,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step327055 : Forces 13 101 13 [1,6,10,8,12,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393138⟩, True.intro⟩, True.intro⟩, step393139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327056 : Forces 13 101 13 [1,6,10,8,0,9,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327057 : Forces 13 101 13 [1,6,10,8,0,9,0,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232344 : Forces 13 101 12 [1,6,10,8,0,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327055⟩, True.intro⟩, step327056⟩, True.intro⟩, True.intro⟩, step327057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232345 : Forces 13 101 12 [1,6,10,8,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152039 : Forces 13 101 11 [1,6,10,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232342⟩, True.intro⟩, step232343⟩, True.intro⟩, step232344⟩, step232345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232346 : Forces 13 101 12 [1,6,0,8,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step232347 : Forces 13 101 12 [1,6,11,8,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step327058 : Forces 13 101 13 [1,6,0,8,10,9,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327059 : Forces 13 101 13 [1,6,12,8,10,9,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step327060 : Forces 13 101 13 [1,6,0,8,10,9,11,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327061 : Forces 13 101 13 [1,6,0,8,10,9,11,4,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232348 : Forces 13 101 12 [1,6,0,8,10,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327060⟩, step327061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327062 : Forces 13 101 13 [1,6,0,8,10,9,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327063 : Forces 13 101 13 [1,6,12,8,10,9,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327064 : Forces 13 101 13 [1,6,0,8,10,9,12,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327065 : Forces 13 101 13 [1,6,0,8,10,9,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232349 : Forces 13 101 12 [1,6,0,8,10,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327064⟩, True.intro⟩, True.intro⟩, step327065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327066 : Forces 13 101 13 [1,6,0,8,10,9,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327067 : Forces 13 101 13 [1,6,12,8,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327068 : Forces 13 101 13 [1,6,0,8,10,9,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step327069 : Forces 13 101 13 [1,6,0,8,10,9,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232350 : Forces 13 101 12 [1,6,0,8,10,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327068⟩, True.intro⟩, step327069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152040 : Forces 13 101 11 [1,6,0,8,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232348⟩, True.intro⟩, step232349⟩, step232350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232351 : Forces 13 101 12 [1,6,0,8,0,9,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step232352 : Forces 13 101 12 [1,6,11,8,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step232353 : Forces 13 101 12 [1,6,0,8,11,9,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step327070 : Forces 13 101 13 [1,6,0,8,0,9,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327071 : Forces 13 101 13 [1,6,12,8,0,9,10,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step393140 : Forces 13 101 14 [1,6,0,8,12,9,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393141 : Forces 13 101 14 [1,6,13,8,12,9,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step393142 : Forces 13 101 14 [1,6,0,8,12,9,10,4,11,13,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step327072 : Forces 13 101 13 [1,6,0,8,12,9,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327073 : Forces 13 101 13 [1,6,0,8,0,9,10,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232354 : Forces 13 101 12 [1,6,0,8,0,9,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327071⟩, True.intro⟩, step327072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232355 : Forces 13 101 12 [1,6,0,8,0,9,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152041 : Forces 13 101 11 [1,6,0,8,0,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232352⟩, True.intro⟩, step232353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232354⟩, step232355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232356 : Forces 13 101 12 [1,6,0,8,0,9,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327074 : Forces 13 101 13 [1,6,11,8,0,9,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step393143 : Forces 13 101 14 [1,6,11,8,12,9,0,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393144 : Forces 13 101 14 [1,6,11,8,12,9,13,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393145 : Forces 13 101 14 [1,6,11,8,12,9,0,4,10,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327075 : Forces 13 101 13 [1,6,11,8,12,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393144⟩, True.intro⟩, True.intro⟩, step393145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327076 : Forces 13 101 13 [1,6,11,8,0,9,12,4,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step327077 : Forces 13 101 13 [1,6,11,8,0,9,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232357 : Forces 13 101 12 [1,6,11,8,0,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327075⟩, True.intro⟩, step327076⟩, True.intro⟩, True.intro⟩, step327077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327078 : Forces 13 101 13 [1,6,0,8,11,9,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327079 : Forces 13 101 13 [1,6,12,8,11,9,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step393146 : Forces 13 101 14 [1,6,0,8,11,9,12,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393147 : Forces 13 101 14 [1,6,13,8,11,9,12,4,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step393148 : Forces 13 101 14 [1,6,0,8,11,9,12,4,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step327080 : Forces 13 101 13 [1,6,0,8,11,9,12,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327081 : Forces 13 101 13 [1,6,0,8,11,9,0,4,10,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step232358 : Forces 13 101 12 [1,6,0,8,11,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327080⟩, True.intro⟩, True.intro⟩, step327081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327082 : Forces 13 101 13 [1,6,0,8,0,9,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327083 : Forces 13 101 13 [1,6,12,8,0,9,11,4,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step327084 : Forces 13 101 13 [1,6,0,8,12,9,11,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step327085 : Forces 13 101 13 [1,6,0,8,0,9,11,4,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232359 : Forces 13 101 12 [1,6,0,8,0,9,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327083⟩, True.intro⟩, step327084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232360 : Forces 13 101 12 [1,6,0,8,0,9,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152042 : Forces 13 101 11 [1,6,0,8,0,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232357⟩, True.intro⟩, step232358⟩, True.intro⟩, step232359⟩, True.intro⟩, True.intro⟩, step232360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232361 : Forces 13 101 12 [1,6,0,8,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327086 : Forces 13 101 13 [1,6,11,8,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step427551 : Forces 13 101 15 [1,6,11,8,12,9,0,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step427552 : Forces 13 101 15 [1,6,11,8,12,9,14,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step427553 : Forces 13 101 15 [1,6,11,8,12,9,0,4,14,10,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step393149 : Forces 13 101 14 [1,6,11,8,12,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step427551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427552⟩, True.intro⟩, step427553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327087 : Forces 13 101 13 [1,6,11,8,12,9,0,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393149
  decide +kernel

theorem step327088 : Forces 13 101 13 [1,6,11,8,0,9,12,4,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step327089 : Forces 13 101 13 [1,6,11,8,0,9,0,4,12,10,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step232362 : Forces 13 101 12 [1,6,11,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327087⟩, True.intro⟩, step327088⟩, True.intro⟩, step327089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327090 : Forces 13 101 13 [1,6,0,8,11,9,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327091 : Forces 13 101 13 [1,6,12,8,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step427554 : Forces 13 101 15 [1,6,0,8,11,9,12,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427555 : Forces 13 101 15 [1,6,14,8,11,9,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step427556 : Forces 13 101 15 [1,6,0,8,11,9,12,4,14,10,3,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step393150 : Forces 13 101 14 [1,6,0,8,11,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step427554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327092 : Forces 13 101 13 [1,6,0,8,11,9,12,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393150
  decide +kernel

theorem step327093 : Forces 13 101 13 [1,6,0,8,11,9,0,4,12,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step232363 : Forces 13 101 12 [1,6,0,8,11,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327092⟩, True.intro⟩, step327093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232364 : Forces 13 101 12 [1,6,0,8,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step232365 : Forces 13 101 12 [1,6,0,8,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152043 : Forces 13 101 11 [1,6,0,8,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step232361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232362⟩, True.intro⟩, step232363⟩, True.intro⟩, step232364⟩, True.intro⟩, step232365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89395 : Forces 13 101 10 [1,6,0,8,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152039⟩, True.intro⟩, step152040⟩, True.intro⟩, step152041⟩, True.intro⟩, step152042⟩, step152043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152044 : Forces 13 101 11 [1,6,0,8,0,0,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step232366 : Forces 13 101 12 [1,6,10,8,0,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step327094 : Forces 13 101 13 [1,6,10,8,11,0,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step327095 : Forces 13 101 13 [1,6,10,8,11,12,9,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step327096 : Forces 13 101 13 [1,6,10,8,11,0,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step327097 : Forces 13 101 13 [1,6,10,8,11,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232367 : Forces 13 101 12 [1,6,10,8,11,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327095⟩, True.intro⟩, True.intro⟩, step327096⟩, step327097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232368 : Forces 13 101 12 [1,6,10,8,0,11,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step232369 : Forces 13 101 12 [1,6,10,8,0,0,9,4,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step232370 : Forces 13 101 12 [1,6,10,8,0,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152045 : Forces 13 101 11 [1,6,10,8,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232367⟩, step232368⟩, True.intro⟩, True.intro⟩, step232369⟩, step232370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232371 : Forces 13 101 12 [1,6,0,8,10,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step232372 : Forces 13 101 12 [1,6,11,8,10,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step327098 : Forces 13 101 13 [1,6,0,8,10,11,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327099 : Forces 13 101 13 [1,6,12,8,10,11,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step427557 : Forces 13 101 15 [1,6,0,8,10,11,9,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427558 : Forces 13 101 15 [1,6,14,8,10,11,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step427559 : Forces 13 101 15 [1,6,0,8,10,11,9,4,12,14,3,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step393151 : Forces 13 101 14 [1,6,0,8,10,11,9,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step427557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327100 : Forces 13 101 13 [1,6,0,8,10,11,9,4,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393151
  decide +kernel

theorem step427560 : Forces 13 101 15 [1,6,0,8,10,11,9,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427561 : Forces 13 101 15 [1,6,14,8,10,11,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step427562 : Forces 13 101 15 [1,6,0,8,10,11,9,4,14,12,3,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step393152 : Forces 13 101 14 [1,6,0,8,10,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step427560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327101 : Forces 13 101 13 [1,6,0,8,10,11,9,4,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step393152
  decide +kernel

theorem step232373 : Forces 13 101 12 [1,6,0,8,10,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327100⟩, step327101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327102 : Forces 13 101 13 [1,6,0,8,10,0,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327103 : Forces 13 101 13 [1,6,12,8,10,0,9,4,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step427563 : Forces 13 101 15 [1,6,0,8,10,12,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427564 : Forces 13 101 15 [1,6,14,8,10,12,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step427565 : Forces 13 101 15 [1,6,0,8,10,12,9,4,11,14,3,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step393153 : Forces 13 101 14 [1,6,0,8,10,12,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327104 : Forces 13 101 13 [1,6,0,8,10,12,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393153
  decide +kernel

theorem step327105 : Forces 13 101 13 [1,6,0,8,10,0,9,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232374 : Forces 13 101 12 [1,6,0,8,10,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327103⟩, True.intro⟩, True.intro⟩, step327104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327106 : Forces 13 101 13 [1,6,0,8,10,0,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step327107 : Forces 13 101 13 [1,6,12,8,10,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step442710 : Forces 13 101 16 [1,6,0,8,10,12,9,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442711 : Forces 13 101 16 [1,6,15,8,10,12,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step442712 : Forces 13 101 16 [1,6,0,8,10,12,9,4,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step427566 : Forces 13 101 15 [1,6,0,8,10,12,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393154 : Forces 13 101 14 [1,6,0,8,10,12,9,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427566
  decide +kernel

theorem step327108 : Forces 13 101 13 [1,6,0,8,10,12,9,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step393154
  decide +kernel

theorem step327109 : Forces 13 101 13 [1,6,0,8,10,0,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232375 : Forces 13 101 12 [1,6,0,8,10,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327107⟩, True.intro⟩, True.intro⟩, step327108⟩, True.intro⟩, True.intro⟩, step327109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152046 : Forces 13 101 11 [1,6,0,8,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232372⟩, True.intro⟩, True.intro⟩, step232373⟩, True.intro⟩, True.intro⟩, step232374⟩, step232375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232376 : Forces 13 101 12 [1,6,0,8,0,10,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step232377 : Forces 13 101 12 [1,6,11,8,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step232378 : Forces 13 101 12 [1,6,0,8,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step327110 : Forces 13 101 13 [1,6,0,8,0,10,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327111 : Forces 13 101 13 [1,6,12,8,0,10,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step427567 : Forces 13 101 15 [1,6,0,8,12,10,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427568 : Forces 13 101 15 [1,6,14,8,12,10,9,4,11,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step427569 : Forces 13 101 15 [1,6,0,8,12,10,9,4,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393155 : Forces 13 101 14 [1,6,0,8,12,10,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327112 : Forces 13 101 13 [1,6,0,8,12,10,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393155
  decide +kernel

theorem step327113 : Forces 13 101 13 [1,6,0,8,0,10,9,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232379 : Forces 13 101 12 [1,6,0,8,0,10,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327111⟩, True.intro⟩, step327112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327114 : Forces 13 101 13 [1,6,0,8,0,10,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step327115 : Forces 13 101 13 [1,6,12,8,0,10,9,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step442713 : Forces 13 101 16 [1,6,0,8,12,10,9,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442714 : Forces 13 101 16 [1,6,15,8,12,10,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step442715 : Forces 13 101 16 [1,6,0,8,12,10,9,4,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step427570 : Forces 13 101 15 [1,6,0,8,12,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393156 : Forces 13 101 14 [1,6,0,8,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427570
  decide +kernel

theorem step327116 : Forces 13 101 13 [1,6,0,8,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step393156
  decide +kernel

theorem step327117 : Forces 13 101 13 [1,6,0,8,0,10,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232380 : Forces 13 101 12 [1,6,0,8,0,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327115⟩, True.intro⟩, step327116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152047 : Forces 13 101 11 [1,6,0,8,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232377⟩, True.intro⟩, step232378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232379⟩, step232380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232381 : Forces 13 101 12 [1,6,0,8,0,0,9,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step327118 : Forces 13 101 13 [1,6,11,8,0,0,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step442716 : Forces 13 101 16 [1,6,11,8,12,0,9,4,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442717 : Forces 13 101 16 [1,6,11,8,12,15,9,4,10,0,3,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step442718 : Forces 13 101 16 [1,6,11,8,12,0,9,4,10,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step427571 : Forces 13 101 15 [1,6,11,8,12,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step442716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393157 : Forces 13 101 14 [1,6,11,8,12,0,9,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427571
  decide +kernel

theorem step327119 : Forces 13 101 13 [1,6,11,8,12,0,9,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393157
  decide +kernel

theorem step327120 : Forces 13 101 13 [1,6,11,8,0,12,9,4,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step327121 : Forces 13 101 13 [1,6,11,8,0,0,9,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232382 : Forces 13 101 12 [1,6,11,8,0,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327119⟩, step327120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327122 : Forces 13 101 13 [1,6,0,8,11,0,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327123 : Forces 13 101 13 [1,6,12,8,11,0,9,4,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step327124 : Forces 13 101 13 [1,6,0,8,11,12,9,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step327125 : Forces 13 101 13 [1,6,0,8,11,0,9,4,10,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step232383 : Forces 13 101 12 [1,6,0,8,11,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327123⟩, True.intro⟩, True.intro⟩, step327124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327126 : Forces 13 101 13 [1,6,0,8,0,11,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327127 : Forces 13 101 13 [1,6,12,8,0,11,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step327128 : Forces 13 101 13 [1,6,0,8,12,11,9,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step327129 : Forces 13 101 13 [1,6,0,8,0,11,9,4,10,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step232384 : Forces 13 101 12 [1,6,0,8,0,11,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327127⟩, True.intro⟩, step327128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232385 : Forces 13 101 12 [1,6,0,8,0,0,9,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152048 : Forces 13 101 11 [1,6,0,8,0,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232382⟩, True.intro⟩, step232383⟩, step232384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152049 : Forces 13 101 11 [1,6,0,8,0,0,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89396 : Forces 13 101 10 [1,6,0,8,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152045⟩, True.intro⟩, step152046⟩, step152047⟩, True.intro⟩, True.intro⟩, step152048⟩, step152049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152050 : Forces 13 101 11 [1,6,0,8,0,0,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step232386 : Forces 13 101 12 [1,6,10,8,0,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step327130 : Forces 13 101 13 [1,6,10,8,11,0,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427572 : Forces 13 101 15 [1,6,10,8,11,12,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427573 : Forces 13 101 15 [1,6,10,8,11,12,14,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step427574 : Forces 13 101 15 [1,6,10,8,11,12,0,4,9,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393158 : Forces 13 101 14 [1,6,10,8,11,12,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427573⟩, True.intro⟩, True.intro⟩, step427574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327131 : Forces 13 101 13 [1,6,10,8,11,12,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393158
  decide +kernel

theorem step327132 : Forces 13 101 13 [1,6,10,8,11,0,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step327133 : Forces 13 101 13 [1,6,10,8,11,0,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232387 : Forces 13 101 12 [1,6,10,8,11,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327131⟩, step327132⟩, True.intro⟩, True.intro⟩, step327133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327134 : Forces 13 101 13 [1,6,10,8,0,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427575 : Forces 13 101 15 [1,6,10,8,12,11,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427576 : Forces 13 101 15 [1,6,10,8,12,11,14,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step427577 : Forces 13 101 15 [1,6,10,8,12,11,0,4,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393159 : Forces 13 101 14 [1,6,10,8,12,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427576⟩, True.intro⟩, True.intro⟩, step427577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327135 : Forces 13 101 13 [1,6,10,8,12,11,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393159
  decide +kernel

theorem step327136 : Forces 13 101 13 [1,6,10,8,0,11,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step327137 : Forces 13 101 13 [1,6,10,8,0,11,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232388 : Forces 13 101 12 [1,6,10,8,0,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327135⟩, True.intro⟩, step327136⟩, True.intro⟩, True.intro⟩, step327137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232389 : Forces 13 101 12 [1,6,10,8,0,0,11,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step232390 : Forces 13 101 12 [1,6,10,8,0,0,0,4,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152051 : Forces 13 101 11 [1,6,10,8,0,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232387⟩, step232388⟩, step232389⟩, True.intro⟩, True.intro⟩, step232390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232391 : Forces 13 101 12 [1,6,0,8,10,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step232392 : Forces 13 101 12 [1,6,11,8,10,0,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step327138 : Forces 13 101 13 [1,6,0,8,10,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327139 : Forces 13 101 13 [1,6,12,8,10,11,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step427578 : Forces 13 101 15 [1,6,0,8,10,11,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427579 : Forces 13 101 15 [1,6,14,8,10,11,12,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step427580 : Forces 13 101 15 [1,6,0,8,10,11,12,4,9,14,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step393160 : Forces 13 101 14 [1,6,0,8,10,11,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327140 : Forces 13 101 13 [1,6,0,8,10,11,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393160
  decide +kernel

theorem step327141 : Forces 13 101 13 [1,6,0,8,10,11,0,4,9,12,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step232393 : Forces 13 101 12 [1,6,0,8,10,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327140⟩, True.intro⟩, True.intro⟩, step327141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327142 : Forces 13 101 13 [1,6,0,8,10,0,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327143 : Forces 13 101 13 [1,6,12,8,10,0,11,4,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step427581 : Forces 13 101 15 [1,6,0,8,10,12,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427582 : Forces 13 101 15 [1,6,14,8,10,12,11,4,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step427583 : Forces 13 101 15 [1,6,0,8,10,12,11,4,9,14,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step393161 : Forces 13 101 14 [1,6,0,8,10,12,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327144 : Forces 13 101 13 [1,6,0,8,10,12,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393161
  decide +kernel

theorem step327145 : Forces 13 101 13 [1,6,0,8,10,0,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232394 : Forces 13 101 12 [1,6,0,8,10,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327143⟩, True.intro⟩, True.intro⟩, step327144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232395 : Forces 13 101 12 [1,6,0,8,10,0,0,4,9,11,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] ?_
  decide +kernel

theorem step152052 : Forces 13 101 11 [1,6,0,8,10,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232392⟩, True.intro⟩, True.intro⟩, step232393⟩, step232394⟩, True.intro⟩, True.intro⟩, step232395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232396 : Forces 13 101 12 [1,6,0,8,0,10,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327146 : Forces 13 101 13 [1,6,11,8,0,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427584 : Forces 13 101 15 [1,6,11,8,12,10,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427585 : Forces 13 101 15 [1,6,11,8,12,10,14,4,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step427586 : Forces 13 101 15 [1,6,11,8,12,10,0,4,9,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393162 : Forces 13 101 14 [1,6,11,8,12,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427585⟩, True.intro⟩, True.intro⟩, step427586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327147 : Forces 13 101 13 [1,6,11,8,12,10,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393162
  decide +kernel

theorem step327148 : Forces 13 101 13 [1,6,11,8,0,10,12,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step327149 : Forces 13 101 13 [1,6,11,8,0,10,0,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232397 : Forces 13 101 12 [1,6,11,8,0,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327147⟩, True.intro⟩, step327148⟩, True.intro⟩, True.intro⟩, step327149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327150 : Forces 13 101 13 [1,6,0,8,11,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327151 : Forces 13 101 13 [1,6,12,8,11,10,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step427587 : Forces 13 101 15 [1,6,0,8,11,10,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427588 : Forces 13 101 15 [1,6,14,8,11,10,12,4,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step427589 : Forces 13 101 15 [1,6,0,8,11,10,12,4,9,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393163 : Forces 13 101 14 [1,6,0,8,11,10,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327152 : Forces 13 101 13 [1,6,0,8,11,10,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393163
  decide +kernel

theorem step327153 : Forces 13 101 13 [1,6,0,8,11,10,0,4,9,12,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step232398 : Forces 13 101 12 [1,6,0,8,11,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327152⟩, True.intro⟩, True.intro⟩, step327153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327154 : Forces 13 101 13 [1,6,0,8,0,10,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427590 : Forces 13 101 15 [1,6,12,8,0,10,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427591 : Forces 13 101 15 [1,6,12,8,14,10,11,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step427592 : Forces 13 101 15 [1,6,12,8,0,10,11,4,9,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step393164 : Forces 13 101 14 [1,6,12,8,0,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327155 : Forces 13 101 13 [1,6,12,8,0,10,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393164
  decide +kernel

theorem step427593 : Forces 13 101 15 [1,6,0,8,12,10,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427594 : Forces 13 101 15 [1,6,14,8,12,10,11,4,9,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step427595 : Forces 13 101 15 [1,6,0,8,12,10,11,4,9,14,3,2] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step393165 : Forces 13 101 14 [1,6,0,8,12,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327156 : Forces 13 101 13 [1,6,0,8,12,10,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393165
  decide +kernel

theorem step327157 : Forces 13 101 13 [1,6,0,8,0,10,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232399 : Forces 13 101 12 [1,6,0,8,0,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327155⟩, True.intro⟩, step327156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232400 : Forces 13 101 12 [1,6,0,8,0,10,0,4,9,11,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1320e61e314824418820c2),(3333,p 0xe738529418c6),(1112,p 0x294a)] ?_
  decide +kernel

theorem step152053 : Forces 13 101 11 [1,6,0,8,0,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232397⟩, True.intro⟩, step232398⟩, True.intro⟩, step232399⟩, True.intro⟩, True.intro⟩, step232400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232401 : Forces 13 101 12 [1,6,0,8,0,0,10,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step327158 : Forces 13 101 13 [1,6,11,8,0,0,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step442719 : Forces 13 101 16 [1,6,11,8,12,0,10,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442720 : Forces 13 101 16 [1,6,11,8,12,15,10,4,9,0,3,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step442721 : Forces 13 101 16 [1,6,11,8,12,0,10,4,9,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step427596 : Forces 13 101 15 [1,6,11,8,12,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393166 : Forces 13 101 14 [1,6,11,8,12,0,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427596
  decide +kernel

theorem step327159 : Forces 13 101 13 [1,6,11,8,12,0,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393166
  decide +kernel

theorem step327160 : Forces 13 101 13 [1,6,11,8,0,12,10,4,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step327161 : Forces 13 101 13 [1,6,11,8,0,0,10,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232402 : Forces 13 101 12 [1,6,11,8,0,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327159⟩, step327160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327162 : Forces 13 101 13 [1,6,0,8,11,0,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327163 : Forces 13 101 13 [1,6,12,8,11,0,10,4,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step327164 : Forces 13 101 13 [1,6,0,8,11,12,10,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step327165 : Forces 13 101 13 [1,6,0,8,11,0,10,4,9,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step232403 : Forces 13 101 12 [1,6,0,8,11,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327163⟩, True.intro⟩, True.intro⟩, step327164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327166 : Forces 13 101 13 [1,6,0,8,0,11,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step442722 : Forces 13 101 16 [1,6,12,8,0,11,10,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442723 : Forces 13 101 16 [1,6,12,8,15,11,10,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step442724 : Forces 13 101 16 [1,6,12,8,0,11,10,4,9,15,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step427597 : Forces 13 101 15 [1,6,12,8,0,11,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393167 : Forces 13 101 14 [1,6,12,8,0,11,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427597
  decide +kernel

theorem step327167 : Forces 13 101 13 [1,6,12,8,0,11,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393167
  decide +kernel

theorem step327168 : Forces 13 101 13 [1,6,0,8,12,11,10,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step327169 : Forces 13 101 13 [1,6,0,8,0,11,10,4,9,12,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step232404 : Forces 13 101 12 [1,6,0,8,0,11,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327167⟩, True.intro⟩, step327168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232405 : Forces 13 101 12 [1,6,0,8,0,0,10,4,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152054 : Forces 13 101 11 [1,6,0,8,0,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232402⟩, True.intro⟩, step232403⟩, step232404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152055 : Forces 13 101 11 [1,6,0,8,0,0,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89397 : Forces 13 101 10 [1,6,0,8,0,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152051⟩, True.intro⟩, step152052⟩, step152053⟩, step152054⟩, True.intro⟩, True.intro⟩, step152055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152056 : Forces 13 101 11 [1,6,0,8,0,0,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step152057 : Forces 13 101 11 [1,6,10,8,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x1525282279a2948)] ?_
  decide +kernel

theorem step232406 : Forces 13 101 12 [1,6,0,8,10,0,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step232407 : Forces 13 101 12 [1,6,11,8,10,0,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step393168 : Forces 13 101 14 [1,6,0,8,10,11,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step393169 : Forces 13 101 14 [1,6,13,8,10,11,0,4,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step442725 : Forces 13 101 16 [1,6,0,8,10,11,13,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442726 : Forces 13 101 16 [1,6,15,8,10,11,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step442727 : Forces 13 101 16 [1,6,0,8,10,11,13,4,15,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step427598 : Forces 13 101 15 [1,6,0,8,10,11,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393170 : Forces 13 101 14 [1,6,0,8,10,11,13,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427598
  decide +kernel

theorem step393171 : Forces 13 101 14 [1,6,0,8,10,11,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 7 11 29 ?_
  decide +kernel

theorem step327170 : Forces 13 101 13 [1,6,0,8,10,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393170⟩, True.intro⟩, step393171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232408 : Forces 13 101 12 [1,6,0,8,10,11,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327170
  decide +kernel

theorem step393172 : Forces 13 101 14 [1,6,0,8,10,0,11,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393173 : Forces 13 101 14 [1,6,13,8,10,0,11,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step448765 : Forces 13 101 17 [1,6,0,8,10,13,11,4,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448766 : Forces 13 101 17 [1,6,16,8,10,13,11,4,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step448767 : Forces 13 101 17 [1,6,0,8,10,13,11,4,16,9,3,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step442728 : Forces 13 101 16 [1,6,0,8,10,13,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step448765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427599 : Forces 13 101 15 [1,6,0,8,10,13,11,4,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step442728
  decide +kernel

theorem step393174 : Forces 13 101 14 [1,6,0,8,10,13,11,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427599
  decide +kernel

theorem step393175 : Forces 13 101 14 [1,6,0,8,10,0,11,4,13,9,3,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step327171 : Forces 13 101 13 [1,6,0,8,10,0,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393173⟩, True.intro⟩, True.intro⟩, step393174⟩, True.intro⟩, True.intro⟩, step393175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232409 : Forces 13 101 12 [1,6,0,8,10,0,11,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327171
  decide +kernel

theorem step232410 : Forces 13 101 12 [1,6,0,8,10,0,0,4,11,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] ?_
  decide +kernel

theorem step152058 : Forces 13 101 11 [1,6,0,8,10,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step232406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232407⟩, True.intro⟩, True.intro⟩, step232408⟩, step232409⟩, True.intro⟩, step232410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232411 : Forces 13 101 12 [1,6,0,8,0,10,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step393176 : Forces 13 101 14 [1,6,11,8,0,10,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step442729 : Forces 13 101 16 [1,6,11,8,13,10,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442730 : Forces 13 101 16 [1,6,11,8,13,10,15,4,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step442731 : Forces 13 101 16 [1,6,11,8,13,10,0,4,15,9,3,2] [] Required := by
  refine collision 3 6 7 11 31 ?_
  decide +kernel

theorem step427600 : Forces 13 101 15 [1,6,11,8,13,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442730⟩, True.intro⟩, step442731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393177 : Forces 13 101 14 [1,6,11,8,13,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427600
  decide +kernel

theorem step393178 : Forces 13 101 14 [1,6,11,8,0,10,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393179 : Forces 13 101 14 [1,6,11,8,0,10,0,4,13,9,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step327172 : Forces 13 101 13 [1,6,11,8,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393177⟩, True.intro⟩, step393178⟩, True.intro⟩, step393179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232412 : Forces 13 101 12 [1,6,11,8,0,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327172
  decide +kernel

theorem step393180 : Forces 13 101 14 [1,6,0,8,11,10,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step393181 : Forces 13 101 14 [1,6,13,8,11,10,0,4,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step442732 : Forces 13 101 16 [1,6,0,8,11,10,13,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442733 : Forces 13 101 16 [1,6,15,8,11,10,13,4,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step442734 : Forces 13 101 16 [1,6,0,8,11,10,13,4,15,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step427601 : Forces 13 101 15 [1,6,0,8,11,10,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393182 : Forces 13 101 14 [1,6,0,8,11,10,13,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427601
  decide +kernel

theorem step393183 : Forces 13 101 14 [1,6,0,8,11,10,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 7 11 29 ?_
  decide +kernel

theorem step327173 : Forces 13 101 13 [1,6,0,8,11,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393182⟩, True.intro⟩, step393183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232413 : Forces 13 101 12 [1,6,0,8,11,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327173
  decide +kernel

theorem step393184 : Forces 13 101 14 [1,6,0,8,0,10,11,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step393185 : Forces 13 101 14 [1,6,13,8,0,10,11,4,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step393186 : Forces 13 101 14 [1,6,0,8,13,10,11,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step393187 : Forces 13 101 14 [1,6,0,8,0,10,11,4,13,9,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step327174 : Forces 13 101 13 [1,6,0,8,0,10,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393185⟩, True.intro⟩, step393186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232414 : Forces 13 101 12 [1,6,0,8,0,10,11,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327174
  decide +kernel

theorem step232415 : Forces 13 101 12 [1,6,0,8,0,10,0,4,11,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step152059 : Forces 13 101 11 [1,6,0,8,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step232411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232412⟩, True.intro⟩, step232413⟩, True.intro⟩, step232414⟩, True.intro⟩, step232415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152060 : Forces 13 101 11 [1,6,0,8,0,0,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152061 : Forces 13 101 11 [1,6,0,8,0,0,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89398 : Forces 13 101 10 [1,6,0,8,0,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152057⟩, True.intro⟩, step152058⟩, step152059⟩, step152060⟩, True.intro⟩, step152061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89399 : Forces 13 101 10 [1,6,0,0,8,0,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
