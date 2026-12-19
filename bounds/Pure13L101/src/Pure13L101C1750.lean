import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44017 : Forces 13 101 9 [2,1,0,6,0,7,0,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44018 : Forces 13 101 9 [2,1,8,6,0,7,0,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44019 : Forces 13 101 9 [2,1,0,6,8,7,0,0,0,0,4,5] [] Required := by
  refine priced 10002 [(208,p 0x32cb2992730839439c834618830c2),(625,p 0x32cae992730839439c82c518828c2),(209,p 0x32caa990730839439c82c518828c2),(833,p 0x2e9a239ce)] ?_
  decide +kernel

theorem step154200 : Forces 13 101 11 [2,1,0,6,0,7,8,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154201 : Forces 13 101 11 [2,1,10,6,0,7,8,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step235454 : Forces 13 101 12 [2,1,0,6,10,7,8,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step235455 : Forces 13 101 12 [2,1,11,6,10,7,8,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step331132 : Forces 13 101 13 [2,1,0,6,10,7,8,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331133 : Forces 13 101 13 [2,1,12,6,10,7,8,11,0,0,4,5] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step331134 : Forces 13 101 13 [2,1,0,6,10,7,8,11,12,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step331135 : Forces 13 101 13 [2,1,0,6,10,7,8,11,0,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235456 : Forces 13 101 12 [2,1,0,6,10,7,8,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step331132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331134⟩, step331135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331136 : Forces 13 101 13 [2,1,0,6,10,7,8,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331137 : Forces 13 101 13 [2,1,12,6,10,7,8,0,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step331138 : Forces 13 101 13 [2,1,0,6,10,7,8,12,11,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step331139 : Forces 13 101 13 [2,1,0,6,10,7,8,0,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235457 : Forces 13 101 12 [2,1,0,6,10,7,8,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331138⟩, True.intro⟩, step331139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235458 : Forces 13 101 12 [2,1,0,6,10,7,8,0,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154202 : Forces 13 101 11 [2,1,0,6,10,7,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step235454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235456⟩, step235457⟩, step235458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235459 : Forces 13 101 12 [2,1,0,6,0,7,8,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235460 : Forces 13 101 12 [2,1,11,6,0,7,8,10,0,0,4,5] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step235461 : Forces 13 101 12 [2,1,0,6,11,7,8,10,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331140 : Forces 13 101 13 [2,1,0,6,0,7,8,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331141 : Forces 13 101 13 [2,1,12,6,0,7,8,10,11,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step331142 : Forces 13 101 13 [2,1,0,6,12,7,8,10,11,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331143 : Forces 13 101 13 [2,1,0,6,0,7,8,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step235462 : Forces 13 101 12 [2,1,0,6,0,7,8,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step331140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331141⟩, True.intro⟩, step331142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235463 : Forces 13 101 12 [2,1,0,6,0,7,8,10,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154203 : Forces 13 101 11 [2,1,0,6,0,7,8,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step235459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235460⟩, True.intro⟩, step235461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235462⟩, step235463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235464 : Forces 13 101 12 [2,1,0,6,0,7,8,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235465 : Forces 13 101 12 [2,1,11,6,0,7,8,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step331144 : Forces 13 101 13 [2,1,0,6,11,7,8,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331145 : Forces 13 101 13 [2,1,12,6,11,7,8,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step395402 : Forces 13 101 14 [2,1,0,6,11,7,8,12,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395403 : Forces 13 101 14 [2,1,13,6,11,7,8,12,10,0,4,5] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step395404 : Forces 13 101 14 [2,1,0,6,11,7,8,12,10,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step331146 : Forces 13 101 13 [2,1,0,6,11,7,8,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step395402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331147 : Forces 13 101 13 [2,1,0,6,11,7,8,0,10,12,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step235466 : Forces 13 101 12 [2,1,0,6,11,7,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331146⟩, True.intro⟩, step331147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331148 : Forces 13 101 13 [2,1,0,6,0,7,8,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331149 : Forces 13 101 13 [2,1,12,6,0,7,8,11,10,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step331150 : Forces 13 101 13 [2,1,0,6,12,7,8,11,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step331151 : Forces 13 101 13 [2,1,0,6,0,7,8,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step235467 : Forces 13 101 12 [2,1,0,6,0,7,8,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step331148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331149⟩, True.intro⟩, step331150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235468 : Forces 13 101 12 [2,1,0,6,0,7,8,0,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154204 : Forces 13 101 11 [2,1,0,6,0,7,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step235464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235465⟩, True.intro⟩, step235466⟩, True.intro⟩, True.intro⟩, step235467⟩, True.intro⟩, step235468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235469 : Forces 13 101 12 [2,1,0,6,0,7,8,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step235470 : Forces 13 101 12 [2,1,11,6,0,7,8,0,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331152 : Forces 13 101 13 [2,1,0,6,11,7,8,0,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step331153 : Forces 13 101 13 [2,1,12,6,11,7,8,0,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step395405 : Forces 13 101 14 [2,1,0,6,11,7,8,12,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395406 : Forces 13 101 14 [2,1,13,6,11,7,8,12,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step395407 : Forces 13 101 14 [2,1,0,6,11,7,8,12,13,10,4,5] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step331154 : Forces 13 101 13 [2,1,0,6,11,7,8,12,0,10,4,5] [] Required := by
  refine splitGap ?_ step395405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331155 : Forces 13 101 13 [2,1,0,6,11,7,8,0,12,10,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step235471 : Forces 13 101 12 [2,1,0,6,11,7,8,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step331152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331154⟩, step331155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235472 : Forces 13 101 12 [2,1,0,6,0,7,8,11,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step235473 : Forces 13 101 12 [2,1,0,6,0,7,8,0,11,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154205 : Forces 13 101 11 [2,1,0,6,0,7,8,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step235469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235470⟩, True.intro⟩, step235471⟩, True.intro⟩, True.intro⟩, step235472⟩, step235473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91152 : Forces 13 101 10 [2,1,0,6,0,7,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154201⟩, True.intro⟩, step154202⟩, True.intro⟩, True.intro⟩, step154203⟩, step154204⟩, step154205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44020 : Forces 13 101 9 [2,1,0,6,0,7,8,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91152
  decide +kernel

theorem step154206 : Forces 13 101 11 [2,1,0,6,0,7,0,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154207 : Forces 13 101 11 [2,1,10,6,0,7,0,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step154208 : Forces 13 101 11 [2,1,0,6,10,7,0,8,0,0,4,5] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step235474 : Forces 13 101 12 [2,1,0,6,0,7,10,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235475 : Forces 13 101 12 [2,1,11,6,0,7,10,8,0,0,4,5] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step235476 : Forces 13 101 12 [2,1,0,6,11,7,10,8,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331156 : Forces 13 101 13 [2,1,0,6,0,7,10,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331157 : Forces 13 101 13 [2,1,12,6,0,7,10,8,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step331158 : Forces 13 101 13 [2,1,0,6,12,7,10,8,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step395408 : Forces 13 101 14 [2,1,0,6,0,7,10,8,11,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step395409 : Forces 13 101 14 [2,1,13,6,0,7,10,8,11,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395410 : Forces 13 101 14 [2,1,0,6,13,7,10,8,11,12,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331159 : Forces 13 101 13 [2,1,0,6,0,7,10,8,11,12,4,5] [] Required := by
  refine splitGap ?_ step395408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395409⟩, True.intro⟩, step395410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235477 : Forces 13 101 12 [2,1,0,6,0,7,10,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step331156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331157⟩, True.intro⟩, step331158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331160 : Forces 13 101 13 [2,1,0,6,0,7,10,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331161 : Forces 13 101 13 [2,1,12,6,0,7,10,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331162 : Forces 13 101 13 [2,1,0,6,12,7,10,8,0,11,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331163 : Forces 13 101 13 [2,1,0,6,0,7,10,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step235478 : Forces 13 101 12 [2,1,0,6,0,7,10,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step331160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331161⟩, True.intro⟩, step331162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154209 : Forces 13 101 11 [2,1,0,6,0,7,10,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235475⟩, True.intro⟩, step235476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235477⟩, step235478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235479 : Forces 13 101 12 [2,1,0,6,0,7,0,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235480 : Forces 13 101 12 [2,1,11,6,0,7,0,8,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step235481 : Forces 13 101 12 [2,1,0,6,11,7,0,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step235482 : Forces 13 101 12 [2,1,0,6,0,7,11,8,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235483 : Forces 13 101 12 [2,1,0,6,0,7,0,8,10,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154210 : Forces 13 101 11 [2,1,0,6,0,7,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step235479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235480⟩, True.intro⟩, step235481⟩, True.intro⟩, step235482⟩, True.intro⟩, True.intro⟩, step235483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235484 : Forces 13 101 12 [2,1,0,6,0,7,0,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235485 : Forces 13 101 12 [2,1,11,6,0,7,0,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331164 : Forces 13 101 13 [2,1,0,6,11,7,0,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331165 : Forces 13 101 13 [2,1,12,6,11,7,0,8,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step331166 : Forces 13 101 13 [2,1,0,6,11,7,12,8,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step395411 : Forces 13 101 14 [2,1,0,6,11,7,0,8,12,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step395412 : Forces 13 101 14 [2,1,13,6,11,7,0,8,12,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step395413 : Forces 13 101 14 [2,1,0,6,11,7,13,8,12,10,4,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step331167 : Forces 13 101 13 [2,1,0,6,11,7,0,8,12,10,4,5] [] Required := by
  refine splitGap ?_ step395411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235486 : Forces 13 101 12 [2,1,0,6,11,7,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331166⟩, True.intro⟩, step331167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235487 : Forces 13 101 12 [2,1,0,6,0,7,11,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step235488 : Forces 13 101 12 [2,1,0,6,0,7,0,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154211 : Forces 13 101 11 [2,1,0,6,0,7,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step235484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235485⟩, True.intro⟩, step235486⟩, True.intro⟩, step235487⟩, True.intro⟩, step235488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91153 : Forces 13 101 10 [2,1,0,6,0,7,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154207⟩, True.intro⟩, step154208⟩, True.intro⟩, step154209⟩, True.intro⟩, step154210⟩, step154211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44021 : Forces 13 101 9 [2,1,0,6,0,7,0,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91153
  decide +kernel

theorem step154212 : Forces 13 101 11 [2,1,0,6,0,7,0,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154213 : Forces 13 101 11 [2,1,10,6,0,7,0,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step235489 : Forces 13 101 12 [2,1,0,6,10,7,0,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step235490 : Forces 13 101 12 [2,1,11,6,10,7,0,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step331168 : Forces 13 101 13 [2,1,0,6,10,7,11,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331169 : Forces 13 101 13 [2,1,12,6,10,7,11,0,8,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step331170 : Forces 13 101 13 [2,1,0,6,10,7,11,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step331171 : Forces 13 101 13 [2,1,0,6,10,7,11,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235491 : Forces 13 101 12 [2,1,0,6,10,7,11,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331170⟩, True.intro⟩, step331171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235492 : Forces 13 101 12 [2,1,0,6,10,7,0,11,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step235493 : Forces 13 101 12 [2,1,0,6,10,7,0,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step154214 : Forces 13 101 11 [2,1,0,6,10,7,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235491⟩, step235492⟩, True.intro⟩, step235493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235494 : Forces 13 101 12 [2,1,0,6,0,7,10,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235495 : Forces 13 101 12 [2,1,11,6,0,7,10,0,8,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step235496 : Forces 13 101 12 [2,1,0,6,11,7,10,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step331172 : Forces 13 101 13 [2,1,0,6,0,7,10,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331173 : Forces 13 101 13 [2,1,12,6,0,7,10,11,8,0,4,5] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step331174 : Forces 13 101 13 [2,1,0,6,12,7,10,11,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step331175 : Forces 13 101 13 [2,1,0,6,0,7,10,11,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step235497 : Forces 13 101 12 [2,1,0,6,0,7,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331173⟩, True.intro⟩, step331174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235498 : Forces 13 101 12 [2,1,0,6,0,7,10,0,8,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154215 : Forces 13 101 11 [2,1,0,6,0,7,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235495⟩, True.intro⟩, step235496⟩, True.intro⟩, True.intro⟩, step235497⟩, True.intro⟩, step235498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235499 : Forces 13 101 12 [2,1,0,6,0,7,0,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235500 : Forces 13 101 12 [2,1,11,6,0,7,0,10,8,0,4,5] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step235501 : Forces 13 101 12 [2,1,0,6,11,7,0,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step235502 : Forces 13 101 12 [2,1,0,6,0,7,11,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235503 : Forces 13 101 12 [2,1,0,6,0,7,0,10,8,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154216 : Forces 13 101 11 [2,1,0,6,0,7,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step235499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235500⟩, True.intro⟩, step235501⟩, True.intro⟩, step235502⟩, True.intro⟩, True.intro⟩, step235503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154217 : Forces 13 101 11 [2,1,0,6,0,7,0,0,8,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e394824418820c2),(417,p 0x4d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step91154 : Forces 13 101 10 [2,1,0,6,0,7,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154213⟩, True.intro⟩, step154214⟩, True.intro⟩, step154215⟩, step154216⟩, True.intro⟩, step154217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44022 : Forces 13 101 9 [2,1,0,6,0,7,0,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91154
  decide +kernel

theorem step44023 : Forces 13 101 9 [2,1,0,6,0,7,0,0,0,8,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step19651 : Forces 13 101 8 [2,1,0,6,0,7,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44018⟩, True.intro⟩, step44019⟩, True.intro⟩, step44020⟩, step44021⟩, step44022⟩, step44023⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
